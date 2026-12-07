"""Acceptance checks for a candidate compressed library.

A successful Lean build is necessary but not sufficient. `verify_compression`
runs every check and reports all failures, so that negative controls can show
which layer caught them.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path

import networkx as nx

from . import lean
from .library import CompileError, Library, analyze

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

# Commands that generated code may add or modify. Commands that are byte-identical
# to a command of the original library are always allowed.
ALLOWED_COMMAND_KINDS = frozenset({
    "Lean.Parser.Command.declaration",
    "lemma",
    "Lean.Parser.Command.namespace", "Lean.Parser.Command.end",
    "Lean.Parser.Command.section", "Lean.Parser.Command.open",
    "Lean.Parser.Command.variable",
})
ALLOWED_DECL_KINDS = frozenset({
    "Lean.Parser.Command.theorem", "Lean.Parser.Command.definition",
    "Lean.Parser.Command.abbrev", "lemma",
})
# Tokens that must not occur in added/modified commands.
FORBIDDEN_ATOMS = frozenset({
    "sorry", "admit", "stop", "axiom", "unsafe", "partial", "opaque",
    "set_option", "native_decide", "implemented_by", "extern", "csimp",
    "run_tac", "run_cmd", "run_elab", "run_meta", "by_elab", "eval%", "#eval",
    "macro", "macro_rules", "syntax", "elab", "elab_rules", "notation",
    "initialize", "builtin_initialize", "attribute", "@[", "deriving",
    "include_str", "unseal", "reduceBool",
})


@dataclass
class Check:
    name: str
    passed: bool
    detail: str = ""


@dataclass
class VerifyReport:
    checks: list[Check] = field(default_factory=list)
    compile_output: str = ""
    after: Library | None = None
    new_decls: list[str] = field(default_factory=list)

    @property
    def accepted(self) -> bool:
        return bool(self.checks) and all(c.passed for c in self.checks)

    @property
    def failed(self) -> list[Check]:
        return [c for c in self.checks if not c.passed]

    def add(self, name: str, passed: bool, detail: str = "") -> None:
        self.checks.append(Check(name, bool(passed), detail))

    def summary(self) -> str:
        return "\n".join(f"[{'ok' if c.passed else 'FAIL'}] {c.name}"
                         + (f": {c.detail}" if c.detail and not c.passed else "")
                         for c in self.checks)

    def to_json(self) -> dict:
        return {"accepted": self.accepted, "new_decls": self.new_decls,
                "checks": [c.__dict__ for c in self.checks]}


def syntax_policy_violations(before_parse: dict, before_src: bytes,
                             after_parse: dict, after_src: bytes) -> list[str]:
    out: list[str] = []
    if after_parse["parseErrors"]:
        out.append(f"parse errors: {after_parse['parseErrors'][:3]}")
    extra = set(after_parse["imports"]) - set(before_parse["imports"])
    if extra:
        out.append(f"imports not in the original library: {sorted(extra)}")
    original = {before_src[c["start"]:c["stop"]] for c in before_parse["commands"]}
    for c in after_parse["commands"]:
        text = after_src[c["start"]:c["stop"]]
        if text in original:
            continue
        label = c.get("declName") or text[:40].decode(errors="replace")
        if c["kind"] not in ALLOWED_COMMAND_KINDS:
            out.append(f"command kind {c['kind']} not allowed ({label})")
            continue
        if c["kind"] == "Lean.Parser.Command.declaration" and \
                c.get("declKind") not in ALLOWED_DECL_KINDS:
            out.append(f"declaration kind {c.get('declKind')} not allowed ({label})")
        bad = sorted(FORBIDDEN_ATOMS & set(c["atoms"]))
        if bad:
            out.append(f"forbidden tokens {bad} in {label}")
    return out


def verify_compression(before: Library, after_source: str, workdir: Path,
                       targets: list[str] | None = None,
                       timeout: float = 600) -> VerifyReport:
    """Check that `after_source` is a faithful rewriting of `before`.

    `targets`: declarations whose proofs are supposed to be re-derived from new
    general theorems. If given, each must depend on a newly introduced theorem.
    """
    rep = VerifyReport()
    workdir = Path(workdir)
    try:
        after = analyze(after_source, before.module, workdir, timeout=timeout)
    except CompileError as e:
        rep.compile_output = e.output
        rep.add("compiles", False, e.output[:4000])
        return rep
    rep.after = after
    rep.compile_output = after.compile_output
    rep.add("compiles", True)

    viol = syntax_policy_violations(before.parse, before.src_bytes, after.parse, after.src_bytes)
    rep.add("syntax_policy", not viol, "; ".join(viol))

    cb = {c["name"]: c for c in before.extract["constants"]}
    ca = {c["name"]: c for c in after.extract["constants"]}

    # every original constant must survive with the same elaborated type; non-theorems
    # (definitions, inductives, ...) must also keep their values. Auxiliary proof
    # constants (foo._proof_1) belong to proofs and may disappear.
    bad = []
    for n, b in cb.items():
        if b["kind"] == "theorem" and b["internal"]:
            continue
        a = ca.get(n)
        if a is None:
            bad.append(f"{n}: missing")
        elif a["kind"] != b["kind"]:
            bad.append(f"{n}: kind changed ({b['kind']} -> {a['kind']})")
        elif a["typeRepr"] != b["typeRepr"] or a["levelParams"] != b["levelParams"]:
            bad.append(f"{n}: statement changed (now: {a['type']})")
        elif a["defRepr"] != b["defRepr"]:
            bad.append(f"{n}: definition changed")
    rep.add("originals_preserved", not bad, "; ".join(bad))

    bad_ax = sorted({f"{c['name']} uses {a}" for c in ca.values() for a in c["axioms"]
                     if a not in ALLOWED_AXIOMS})
    new_axioms = [n for n, c in ca.items() if c["kind"] == "axiom" and n not in cb]
    rep.add("axioms", not bad_ax and not new_axioms,
            "; ".join(bad_ax + [f"new axiom {n}" for n in new_axioms]))

    bad_kinds = [f"{n} ({c['kind']})" for n, c in ca.items()
                 if n not in cb and c["kind"] not in ("theorem", "def")]
    rep.add("new_constant_kinds", not bad_kinds, "; ".join(bad_kinds))

    k = lean.kernel_check(workdir, before.module, timeout=timeout)
    rep.add("kernel_replay", k.ok, (k.stdout + k.stderr).strip()[:2000])

    # dependency structure among the constants of the new module
    g = nx.DiGraph()
    for n, c in ca.items():
        g.add_node(n)
        for d in set(c["ownTypeDeps"]) | set(c["ownValueDeps"]):
            g.add_edge(n, d)
    is_new = lambda n: n not in cb and not ca[n]["internal"]  # noqa: E731
    new_thms = {n for n in ca if is_new(n) and ca[n]["kind"] == "theorem"}
    rep.new_decls = [n for n in ca if is_new(n)]
    if targets is not None:
        tset = set(targets)
        unused = [t for t in targets if t not in g or not (nx.descendants(g, t) & new_thms)]
        rep.add("targets_derived_from_new_theorem", not unused,
                "not derived from any new theorem: " + ", ".join(unused) if unused else "")
        circ = [n for n in rep.new_decls if nx.descendants(g, n) & tset]
        rep.add("no_dependency_on_targets", not circ,
                "new declarations depend on targets: " + ", ".join(circ) if circ else "")

    # packaging heuristic: a new statement that literally contains an original statement
    # (G : A ∧ B) or its quantifier-free body (G : ∀ n, P n ∧ Q n) is not a generalization
    emb = []
    for g_name in sorted(new_thms):
        for n, b in cb.items():
            if b["kind"] != "theorem" or b["internal"]:
                continue
            if b["typeRepr"] in ca[g_name]["typeRepr"]:
                emb.append(f"{g_name} contains the statement of {n}")
            elif b["bodySize"] >= 5 and b["bodyRepr"] in ca[g_name]["typeRepr"]:
                emb.append(f"{g_name} contains the body of {n}")
    rep.add("not_packaging", not emb, "; ".join(emb))
    return rep
