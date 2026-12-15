"""LLM-driven generalization of a group of target theorems, with verification and repair.

Division of labour:
  LLM            : proposes G (+ helpers), its proof, and new proof bodies of the targets
  deterministic  : prompt construction, splicing into the library (statements untouched),
                   Lean verification, compression accounting, accept/reject
"""
from __future__ import annotations

import json
import re
import time
from dataclasses import dataclass, field
from pathlib import Path

from .library import Library
from .llm import BudgetExceeded
from .metrics import PRIMARY_METRIC, library_compression
from .verify import VerifyReport, verify_compression

PROMPT_PATH = Path(__file__).resolve().parents[2] / "prompts" / "generalize.md"


class ResponseFormatError(ValueError):
    pass


class Declined(Exception):
    """The model answered that the targets have no meaningful common generalization."""


@dataclass
class Proposal:
    analysis: str
    new_declarations: str
    proofs: dict[str, str]


_TAG = r"<{0}>\s*\n?(.*?)\s*</{0}>"


def parse_response(text: str, targets: list[str]) -> Proposal:
    def one(tag: str, required: bool = True) -> str:
        m = re.search(_TAG.format(tag), text, re.S)
        if not m:
            if required:
                raise ResponseFormatError(f"missing <{tag}> block")
            return ""
        return m.group(1)

    m = re.search(_TAG.format("decline"), text, re.S)
    if m and "<new_declarations>" not in text:
        raise Declined(m.group(1).strip())
    new_decls = _strip_fence(one("new_declarations"))
    proofs: dict[str, str] = {}
    for m in re.finditer(r'<proof\s+name="([^"]+)"\s*>\s*\n?(.*?)\s*</proof>', text, re.S):
        name = m.group(1).strip()
        hits = [t for t in targets if t == name or t.endswith("." + name)]
        if len(hits) != 1:
            raise ResponseFormatError(f"<proof name={name!r}> does not match a target")
        body = _strip_fence(m.group(2)).strip()
        if not body.startswith(":="):
            raise ResponseFormatError(f"proof of {name} must start with ':='")
        proofs[hits[0]] = body
    missing = [t for t in targets if t not in proofs]
    if missing:
        raise ResponseFormatError(f"missing <proof> blocks for: {', '.join(missing)}")
    if not new_decls.strip():
        raise ResponseFormatError("<new_declarations> is empty")
    return Proposal(one("analysis", required=False).strip(), new_decls.strip("\n"), proofs)


def _strip_fence(s: str) -> str:
    s = s.strip("\n")
    m = re.fullmatch(r"\s*```[a-zA-Z0-9]*\n(.*?)\n?```\s*", s, re.S)
    return m.group(1) if m else s


def assemble(lib: Library, proposal: Proposal) -> str:
    """Splice the proposal into the library source. Statements are copied verbatim;
    only the proof bodies of the targets are replaced, and the new declarations are
    inserted right before the first target."""
    src = lib.src_bytes
    targets = sorted((lib.decls[t] for t in proposal.proofs), key=lambda d: d.start)
    for d in targets:
        if d.value_start is None:
            raise ValueError(f"{d.name} has no proof body to replace")
    out, pos = [], 0
    first = targets[0]
    out.append(src[pos:first.start])
    out.append(proposal.new_declarations.encode() + b"\n\n")
    pos = first.start
    for d in targets:
        out.append(src[pos:d.value_start])
        out.append(proposal.proofs[d.name].encode())
        pos = d.value_stop
    out.append(src[pos:])
    return b"".join(out).decode("utf-8")


def build_prompt(lib: Library, targets: list[str], prompt_path: Path | None = None) -> list[dict]:
    system = Path(prompt_path or PROMPT_PATH).read_text(encoding="utf-8")
    header = lib.src_bytes[:lib.parse["headerStop"]].decode().strip()
    parts = [f"Library header:\n```lean\n{header}\n```", "", "TARGET THEOREMS (to be re-derived from G):"]
    for t in targets:
        d = lib.decls[t]
        parts += [f"\nFull name: `{d.name}`", f"```lean\n{d.statement} {d.proof}\n```"]
    others = [d for d in lib.decls.values() if d.name not in targets]
    if others:
        parts += ["", "Other declarations of the library (context only; statements, no proofs).",
                  "Those appearing before the first target in the file may be used:"]
        first = min(lib.decls[t].start for t in targets)
        for d in sorted(others, key=lambda d: d.start):
            where = "before" if d.start < first else "after"
            parts.append(f"- [{where}] `{d.name}` : {d.type_pp}")
    return [{"role": "system", "content": system},
            {"role": "user", "content": "\n".join(parts)}]


def feedback_message(kind: str, detail: str) -> str:
    intro = {
        "format": "Your answer did not follow the required output format.",
        "compile": "Lean failed to compile the library with your changes. Compiler output:",
        "checks": "The library compiled, but these acceptance checks failed:",
        "no_gain": "Everything verified, but the library did not get shorter.",
    }[kind]
    return (f"{intro}\n\n{detail[:6000]}\n\n"
            "Fix the problem and answer again in the same required format, with the complete "
            "<new_declarations> block and all <proof> blocks.")


@dataclass
class Attempt:
    index: int
    status: str            # accepted | declined | format_error | compile_error | check_failed | no_gain
    detail: str = ""
    response: str = ""
    after_source: str | None = None
    report: dict | None = None
    compression: dict | None = None
    new_decls: list[dict] | None = None    # [{name, kind, type, tokens}] of a compiled candidate
    target_tokens: dict | None = None      # {target: tokens of the rewritten theorem}
    prompt_tokens: int = 0
    completion_tokens: int = 0
    cost_usd: float = 0.0
    lean_seconds: float = 0.0


@dataclass
class GeneralizationResult:
    targets: list[str]
    accepted: bool
    stop_reason: str
    attempts: list[Attempt] = field(default_factory=list)
    after_source: str | None = None
    proposal: Proposal | None = None
    compression: dict | None = None
    new_decls: list[str] = field(default_factory=list)
    after_lib: Library | None = None      # analysed library after an accepted rewrite

    def to_json(self) -> dict:
        return {
            "targets": self.targets, "accepted": self.accepted, "stop_reason": self.stop_reason,
            "new_decls": self.new_decls, "compression": self.compression,
            "analysis": self.proposal.analysis if self.proposal else None,
            "attempts": [a.__dict__ for a in self.attempts],
        }


def generalize(lib: Library, targets: list[str], llm, workdir: Path,
               max_attempts: int | None = None, metric: str = PRIMARY_METRIC,
               lean_timeout: float = 600,
               prompt_path: Path | None = None) -> GeneralizationResult:
    """Ask the LLM for a generalization of `targets`; verify; repair up to max_attempts."""
    targets = [lib.resolve(t) for t in targets]
    max_attempts = max_attempts or llm.config.max_attempts
    messages = build_prompt(lib, targets, prompt_path)
    res = GeneralizationResult(targets, False, "max_attempts")
    workdir = Path(workdir)
    for i in range(1, max_attempts + 1):
        try:
            r = llm.chat(messages)
        except BudgetExceeded as e:
            res.stop_reason = f"budget: {e}"
            break
        att = Attempt(i, "", response=r.text, prompt_tokens=r.prompt_tokens,
                      completion_tokens=r.completion_tokens, cost_usd=r.cost_usd)
        res.attempts.append(att)
        messages = messages + [{"role": "assistant", "content": r.text}]
        try:
            proposal = parse_response(r.text, targets)
        except Declined as e:
            att.status, att.detail = "declined", str(e)
            res.stop_reason = "declined"
            break
        except ResponseFormatError as e:
            att.status, att.detail = "format_error", str(e)
            messages.append({"role": "user", "content": feedback_message("format", str(e))})
            continue
        att.after_source = assemble(lib, proposal)
        t0 = time.time()
        rep: VerifyReport = verify_compression(lib, att.after_source, workdir / f"attempt{i}",
                                               targets=targets, timeout=lean_timeout)
        att.lean_seconds = time.time() - t0
        att.report = rep.to_json()
        if rep.after is not None:      # recorded for every verified-or-not compiled candidate
            att.compression = library_compression(lib, rep.after)
            att.new_decls = [{"name": n, "kind": d.kind, "type": d.type_pp,
                              "tokens": d.stats["tokens"]}
                             for n in rep.new_decls if (d := rep.after.decls.get(n))]
            att.target_tokens = {t: rep.after.decls[t].stats["tokens"] for t in targets
                                 if t in rep.after.decls}
        if not rep.accepted:
            if rep.after is None:
                att.status, att.detail = "compile_error", rep.compile_output
                fb = feedback_message("compile", rep.compile_output)
            else:
                detail = "\n".join(f"- {c.name}: {c.detail}" for c in rep.failed)
                att.status, att.detail = "check_failed", detail
                fb = feedback_message("checks", detail)
            messages.append({"role": "user", "content": fb})
            continue
        comp = library_compression(lib, rep.after)
        att.compression = comp
        if comp[metric]["net"] <= 0:
            att.status = "no_gain"
            att.detail = (f"{metric}: before={comp[metric]['before']} "
                          f"after={comp[metric]['after']}")
            messages.append({"role": "user", "content": feedback_message("no_gain", att.detail)})
            continue
        att.status = "accepted"
        res.accepted, res.stop_reason = True, "accepted"
        res.after_source, res.proposal = att.after_source, proposal
        res.compression, res.new_decls, res.after_lib = comp, rep.new_decls, rep.after
        break
    return res


def save_result(res: GeneralizationResult, out_dir: Path, lib: Library, llm) -> None:
    out_dir = Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    u = llm.usage
    payload = res.to_json()
    payload["llm"] = {"model": llm.config.model, "temperature": llm.config.temperature,
                      "max_output_tokens": llm.config.max_output_tokens,
                      "calls": u.calls, "prompt_tokens": u.prompt_tokens,
                      "completion_tokens": u.completion_tokens, "cost_usd": u.cost_usd}
    payload["timestamp"] = time.strftime("%Y-%m-%dT%H:%M:%S%z")
    (out_dir / "result.json").write_text(json.dumps(payload, ensure_ascii=False, indent=1),
                                         encoding="utf-8")
    (out_dir / f"{lib.module}.before.lean").write_text(lib.source, encoding="utf-8")
    if res.after_source:
        (out_dir / f"{lib.module}.after.lean").write_text(res.after_source, encoding="utf-8")
