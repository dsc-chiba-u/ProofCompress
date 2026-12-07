"""A Lean source file analysed into declarations, dependencies and size metrics."""
from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path

import networkx as nx

from . import lean

METRICS = ("tokens", "chars", "nodes", "term_size")


@dataclass
class Decl:
    name: str                 # fully qualified constant name
    kind: str                 # theorem / def / ...
    type_pp: str
    statement: str            # source text up to (not including) the proof/value
    proof: str                # source text of the value (":= ...")
    start: int                # byte offsets of the whole command
    stop: int
    value_start: int | None
    value_stop: int | None
    stats: dict               # tokens/chars/nodes of the whole command
    value_stats: dict
    term_size: int            # elaborated type + value size, incl. auxiliary constants
    deps_own: list[str] = field(default_factory=list)       # same-library declarations used
    deps_external: list[str] = field(default_factory=list)  # Mathlib / core constants used
    axioms: list[str] = field(default_factory=list)


@dataclass
class Library:
    module: str
    source: str
    workdir: Path
    parse: dict
    extract: dict
    decls: dict[str, Decl]
    compile_output: str = ""

    @property
    def src_bytes(self) -> bytes:
        return self.source.encode("utf-8")

    def totals(self) -> dict[str, int]:
        """Whole-library description length under each metric (header excluded)."""
        t = {m: 0 for m in METRICS}
        for c in self.parse["commands"]:
            for m in ("tokens", "chars", "nodes"):
                t[m] += c["stats"][m]
        for c in self.extract["constants"]:
            t["term_size"] += c["typeSize"] + (c["valueSize"] or 0)
        return t

    def graph(self, include_external: bool = False) -> nx.DiGraph:
        """Edge u -> v means: declaration u uses v."""
        g = nx.DiGraph()
        for d in self.decls.values():
            g.add_node(d.name, kind=d.kind, own=True)
        for d in self.decls.values():
            for v in d.deps_own:
                g.add_edge(d.name, v)
            if include_external:
                for v in d.deps_external:
                    g.add_node(v, own=False)
                    g.add_edge(d.name, v)
        return g

    def resolve(self, name: str) -> str:
        """Accept a full name or an unambiguous suffix."""
        if name in self.decls:
            return name
        hits = [n for n in self.decls if n.endswith("." + name)]
        if len(hits) != 1:
            raise KeyError(f"cannot resolve declaration {name!r}: {hits}")
        return hits[0]


class CompileError(RuntimeError):
    def __init__(self, output: str):
        super().__init__(output)
        self.output = output


def _owner(name: str, public: set[str]) -> str | None:
    """Public declaration that an auxiliary constant (foo._proof_1) belongs to."""
    parts = name.split(".")
    for i in range(len(parts), 0, -1):
        cand = ".".join(parts[:i])
        if cand in public:
            return cand
    return None


def analyze(source: str, module: str, workdir: Path, timeout: float = 600) -> Library:
    """Compile `source` in the sandbox and extract syntax- and term-level information."""
    workdir = Path(workdir)
    r = lean.compile_module(source, module, workdir, timeout=timeout)
    output = (r.stdout + r.stderr).strip()
    if not r.ok:
        raise CompileError(output)
    parse = lean.parse_file(workdir, module)
    extract = lean.extract_module(workdir, module)
    src = source.encode("utf-8")

    consts = {c["name"]: c for c in extract["constants"]}
    by_pos = {(c["range"]["selLine"], c["range"]["selCol"]): c
              for c in extract["constants"] if c["range"] and not c["internal"]}
    public = {c["name"] for c in by_pos.values()}

    # attribute auxiliary constants to their owners
    aux: dict[str, list[dict]] = {n: [] for n in public}
    for c in extract["constants"]:
        if c["name"] in public:
            continue
        o = _owner(c["name"], public)
        if o is not None:
            aux[o].append(c)

    decls: dict[str, Decl] = {}
    for cmd in parse["commands"]:
        if "declName" not in cmd:
            continue
        c = by_pos.get((cmd["selLine"], cmd["selCol"]))
        if c is None:
            continue
        group = [c] + aux[c["name"]]
        deps_own, deps_ext = set(), set()
        for g in group:
            for d in g["typeDeps"] + g["valueDeps"]:
                if d in consts:
                    o = d if d in public else _owner(d, public)
                    if o and o != c["name"]:
                        deps_own.add(o)
                else:
                    deps_ext.add(d)
        val = cmd.get("value")
        vs, ve = (val["start"], val["stop"]) if val else (None, None)
        decls[c["name"]] = Decl(
            name=c["name"], kind=c["kind"], type_pp=c["type"],
            statement=src[cmd["start"]:vs if vs is not None else cmd["stop"]].decode().rstrip(),
            proof=src[vs:ve].decode() if vs is not None else "",
            start=cmd["start"], stop=cmd["stop"], value_start=vs, value_stop=ve,
            stats=cmd["stats"], value_stats=val["stats"] if val else {},
            term_size=sum(g["typeSize"] + (g["valueSize"] or 0) for g in group),
            deps_own=sorted(deps_own), deps_external=sorted(deps_ext),
            axioms=sorted({a for g in group for a in g["axioms"]}),
        )
    return Library(module, source, workdir, parse, extract, decls, output)
