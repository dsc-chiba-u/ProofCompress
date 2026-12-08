"""Candidate groups of theorems to generalize. All methods except `groups_llm` are
deterministic. A group is a list of 2..max_size declaration names; groups are disjoint."""
from __future__ import annotations

import math
import random
import re
from pathlib import Path

from .library import Library

PROMPTS = Path(__file__).resolve().parents[2] / "prompts"
METHODS = ("llm", "syntactic", "dependency", "random")


def eligible(lib: Library) -> list[str]:
    """Theorems with a replaceable proof body, in file order."""
    ds = [d for d in lib.decls.values() if d.kind == "theorem" and d.value_start is not None]
    return [d.name for d in sorted(ds, key=lambda d: d.start)]


def _jaccard(a: dict, b: dict) -> float:
    """Weighted Jaccard of two {feature: weight} maps."""
    union = sum(max(a.get(k, 0), b.get(k, 0)) for k in a.keys() | b.keys())
    inter = sum(min(a[k], b[k]) for k in a.keys() & b.keys())
    return inter / union if union else 0.0


def _pairwise(feats: dict[str, dict]) -> dict[tuple[str, str], float]:
    names = list(feats)
    return {(x, y): _jaccard(feats[x], feats[y])
            for i, x in enumerate(names) for y in names[i + 1:]}


def similarity_syntactic(lib: Library, names: list[str], n: int = 3) -> dict:
    """Jaccard of token n-grams of the elaborated statement (binder names are absent
    from the serialization; numeric literals are replaced by one placeholder)."""
    types = {c["name"]: c["typeRepr"] for c in lib.extract["constants"]}
    feats = {}
    for name in names:
        toks = ["NUM" if t.isdigit() else t for t in re.findall(r"[^\s()\[\]]+", types[name])]
        feats[name] = {tuple(toks[i:i + n]): 1 for i in range(max(1, len(toks) - n + 1))}
    return _pairwise(feats)


def similarity_dependency(lib: Library, names: list[str]) -> dict:
    """IDF-weighted Jaccard of the constants used by statement and proof."""
    deps = {n: set(lib.decls[n].deps_external) | set(lib.decls[n].deps_own) for n in names}
    df: dict[str, int] = {}
    for s in deps.values():
        for c in s:
            df[c] = df.get(c, 0) + 1
    w = {c: math.log(len(names) / k) for c, k in df.items()}
    return _pairwise({n: {c: w[c] for c in s if w[c] > 0} for n, s in deps.items()})


def groups_from_similarity(names: list[str], sim: dict, k: int, max_size: int = 4) -> list[list[str]]:
    """Greedy: seed with the most similar free pair, then add the free theorem with the
    highest mean similarity to the group while that mean is at least half the seed's."""
    s = lambda a, b: sim.get((a, b), sim.get((b, a), 0.0))  # noqa: E731
    free, groups = list(names), []
    while len(groups) < k and len(free) >= 2:
        seed_sim, a, b = max(((s(x, y), x, y) for i, x in enumerate(free) for y in free[i + 1:]),
                             key=lambda t: t[0])
        if seed_sim <= 0:
            break
        g = [a, b]
        while len(g) < max_size:
            rest = [x for x in free if x not in g]
            if not rest:
                break
            mean, x = max(((sum(s(x, y) for y in g) / len(g), x) for x in rest),
                          key=lambda t: t[0])
            if mean < seed_sim / 2:
                break
            g.append(x)
        groups.append([n for n in names if n in g])
        free = [x for x in free if x not in g]
    return groups


def groups_random(names: list[str], k: int, seed: int, max_size: int = 4) -> list[list[str]]:
    rng = random.Random(seed)
    pool = list(names)
    rng.shuffle(pool)
    groups = []
    while len(groups) < k and len(pool) >= 2:
        size = min(rng.randint(2, max_size), len(pool))
        g, pool = pool[:size], pool[size:]
        groups.append([n for n in names if n in g])
    return groups


def parse_groups(text: str, lib: Library, names: list[str], k: int, max_size: int) -> list[list[str]]:
    groups, used = [], set()
    for m in re.finditer(r"<group>\s*(.*?)\s*</group>", text, re.S):
        g = []
        for raw in re.split(r"[,\s]+", m.group(1).strip()):
            raw = raw.strip("`")
            if not raw:
                continue
            try:
                n = lib.resolve(raw)
            except KeyError:
                continue
            if n in names and n not in used and n not in g:
                g.append(n)
        g = g[:max_size]
        if len(g) >= 2 and len(groups) < k:
            groups.append([n for n in names if n in g])
            used.update(g)
    return groups


def groups_llm(lib: Library, names: list[str], llm, k: int, max_size: int = 4) -> list[list[str]]:
    """One LLM call on the whole library (its cost is accounted on `llm`)."""
    system = (PROMPTS / "propose_groups.md").read_text(encoding="utf-8").format(
        k=k, max_size=max_size)
    r = llm.chat([{"role": "system", "content": system},
                  {"role": "user", "content": f"```lean\n{lib.source}\n```"}])
    return parse_groups(r.text, lib, names, k, max_size)


def make_groups(method: str, lib: Library, k: int, max_size: int, seed: int, llm=None) -> list[list[str]]:
    names = eligible(lib)
    if method == "llm":
        return groups_llm(lib, names, llm, k, max_size)
    if method == "syntactic":
        return groups_from_similarity(names, similarity_syntactic(lib, names), k, max_size)
    if method == "dependency":
        return groups_from_similarity(names, similarity_dependency(lib, names), k, max_size)
    if method == "random":
        return groups_random(names, k, seed, max_size)
    raise ValueError(f"unknown method {method!r}")
