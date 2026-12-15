"""Candidate groups of theorems to generalize. All methods except `groups_llm` are
deterministic. A group is a list of 2..max_size declaration names; groups are disjoint."""
from __future__ import annotations

import math
import random
import re
from pathlib import Path

from .library import Library

PROMPTS = Path(__file__).resolve().parents[2] / "prompts"
METHODS = ("llm", "syntactic", "dependency", "random", "semantic", "antiunif", "dep_syn", "dep_sem")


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


# ---- phase 2 methods (docs/phase2_design.md §3.4) ------------------------------------------
def _sexp(text: str):
    """Parse the S-expression serialization of an elaborated type into nested tuples."""
    stack, cur = [], []
    for tok in re.findall(r"\(|\)|[^\s()]+", text):
        if tok == "(":
            stack.append(cur)
            cur = []
        elif tok == ")":
            done, cur = tuple(cur), stack.pop()
            cur.append(done)
        else:
            cur.append(tok)
    return cur[0]


def _size(t) -> int:
    n, todo = 0, [t]
    while todo:
        x = todo.pop()
        if isinstance(x, tuple):
            todo.extend(x)
        else:
            n += 1
    return n


def _shared(a, b) -> int:
    """Number of leaves of the least general generalization of two terms (first-order
    anti-unification; a mismatch becomes a hole and contributes nothing). Binder names
    are ignored."""
    n, todo = 0, [(a, b)]
    while todo:
        x, y = todo.pop()
        if isinstance(x, tuple) and isinstance(y, tuple):
            if len(x) == len(y) and x and x[0] == y[0]:
                n += 1
                binder = x[0] in ("P", "L", "Let")      # element 1 is the binder name
                todo.extend(zip(x[2 if binder else 1:], y[2 if binder else 1:]))
        elif x == y:
            n += 1
    return n


def similarity_antiunif(lib: Library, names: list[str]) -> dict:
    """2 * |lgg| / (|a| + |b|) on the fully elaborated statements. Type arguments are
    explicit in elaborated terms, so the skeleton is shared only at equal types; holes are
    not type-checked (an approximation of typed anti-unification)."""
    types = {c["name"]: c["typeRepr"] for c in lib.extract["constants"]}
    trees = {n: _sexp(types[n]) for n in names}
    size = {n: _size(t) for n, t in trees.items()}
    return {(x, y): 2 * _shared(trees[x], trees[y]) / (size[x] + size[y])
            for i, x in enumerate(names) for y in names[i + 1:]}


def describe(lib: Library, names: list[str], llm, workers: int = 8) -> dict[str, str]:
    """One natural-language description per theorem (DreamProver's annotation step)."""
    from concurrent.futures import ThreadPoolExecutor
    prompt = (PROMPTS / "describe_theorem.md").read_text(encoding="utf-8")

    def one(n):
        d = lib.decls[n]
        r = llm.chat([{"role": "user", "content": prompt.format(theorem=f"{d.statement} {d.proof}")}])
        m = re.search(r"<description>\s*(.*?)\s*</description>", r.text, re.S)
        return n, (m.group(1) if m else r.text).strip()

    with ThreadPoolExecutor(workers) as ex:
        return dict(ex.map(one, names))


EMBED_MODEL = "sentence-transformers/all-mpnet-base-v2"     # as in the DreamProver code
EMBED_REVISION = "e8c3b32edf5434bc2275fc9bab85f82640a19130"


def embed(texts: list[str]):
    from sentence_transformers import SentenceTransformer
    model = SentenceTransformer(EMBED_MODEL, revision=EMBED_REVISION, device="cpu")
    return model.encode(texts, normalize_embeddings=True, show_progress_bar=False)


def kmeans_elbow(x, max_clusters: int = 12, seed: int = 0):
    """K-Means on unit vectors; k by the elbow rule of the DreamProver code (largest
    distance below the chord of the normalized inertia curve)."""
    import numpy as np
    from sklearn.cluster import KMeans
    limit = min(max_clusters, len(x), len(np.unique(np.round(x, 6), axis=0)))
    if limit <= 2:
        return [0] * len(x), 1
    fits = [KMeans(n_clusters=k, n_init=10, random_state=seed).fit(x) for k in range(1, limit + 1)]
    inertia = np.array([f.inertia_ for f in fits])
    y = (inertia - inertia.min()) / max(inertia.max() - inertia.min(), 1e-12)
    k = int(np.argmax((1 - np.linspace(0, 1, limit)) - y)) + 1
    return [int(v) for v in fits[k - 1].labels_], k


def similarity_semantic(names: list[str], desc: dict[str, str], clustered: bool):
    """Cosine similarity of description embeddings; with `clustered`, pairs in different
    K-Means clusters get similarity 0, so groups are formed inside clusters only."""
    x = embed([desc[n] for n in names])
    labels, k = kmeans_elbow(x) if clustered else ([0] * len(names), 1)
    cos = x @ x.T
    sim = {(a, b): (max(0.0, float(cos[i, j])) if labels[i] == labels[j] else 0.0)
           for i, a in enumerate(names) for j, b in enumerate(names) if i < j}
    return sim, {"clusters": k, "labels": dict(zip(names, labels))}


def _mean_normalized(s1: dict, s2: dict) -> dict:
    m1, m2 = max(s1.values(), default=0) or 1.0, max(s2.values(), default=0) or 1.0
    return {p: (s1[p] / m1 + s2[p] / m2) / 2 for p in s1}


def make_groups2(method: str, lib: Library, k: int, max_size: int, seed: int, llm=None,
                 info: dict | None = None) -> list[list[str]]:
    """Phase 2 methods; falls back to make_groups for the pilot methods. `info` receives
    method-specific data (descriptions, cluster labels)."""
    names = eligible(lib)
    info = info if info is not None else {}
    if method in ("semantic", "dep_sem"):
        info["descriptions"] = desc = describe(lib, names, llm)
        sim, extra = similarity_semantic(names, desc, clustered=method == "semantic")
        info.update(extra)
        if method == "dep_sem":
            sim = _mean_normalized(similarity_dependency(lib, names), sim)
    elif method == "antiunif":
        sim = similarity_antiunif(lib, names)
    elif method == "dep_syn":
        sim = _mean_normalized(similarity_dependency(lib, names), similarity_syntactic(lib, names))
    else:
        return make_groups(method, lib, k, max_size, seed, llm)
    return groups_from_similarity(names, sim, k, max_size)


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
