"""Combine the LLM labels and the Lean judgments of the verified candidates
(docs/phase2_design.md §5). No API, no Lean.

  classes.py  ->  results/phase2/nontrivial.csv   one row per candidate
                  results/phase2/classes.json, results/phase2/classes.md

"Non-trivial generalization" (fixed before the data): majority label in E/F/G, the instance
test passes for more than half of the targets, and no Mathlib test hits (`exact?`, standard
automation, or a one-line derivation from a Mathlib name suggested by a classifier).
These are judgments by LLMs and by Lean, not expert assessments.
"""
import json
from itertools import combinations
from pathlib import Path

import numpy as np
import pandas as pd

RES = Path("results/phase2")
RATERS = ["haiku55", "opus48", "sonnet46"]
LABELS = list("ABCDEFGH")
KEY = ["library", "run", "task"]


def fleiss(M: np.ndarray) -> float:
    """M[i, j] = number of raters assigning category j to item i (same number per item)."""
    n = M.sum(axis=1)[0]
    p = M.sum(axis=0) / M.sum()
    P = ((M ** 2).sum(axis=1) - n) / (n * (n - 1))
    pe = (p ** 2).sum()
    return float((P.mean() - pe) / (1 - pe)) if pe < 1 else float("nan")


def main():
    lab = pd.read_csv(RES / "labels.csv").fillna("")
    lab = lab[~lab.library.str.startswith("dev")]
    c = pd.read_csv(RES / "candidates.csv")
    c["task"] = c["rank"].map(lambda r: f"task{r:03d}")
    runs = pd.read_csv(RES / "runs.csv")
    runs = runs[runs.stage == "search"][["library", "run", "set", "domain", "size", "mode"]]
    d = c.merge(runs, on=["library", "run"]).merge(lab[KEY + RATERS + ["majority", "n_agree", "rule"]], on=KEY, how="left")
    part = RES / "judge.partial.jsonl"      # the judge appends here; judge.csv is written when it finishes
    j = (pd.read_csv(RES / "judge.csv") if (RES / "judge.csv").exists()
         else pd.DataFrame([json.loads(x) for x in part.read_text().splitlines()]))
    j = j[j.error.fillna("") == ""].drop_duplicates(KEY, keep="last")
    d = d.merge(j[KEY + ["inst_unify", "inst_any", "inst_fraction", "mathlib_exact", "mathlib_auto", "error"]],
                on=KEY, how="left")
    d["name_ok"] = ""
    if (RES / "judge_names.csv").exists():
        jn = pd.read_csv(RES / "judge_names.csv").fillna("")
        d = d.drop(columns="name_ok").merge(jn[KEY + ["name_ok"]], on=KEY, how="left")
    for k in ("majority", "mathlib_auto", "name_ok", "error"):
        d[k] = d[k].fillna("")
    d["mathlib_exact"] = d.mathlib_exact.fillna(False).astype(bool)
    d["mathlib_hit"] = d.mathlib_exact | (d.mathlib_auto != "") | (d.name_ok != "")
    d["instance"] = d.inst_fraction.fillna(0) > 0.5
    d["efg"] = d.majority.isin(list("EFG"))
    d["nontrivial"] = d.efg & d.instance & ~d.mathlib_hit
    d["judged"] = d.inst_fraction.notna() & (d.error == "")
    d.to_csv(RES / "nontrivial.csv", index=False)

    out, md = {}, []
    full = lab[(lab[RATERS] != "").all(axis=1) & lab[RATERS].isin(LABELS).all(axis=1)]
    M = np.array([[sum(r[x] == k for x in RATERS) for k in LABELS] for _, r in full.iterrows()])
    out["agreement"] = {"n_items": int(len(full)), "fleiss_kappa": fleiss(M),
                        "unanimous": float((full.n_agree == 3).mean()), "majority_exists": float((full.majority != "").mean()),
                        "pairwise": {f"{a}-{b}": float((full[a] == full[b]).mean()) for a, b in combinations(RATERS, 2)}}
    efg = full[RATERS].isin(list("EFG"))
    M2 = np.array([[v.sum(), 3 - v.sum()] for v in efg.to_numpy()])
    out["agreement"]["fleiss_kappa_EFG_vs_rest"] = fleiss(M2)
    a = out["agreement"]
    md += ["## Agreement between the three LLM classifiers", "",
           f"- items {a['n_items']}; Fleiss κ (8 labels) {a['fleiss_kappa']:.3f}; κ for E/F/G vs the rest "
           f"{a['fleiss_kappa_EFG_vs_rest']:.3f}; unanimous {100 * a['unanimous']:.1f}%; a majority exists "
           f"{100 * a['majority_exists']:.1f}%; pairwise " + ", ".join(f"{k} {100 * v:.1f}%" for k, v in a["pairwise"].items()), ""]

    m = d[~d.domain.isin(["ctrl", "dev"])]
    t = m.groupby("majority").agg(candidates=("rank", "count"), net_c_positive=("net_c", lambda x: int((x > 0).sum())),
                                  median_net_c=("net_c", "median"), adopted=("adopted_net_c", lambda x: int((x > 0).sum())),
                                  sum_adopted_net_c=("adopted_net_c", "sum")).reset_index()
    t["share_of_adopted_net"] = (t.sum_adopted_net_c / t.sum_adopted_net_c.sum()).round(3)
    out["by_label"] = t.to_dict("records")
    md += ["## Verified candidates by majority label (main libraries, all runs)", "",
           "| " + " | ".join(t.columns) + " |", "|" + "---|" * len(t.columns)]
    md += ["| " + " | ".join(str(v) for v in r) + " |" for r in t.itertuples(index=False)] + [""]

    J = m[m.judged]                       # the Lean judgments may cover only part of the candidates
    t = J.groupby("majority").agg(judged=("rank", "count"), net_c_positive=("net_c", lambda x: int((x > 0).sum())),
                                  instance_majority=("instance", "sum"),
                                  instance_all_targets=("inst_fraction", lambda x: int((x == 1).sum())),
                                  mathlib_exact=("mathlib_exact", "sum"), mathlib_hit=("mathlib_hit", "sum"),
                                  nontrivial=("nontrivial", "sum")).reset_index()
    out["by_label_judged"] = t.to_dict("records")
    cov = J.groupby(["mode", "size", "base", "method"]).size().rename("judged").to_frame().join(
        m.groupby(["mode", "size", "base", "method"]).size().rename("candidates"), how="right").fillna(0).astype(int).reset_index()
    out["judge_coverage"] = cov.to_dict("records")
    md += [f"## Lean judgments by majority label ({len(J)} of {len(m)} candidates judged)", "",
           "| " + " | ".join(t.columns) + " |", "|" + "---|" * len(t.columns)]
    md += ["| " + " | ".join(str(v) for v in r) + " |" for r in t.itertuples(index=False)] + [""]
    md += ["Coverage of the Lean judgments by condition:", "", "| " + " | ".join(cov.columns) + " |", "|" + "---|" * len(cov.columns)]
    md += ["| " + " | ".join(str(v) for v in r) + " |" for r in cov.itertuples(index=False)] + [""]

    nt = J[J.nontrivial]
    out["nontrivial"] = {"n": int(len(nt)), "of_judged": int(len(J)), "of_all": int(len(m)),
                         "net_c_positive": int((nt.net_c > 0).sum()),
                         "net_c_nonpositive": int((nt.net_c <= 0).sum()), "adopted": int((nt.adopted_net_c > 0).sum()),
                         "rediscovery_rate_exact": float(J.mathlib_exact.mean()), "mathlib_hit_rate": float(J.mathlib_hit.mean()),
                         "label_C_rate": float((m.majority == "C").mean())}
    o = out["nontrivial"]
    md += ["## Non-trivial generalizations (judged candidates only)", "",
           f"- {o['n']} of {o['of_judged']} judged candidates; net > 0 (rule c): {o['net_c_positive']}; net ≤ 0: "
           f"{o['net_c_nonpositive']}; adopted: {o['adopted']}",
           f"- Mathlib: `exact?` closes G for {100 * o['rediscovery_rate_exact']:.1f}% of the judged candidates; any Mathlib test "
           f"{100 * o['mathlib_hit_rate']:.1f}%; majority label C {100 * o['label_C_rate']:.1f}% of all candidates", ""]
    m = J
    g = m.groupby(["mode", "size", "base", "method", "library"]).agg(
        verified=("rank", "count"), efg=("efg", "sum"), nontrivial=("nontrivial", "sum"),
        nontrivial_pos=("nontrivial", lambda x: 0)).reset_index()
    g["nontrivial_pos"] = m[m.nontrivial & (m.net_c > 0)].groupby(["mode", "size", "base", "method", "library"]).size() \
        .reindex(pd.MultiIndex.from_frame(g[["mode", "size", "base", "method", "library"]])).fillna(0).to_numpy()
    t2 = g.groupby(["mode", "size", "base", "method"]).agg(libraries=("library", "count"), verified=("verified", "mean"),
                                                             efg=("efg", "mean"), nontrivial=("nontrivial", "mean"),
                                                             nontrivial_net_pos=("nontrivial_pos", "mean")).round(2).reset_index()
    out["per_condition"] = t2.to_dict("records")
    md += ["## Per library, by condition (means over libraries that have at least one verified candidate)", "",
           "| " + " | ".join(t2.columns) + " |", "|" + "---|" * len(t2.columns)]
    md += ["| " + " | ".join(str(v) for v in r) + " |" for r in t2.itertuples(index=False)] + [""]
    (RES / "classes.json").write_text(json.dumps(out, indent=1, default=float), encoding="utf-8")
    (RES / "classes.md").write_text("\n".join(md) + "\n", encoding="utf-8")
    print("\n".join(md))


if __name__ == "__main__":
    main()
