"""Secondary and exploratory tables of the Phase 2 report (no API, no Lean).

  extra.py  ->  results/phase2/extra.md

Needs runs.csv, candidates.csv, generation.csv, libraries.csv, decls.csv, structure.csv.
"""
import glob
import json
from pathlib import Path

import pandas as pd
from scipy import stats as st

RES, D = Path("results/phase2"), Path("datasets/phase2")
MD = []


def table(df, title):
    df = df.reset_index() if df.index.name or isinstance(df.index, pd.MultiIndex) else df
    MD.extend([f"## {title}", "", "| " + " | ".join(map(str, df.columns)) + " |", "|" + "---|" * len(df.columns)])
    for r in df.itertuples(index=False):
        MD.append("| " + " | ".join(f"{v:.4g}" if isinstance(v, float) else str(v) for v in r) + " |")
    MD.append("")


def main():
    runs = pd.read_csv(RES / "runs.csv")
    runs = runs[runs.domain != "dev"]
    S = runs[runs.stage == "search"]
    gen = pd.read_csv(RES / "generation.csv")
    gen = gen[~gen.library.str.startswith("dev")].copy()
    libs = pd.read_csv(RES / "libraries.csv")
    c = pd.read_csv(RES / "candidates.csv").merge(S[["library", "run", "set", "domain", "size", "mode"]], on=["library", "run"])
    c = c[c.domain != "ctrl"]

    # generation ------------------------------------------------------------------------------
    gen["condition"] = gen.library.map(lambda s: "independent (pool)" if s.endswith("pool") else "sequential (32)")
    gen["domain"] = gen.library.str.extract(r"^([a-z]+)")[0]
    table(gen.groupby(["condition", "domain"]).agg(
        libraries=("library", "count"), statements=("proposed", "mean"), proof_success=("proof_success_rate", "mean"),
        attempts_per_proved=("mean_attempts_accepted", "mean"), theorems_with_aux=("theorems_with_aux", "mean"),
        aux_lemmas=("aux_lemmas", "mean"), prover_cost_usd=("prover_cost_usd", "sum"),
        prover_tokens=("prover_prompt_tokens", "sum")).round(3), "Generation")

    # statement overlap between sets (same elaborated type) -------------------------------------
    hashes = {}
    for p in sorted(glob.glob(str(D / "*/pool/generation_log.json"))):
        s = p.split("/")[-3]
        if s != "dev":
            hashes[s] = {r["type_hash"] for r in json.loads(Path(p).read_text()) if r.get("type_hash")}
    rows = []
    for a in hashes:
        dom = a.rstrip("0123456789")
        others = set().union(*[hashes[b] for b in hashes if b != a and b.startswith(dom)])
        rows.append({"set": a, "valid_statements": len(hashes[a]),
                     "also_in_another_set_of_the_domain": len(hashes[a] & others)})
    if rows:
        o = pd.DataFrame(rows)
        o["fraction"] = (o.also_in_another_set_of_the_domain / o.valid_statements).round(4)
        table(o, "Statements with the same elaborated type in another set of the same domain")

    import itertools
    rows = []
    for dom in ("nt", "sums", "ineq"):
        first = {}
        for sp in sorted(glob.glob(str(D / f"{dom}[0-9]/subsets.json"))):
            sub = json.loads(Path(sp).read_text())
            log = {x["name"]: x["type_hash"] for x in json.loads((Path(sp).parent / "pool/generation_log.json").read_text())
                   if x.get("type_hash")}
            first[sub["set"]] = {n: {log[x] for x in sub["order"][:n] if x in log} for n in (32, 64, 128, 256)}
        for n in (32, 64, 128, 256):
            v = [len(first[a][n] & first[b][n]) / n for a, b in itertools.combinations(first, 2)]
            rows.append({"domain": dom, "statements": n, "mean_pairwise_overlap": round(sum(v) / len(v), 3),
                         "max_pairwise_overlap": round(max(v), 3)})
    table(pd.DataFrame(rows), "Pairwise overlap of the statement sets within a domain (same elaborated type), by library size")

    # independent vs sequential on the theorems proved in both ------------------------------------
    d = pd.read_csv(RES / "decls.csv")
    d["set"] = d.library.str.extract(r"^([a-z]+\d)")[0]
    d["seq"] = d.library.str.contains("_seq")
    rows = []
    for ver in ("raw", "golfed"):
        x = d[(d.version == ver) & (~d.is_aux)]
        for s, gs in x.groupby("set"):
            ind = gs[~gs.seq].set_index("name").tokens
            for lib, gq in gs[gs.seq].groupby("library"):
                sq = gq.set_index("name").tokens
                common = ind.index.intersection(sq.index)
                aux = d[(d.library == lib) & (d.version == ver) & d.is_aux].tokens.sum()
                rows.append(dict(version=ver, set=s, common=len(common), independent=ind[common].sum(),
                                 sequential=sq[common].sum(), aux=aux,
                                 shorter_in_sequential=(sq[common] < ind[common]).sum(),
                                 longer_in_sequential=(sq[common] > ind[common]).sum()))
    r = pd.DataFrame(rows)
    r["rel_with_aux"] = (r.sequential + r.aux) / r.independent - 1
    r["rel_without_aux"] = r.sequential / r.independent - 1
    out = []
    for ver in ("raw", "golfed"):
        m = r[r.version == ver].groupby("set").mean(numeric_only=True)
        out.append({"version": ver, **m.mean().round(3).to_dict(),
                    "wilcoxon_p_with_aux": round(st.wilcoxon(m.rel_with_aux).pvalue, 4),
                    "wilcoxon_p_without_aux": round(st.wilcoxon(m.rel_without_aux).pvalue, 4)})
    table(pd.DataFrame(out), "Independent vs sequential: tokens of the theorems proved in both (means over 15 sets; sequential = mean of 3 orders)")

    stc = pd.read_csv(RES / "structure.csv")
    stc["mode"] = stc.library.str.contains("_seq").map({True: "sequential", False: "independent"})
    stc["domain"] = stc.library.str.extract(r"^([a-z]+)")[0]
    table(stc[stc.version == "raw"].groupby(["mode", "domain"])[
        ["n_theorems", "n_aux", "edges", "theorems_using_library", "theorems_using_earlier_theorem", "decls_reused",
         "max_in_degree", "aux_used_more_than_once"]].mean().round(2), "Reuse inside the generated libraries (per library)")

    # candidates: decomposition of the net compression by size --------------------------------------
    g = c[(c["mode"] == "independent") & (c.base == "golfed") & c.method.isin(["llm", "dependency"])].copy()
    g["saving_c"] = g.net_c + g.intro_cost
    per = g.groupby(["domain", "size", "set"]).agg(
        verified=("rank", "count"), net_a_pos=("net_a", lambda x: (x > 0).mean()), net_c_pos=("net_c", lambda x: (x > 0).mean()),
        intro=("intro_cost", "median"), group_saving=("sum_saving_group", "median"), saving_c=("saving_c", "median"),
        targets_c=("n_targets_c", "mean"), ext_pos=("ext_positive", "mean"), ext_retrieved=("ext_retrieved", "mean")).reset_index()
    table(per.groupby(["domain", "size"]).mean(numeric_only=True).round(3),
          "Verified candidates by domain and size (golfed, llm + dependency groups; means over sets of per-set statistics)")

    many = c[(c.n_targets_c >= 3)]
    table(pd.DataFrame([{"candidates_with_3+_targets": len(many), "net_c<=0": int((many.net_c <= 0).sum()),
                         "median_intro_cost_net<=0": many[many.net_c <= 0].intro_cost.median(),
                         "median_intro_cost_net>0": many[many.net_c > 0].intro_cost.median(),
                         "median_saving_per_target_net<=0": ((many.net_c + many.intro_cost) / many.n_targets_c)[many.net_c <= 0].median(),
                         "median_saving_per_target_net>0": ((many.net_c + many.intro_cost) / many.n_targets_c)[many.net_c > 0].median()}]),
          "Candidates applied to three or more theorems (rule c, all runs)")

    # efficiency and cost ---------------------------------------------------------------------------
    e = S[(S["mode"] == "independent") & (S.base == "golfed") & S.method.isin(["llm", "dependency"]) & (S.domain != "ctrl")]
    table(e.groupby(["method", "size"]).agg(
        runs=("set", "count"), groups=("n_groups", "mean"), verified=("groups_verified", "mean"), adopted_c=("adopted_c", "mean"),
        targets_c=("targets_c", "mean"), net_c=("net_c", "mean"), llm_tokens=("llm_tokens", "mean"), cost_usd=("cost_usd", "mean"),
        net_per_1k_llm_tokens=("net_c_per_1k_llm_tokens", "mean"), net_per_hour_of_task_time=("net_c_per_hour", "mean"),
        wall_seconds=("wall_seconds", "median")).round(3), "Efficiency by size (golfed, independent)")

    ctrl = S[S.domain == "ctrl"]
    table(ctrl[["method", "n_groups", "groups_verified", "adopted_a", "adopted_c", "targets_c", "ratio_a", "ratio_c", "cost_usd"]],
          "Positive control (ctrl12: 4 families x 12 theorems + 6 others)")

    cost = {"statements + proofs": gen.prover_cost_usd.sum() + gen.statement_cost_usd.sum(),
            "golf (pools, sequential libraries)": libs.golf_cost_usd.sum(),
            "generalization search (incl. grouping, extension)": S.cost_usd.sum() + S.grouping_cost_usd.sum(),
            "golf after generalization": runs[runs.stage != "search"].cost_usd.sum()}
    table(pd.DataFrame([{"item": k, "estimated_usd": round(v, 2)} for k, v in cost.items()]), "Estimated cost by item (classification excluded)")
    table(pd.DataFrame([{"search_runs": len(S), "groups": int(S.n_groups.sum()), "verified": int(S.groups_verified.sum()),
                         "final_check_failures": int((~S.final_check_c.astype(bool)).sum()),
                         "candidates_dropped_on_whole_library_c": int(S.dropped_c.sum()),
                         "llm_tokens_millions": round(S.llm_tokens.sum() / 1e6, 1),
                         "task_hours": round(S.task_seconds.sum() / 3600, 1)}]), "Totals of the search runs")
    (RES / "extra.md").write_text("\n".join(MD) + "\n", encoding="utf-8")
    print("\n".join(MD))


if __name__ == "__main__":
    main()
