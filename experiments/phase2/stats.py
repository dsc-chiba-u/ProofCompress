"""Statistical analysis of Phase 2 (docs/phase2_design.md §1). The experimental unit is the
statement set (15 sets, 5 per domain). No API, no Lean.

  stats.py  ->  results/phase2/stats.json, results/phase2/stats.md

Primary tests (fixed before the data): H1, H2 Wilcoxon signed-rank over sets; H3
Kruskal-Wallis over domains; H4 Friedman over methods. Everything else is secondary or
exploratory and is labelled so in the output.
"""
import json
from pathlib import Path

import numpy as np
import pandas as pd
from scipy import stats as st

RES = Path("results/phase2")
DOMAINS = ["nt", "sums", "ineq"]
METHODS = ["random", "syntactic", "dependency", "llm", "semantic", "antiunif", "dep_syn", "dep_sem"]
RNG = np.random.default_rng(20261216)
OUT, MD = {}, []


def md(*lines):
    MD.extend(lines)


def table(df, floatfmt="{:.4g}"):
    cols = list(df.columns)
    out = ["| " + " | ".join(map(str, cols)) + " |", "|" + "---|" * len(cols)]
    for _, r in df.iterrows():
        out.append("| " + " | ".join(floatfmt.format(v) if isinstance(v, (float, np.floating)) else str(v)
                                     for v in r) + " |")
    md(*out, "")


def boot_ci(values: pd.Series, n=10000):
    """95% CI of the mean, resampling sets within domains. `values` is indexed by set."""
    v = values.dropna()
    if len(v) < 2:
        return [float("nan")] * 2
    dom = v.index.str.replace(r"\d+$", "", regex=True)
    groups = [v[dom == d].to_numpy() for d in sorted(set(dom))]
    means = np.empty(n)
    for i in range(n):
        means[i] = np.concatenate([RNG.choice(g, len(g)) for g in groups]).mean()
    return [float(np.quantile(means, 0.025)), float(np.quantile(means, 0.975))]


def wilcoxon(d: pd.Series) -> float:
    d = d.dropna()
    if len(d) < 2 or (d == 0).all():
        return 1.0
    return float(st.wilcoxon(d, zero_method="wilcox", alternative="two-sided").pvalue)


def paired(name, a: pd.Series, b: pd.Series, label, primary=False):
    """Paired difference a - b over sets."""
    d = (a - b).dropna()
    res = {"comparison": label, "n_sets": int(len(d)), "mean_a": float(a[d.index].mean()),
           "mean_b": float(b[d.index].mean()), "mean_diff": float(d.mean()), "median_diff": float(d.median()),
           "ci95": boot_ci(d), "n_positive": int((d > 0).sum()), "n_negative": int((d < 0).sum()),
           "wilcoxon_p": wilcoxon(d), "primary": primary,
           "by_domain": {k: float(d[d.index.str.startswith(k)].mean()) for k in DOMAINS}}
    OUT[name] = res
    return res


def show(res, scale=100, unit="pt"):
    md(f"- **{res['comparison']}**{' (primary)' if res['primary'] else ''}: "
       f"{res['mean_a'] * scale:.2f} vs {res['mean_b'] * scale:.2f}; mean difference "
       f"{res['mean_diff'] * scale:+.2f} {unit} (95% CI {res['ci95'][0] * scale:+.2f} to {res['ci95'][1] * scale:+.2f}), "
       f"median {res['median_diff'] * scale:+.2f}; sets +/−: {res['n_positive']}/{res['n_negative']} of {res['n_sets']}; "
       f"Wilcoxon p = {res['wilcoxon_p']:.3g}; by domain: "
       + ", ".join(f"{k} {v * scale:+.2f}" for k, v in res["by_domain"].items()))


def main():
    runs = pd.read_csv(RES / "runs.csv")
    libs = pd.read_csv(RES / "libraries.csv")
    cands = pd.read_csv(RES / "candidates.csv")
    S = runs[(runs.stage == "search") & ~runs.domain.isin(["ctrl", "dev"])]
    ind = S[S["mode"] == "independent"]

    def series(df, col):
        return df.set_index("set")[col]

    def cell(size, base, method, col="ratio_c", df=ind):
        return series(df[(df["size"] == size) & (df.base == base) & (df.method == method)], col)

    # ---- descriptive: libraries ------------------------------------------------------------
    md("## Libraries", "")
    L = libs[~libs.domain.isin(["ctrl", "dev"]) & (libs.kind != "pool") & (libs["mode"] == "independent")]
    t = L.groupby(["domain", "size"]).agg(sets=("set", "count"), theorems=("n_theorems", "mean"),
                                           tokens_raw=("tokens_raw", "mean"), tokens_golfed=("tokens_golfed", "mean"),
                                           golf_ratio=("golf_ratio", "mean"), golf_ratio_sd=("golf_ratio", "std")).reset_index()
    table(t)

    # ---- H1: scale ----------------------------------------------------------------------------
    md("## H1 scale (golfed library, extension, budget proportional to size)", "")
    sizes = sorted(ind["size"].unique())
    rows = []
    for m in ("llm", "dependency"):
        for n in sizes:
            for rule, col in (("a", "ratio_a"), ("b", "ratio_b"), ("c", "ratio_c"), ("c, first 8 groups", "fixed_ratio_c")):
                x = cell(n, "golfed", m, col)
                if len(x):
                    rows.append({"method": m, "size": n, "rule": rule, "sets": len(x), "mean_%": 100 * x.mean(),
                                 "sd_%": 100 * x.std(), **{f"{d}_%": 100 * x[x.index.str.startswith(d)].mean() for d in DOMAINS}})
    if rows:
        table(pd.DataFrame(rows))
    big, small = max(sizes), min(sizes)
    if big > small:
        show(paired("H1", cell(big, "golfed", "llm"), cell(small, "golfed", "llm"),
                    f"H1: net compression ratio (rule c, llm) at {big} vs {small} statements", primary=True))
        show(paired("H1_dependency", cell(big, "golfed", "dependency"), cell(small, "golfed", "dependency"),
                    f"secondary: same, dependency groups"))
        show(paired("H1_fixed", cell(big, "golfed", "llm", "fixed_ratio_c"), cell(small, "golfed", "llm", "fixed_ratio_c"),
                    f"secondary: same, llm, fixed budget (first 8 groups)"))
        show(paired("H1_rule_a", cell(big, "golfed", "llm", "ratio_a"), cell(small, "golfed", "llm", "ratio_a"),
                    f"secondary: same, llm, pilot rule a (no selective derivation, no extension)"))
        for mid in sizes[1:-1]:
            show(paired(f"H1_{mid}", cell(mid, "golfed", "llm"), cell(small, "golfed", "llm"),
                        f"secondary: {mid} vs {small} statements, llm"))
    md("")
    C = cands.merge(S[["library", "run", "set", "domain", "size", "mode"]], on=["library", "run"])
    Cg = C[(C["mode"] == "independent") & (C.base == "golfed") & C.method.isin(["llm", "dependency"])]
    if len(Cg):
        md("Candidates (verified G), golfed library, llm and dependency groups pooled; means over sets:", "")
        g = Cg.groupby(["size", "set"]).agg(
            verified=("rank", "count"), positive_a=("net_a", lambda x: (x > 0).mean()),
            positive_c=("net_c", lambda x: (x > 0).mean()), intro=("intro_cost", "median"),
            saving=("mean_saving_group", "median"), ext_pos=("ext_positive", "mean"),
            targets_c=("n_targets_c", "mean")).reset_index()
        t = g.groupby("size").agg(sets=("set", "count"), verified_per_set=("verified", "mean"),
                                  frac_net_a_pos=("positive_a", "mean"), frac_net_c_pos=("positive_c", "mean"),
                                  median_intro_cost=("intro", "mean"), median_saving_per_target=("saving", "mean"),
                                  ext_targets_per_G=("ext_pos", "mean"), targets_per_G_rule_c=("targets_c", "mean")).reset_index()
        table(t)
        OUT["candidates_by_size"] = t.to_dict("records")

    # ---- H2: independent vs sequential -----------------------------------------------------------
    md("## H2 independent vs sequential (32 statements)", "")
    seq = S[S["mode"] == "sequential"]
    n0 = small

    def seqmean(base, method, col="ratio_c"):
        d = seq[(seq.base == base) & (seq.method == method)]
        return d.groupby("set")[col].mean()

    def seqsd(base, method, col="ratio_c"):
        d = seq[(seq.base == base) & (seq.method == method)]
        return d.groupby("set")[col].std()

    if len(seq):
        show(paired("H2", cell(n0, "golfed", "llm"), seqmean("golfed", "llm"),
                    "H2: net compression ratio after golf (rule c, llm): independent vs sequential", primary=True))
        show(paired("H2_dependency", cell(n0, "golfed", "dependency"), seqmean("golfed", "dependency"),
                    "secondary: same, dependency groups"))
        show(paired("H2_raw", cell(n0, "raw", "llm"), seqmean("raw", "llm"),
                    "secondary: generalization without golf (llm)"))
        show(paired("H2_rule_a", cell(n0, "golfed", "llm", "ratio_a"), seqmean("golfed", "llm", "ratio_a"),
                    "secondary: after golf, pilot rule a"))
        sd_order = seqsd("golfed", "llm").mean()
        sd_sets = cell(n0, "golfed", "llm").std()
        OUT["H2_order_sd"] = {"mean_sd_between_orders": float(sd_order), "sd_between_sets_independent": float(sd_sets)}
        md(f"- order dependence: SD of the ratio between the 3 presentation orders, mean over sets "
           f"{100 * sd_order:.2f} pt; SD between independent sets {100 * sd_sets:.2f} pt")
        Ls = libs[(libs.kind.str.startswith("seq"))].groupby("set").agg(
            raw=("tokens_raw", "mean"), golfed=("tokens_golfed", "mean"), golf_ratio=("golf_ratio", "mean"))
        Li = libs[(libs.kind == f"n{n0:03d}")].set_index("set")
        show(paired("H2_tokens_raw", Li.tokens_raw, Ls.raw, "secondary: generated size (tokens)"), 1, "tokens")
        show(paired("H2_tokens_golfed", Li.tokens_golfed, Ls.golfed, "secondary: size after golf (tokens)"), 1, "tokens")
        show(paired("H2_golf_ratio", Li.golf_ratio, Ls.golf_ratio, "secondary: golf compression ratio"))
    md("")

    # ---- H3: domains ---------------------------------------------------------------------------
    md("## H3 domains (32 statements, golfed, llm, rule c)", "")
    x = cell(n0, "golfed", "llm")
    groups = [x[x.index.str.startswith(d)] for d in DOMAINS]
    if all(len(g) > 1 for g in groups):
        try:
            kw = st.kruskal(*groups)
            p = float(kw.pvalue)
        except ValueError:
            p = 1.0
        OUT["H3"] = {"kruskal_p": p, "primary": True,
                     "by_domain": {d: {"mean": float(g.mean()), "sd": float(g.std()), "min": float(g.min()),
                                       "max": float(g.max()), "n_positive": int((g > 0).sum()), "n": int(len(g))}
                                   for d, g in zip(DOMAINS, groups)}}
        md(f"- **H3 (primary)**: Kruskal–Wallis p = {p:.3g}")
        table(pd.DataFrame([{"domain": d, **v} for d, v in OUT["H3"]["by_domain"].items()]))
        for nm, col, base in (("golf ratio", "golf_ratio", None),):
            y = libs[(libs.kind == f"n{n0:03d}")].set_index("set")[col]
            gs = [y[y.index.str.startswith(d)] for d in DOMAINS]
            OUT["H3_golf"] = {"kruskal_p": float(st.kruskal(*gs).pvalue),
                              "by_domain": {d: float(g.mean()) for d, g in zip(DOMAINS, gs)}}
            md(f"- secondary, {nm}: " + ", ".join(f"{d} {100 * g.mean():.1f}%" for d, g in zip(DOMAINS, gs))
               + f"; Kruskal–Wallis p = {OUT['H3_golf']['kruskal_p']:.3g}")
        for n in sizes[1:]:
            xb = cell(n, "golfed", "llm")
            gs = [xb[xb.index.str.startswith(d)] for d in DOMAINS]
            if all(len(g) > 1 for g in gs):
                try:
                    pb = float(st.kruskal(*gs).pvalue)
                except ValueError:
                    pb = 1.0
                OUT[f"H3_{n}"] = {"kruskal_p": pb, "by_domain": {d: float(g.mean()) for d, g in zip(DOMAINS, gs)}}
                md(f"- secondary, {n} statements: " + ", ".join(f"{d} {100 * g.mean():.2f}%" for d, g in zip(DOMAINS, gs))
                   + f"; Kruskal–Wallis p = {pb:.3g}")
    md("")

    # ---- H4: methods ---------------------------------------------------------------------------
    for n in (n0, 128):
        M = ind[(ind["size"] == n) & (ind.base == "golfed")]
        piv = M.pivot(index="set", columns="method", values="fixed_net_c" if n == n0 else "net_c").dropna()
        piv = piv[[m for m in METHODS if m in piv.columns]]
        if len(piv) < 2 or piv.shape[1] < 3:
            continue
        md(f"## H4 methods ({n} statements, golfed, rule c, {8 if n == n0 else n // 4} groups)", "")
        try:
            fr = float(st.friedmanchisquare(*[piv[m] for m in piv.columns]).pvalue)
        except ValueError:
            fr = 1.0
        key = "H4" if n == n0 else f"H4_{n}"
        OUT[key] = {"friedman_p": fr, "n_sets": int(len(piv)), "primary": n == n0, "methods": {}}
        md(f"- **{'H4 (primary)' if n == n0 else 'secondary'}**: Friedman p = {fr:.3g} ({len(piv)} sets)")
        rows = []
        for m in piv.columns:
            sub = M[M.method == m].set_index("set").loc[piv.index]
            d = piv["dependency"] - piv[m]
            r = {"method": m, "mean_net_tokens": float(piv[m].mean()), "sets_with_net>0": int((piv[m] > 0).sum()),
                 "mean_ratio_%": float(100 * (piv[m] / sub.tokens_before).mean()),
                 "adopted_per_set": float(sub.adopted_c.mean()), "verified_per_set": float(sub.groups_verified.mean()),
                 "cost_usd_per_set": float(sub.cost_usd.mean()),
                 "net_per_1k_llm_tokens": float((1000 * sub.net_c / sub.llm_tokens).mean()),
                 "dependency_minus_this": float(d.mean()),
                 "ci_low": boot_ci(d)[0] if m != "dependency" else float("nan"),
                 "ci_high": boot_ci(d)[1] if m != "dependency" else float("nan"),
                 "wilcoxon_p": wilcoxon(d) if m != "dependency" else float("nan")}
            rows.append(r)
            OUT[key]["methods"][m] = r
        table(pd.DataFrame(rows))

    # ---- Holm over the four primary tests ------------------------------------------------------------
    prim = {"H1": OUT.get("H1", {}).get("wilcoxon_p"), "H2": OUT.get("H2", {}).get("wilcoxon_p"),
            "H3": OUT.get("H3", {}).get("kruskal_p"), "H4": OUT.get("H4", {}).get("friedman_p")}
    prim = {k: v for k, v in prim.items() if v is not None}
    order = sorted(prim, key=prim.get)
    adj, running = {}, 0.0
    for i, k in enumerate(order):
        running = max(running, min(1.0, (len(order) - i) * prim[k]))
        adj[k] = running
    OUT["holm"] = {k: {"p": prim[k], "p_holm": adj[k]} for k in order}
    md("## Primary tests with Holm correction", "")
    table(pd.DataFrame([{"hypothesis": k, **v} for k, v in OUT["holm"].items()]))

    # ---- golf and processing order (32 statements) -----------------------------------------------
    md("## Golf and processing order (32 statements, llm groups, rule c)", "")
    Li = libs[(libs.kind == f"n{n0:03d}")].set_index("set")
    gg = cell(n0, "golfed", "llm", "tokens_after_c")
    rawg = cell(n0, "raw", "llm", "tokens_after_c")
    gtg = runs[(runs.stage == "golf_after_generalize") & (runs["size"] == n0) & (runs["mode"] == "independent")] \
        .set_index("set")["tokens_after_c"]
    O = pd.DataFrame({"generated": Li.tokens_raw, "golf_only": Li.tokens_golfed, "golf_then_generalize": gg,
                      "generalize_only": rawg, "generalize_then_golf": gtg}).dropna()
    if len(O):
        t = O.copy()
        t["domain"] = t.index.str.replace(r"\d+$", "", regex=True)
        table(t.groupby("domain").mean().reset_index())
        for c in ("golf_only", "golf_then_generalize", "generalize_only", "generalize_then_golf"):
            O[c + "_ratio"] = 1 - O[c] / O.generated
        show(paired("order_gtg_vs_gog", O.golf_then_generalize_ratio, O.generalize_then_golf_ratio,
                    "exploratory: total compression, golf→generalize vs generalize→golf"))
        show(paired("order_gen_gain_raw_vs_golfed", O.generalize_only_ratio,
                    (O.golf_only - O.golf_then_generalize) / O.golf_only,
                    "exploratory: gain from generalization, without golf vs after golf"))
        show(paired("order_golf_after_gen", O.generalize_then_golf_ratio, O.golf_only_ratio,
                    "exploratory: total compression, generalize→golf vs golf only"))
        OUT["orders"] = O.reset_index().to_dict("records")
    md("")

    (RES / "stats.json").write_text(json.dumps(OUT, indent=1, default=float), encoding="utf-8")
    (RES / "stats.md").write_text("\n".join(MD) + "\n", encoding="utf-8")
    print("\n".join(MD))


if __name__ == "__main__":
    main()
