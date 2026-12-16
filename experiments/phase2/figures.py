"""Figures of the Phase 2 report, from the aggregate CSVs (no API, no Lean).

  figures.py  ->  docs/figures/phase2/*.png

The unit shown is the statement set (thin marks) with the mean over sets (thick marks);
error bars are 95% bootstrap intervals of the mean over sets. Colours are fixed per entity.
"""
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import pandas as pd

RES, OUT = Path("results/phase2"), Path("docs/figures/phase2")
INK, INK2, GRID, AXIS = "#191919", "#666666", "#e7e7e7", "#c2c2c2"
DOM = {"nt": ("number theory", "#257de0"), "sums": ("finite sums", "#f47230"), "ineq": ("inequalities", "#00b894")}
METHODS = {"random": "#f2a600", "syntactic": "#f47230", "dependency": "#00b894", "llm": "#257de0",
           "semantic": "#ee7fac", "antiunif": "#008a17", "dep_syn": "#6a4ce2", "dep_sem": "#ec4647"}
MLABEL = {"random": "random", "syntactic": "syntactic", "dependency": "dependency", "llm": "direct LLM",
          "semantic": "semantic clusters", "antiunif": "anti-unification", "dep_syn": "dependency + syntactic",
          "dep_sem": "dependency + semantic"}
CAT = {"A": "A syntactic shortening", "B": "B Mathlib reuse", "C": "C Mathlib rediscovery",
       "D": "D shared proof fragment", "E": "E statement generalization", "F": "F new concept",
       "G": "G weaker hypotheses", "H": "H packaging", "": "no majority"}
RNG = np.random.default_rng(0)

plt.rcParams.update({"font.size": 9, "axes.edgecolor": AXIS, "axes.labelcolor": INK2,
                     "xtick.color": INK2, "ytick.color": INK2, "text.color": INK,
                     "axes.spines.top": False, "axes.spines.right": False,
                     "axes.grid": True, "grid.color": GRID, "grid.linewidth": 0.6,
                     "axes.axisbelow": True, "figure.dpi": 150, "savefig.bbox": "tight",
                     "legend.frameon": False, "axes.titlesize": 9, "axes.titlelocation": "left"})


def ci(v):
    v = np.asarray(v, float)
    v = v[~np.isnan(v)]
    if len(v) < 2:
        return (np.nan, np.nan)
    m = RNG.choice(v, (4000, len(v))).mean(axis=1)
    return np.quantile(m, 0.025), np.quantile(m, 0.975)


def mean_ci(ax, x, v, color, **kw):
    lo, hi = ci(v)
    m = np.nanmean(v)
    ax.errorbar([x], [m], yerr=[[m - lo], [hi - m]], color=color, marker="o", ms=6, lw=2, capsize=0, zorder=3, **kw)
    return m


def save(fig, name):
    OUT.mkdir(parents=True, exist_ok=True)
    fig.savefig(OUT / f"{name}.png")
    plt.close(fig)
    print("wrote", name)


def zero(ax, horizontal=True):
    (ax.axhline if horizontal else ax.axvline)(0, color=AXIS, lw=1, zorder=1)


def fig_scale_ratio(ind):
    """1. library size vs net compression ratio."""
    d = ind[(ind.base == "golfed") & ind.method.isin(["llm", "dependency"])]
    sizes = sorted(d["size"].unique())
    fig, axes = plt.subplots(1, 3, figsize=(9.6, 3.1), sharey=True)
    for ax, (dom, (name, _)) in zip(axes, DOM.items()):
        for m in ("llm", "dependency"):
            dd = d[(d.domain == dom) & (d.method == m)]
            for _, g in dd.groupby("set"):
                g = g.sort_values("size")
                ax.plot(g["size"], 100 * g.ratio_c, color=METHODS[m], lw=0.8, alpha=0.35, marker="o", ms=2.5)
            mm = dd.groupby("size").ratio_c.mean()
            ax.plot(mm.index, 100 * mm.values, color=METHODS[m], lw=2, marker="o", ms=5, label=f"{MLABEL[m]} groups, mean")
            mf = dd.groupby("size").fixed_ratio_c.mean()
            ax.plot(mf.index, 100 * mf.values, color=METHODS[m], lw=1.4, ls=(0, (3, 2)), label=f"{MLABEL[m]}, first 8 groups only")
        ax.set_xscale("log", base=2)
        ax.set_xticks(sizes, [str(s) for s in sizes])
        ax.minorticks_off()
        ax.set_title(name)
        ax.set_xlabel("statements in the library")
        zero(ax)
    axes[0].set_ylabel("net token reduction by generalization (%)")
    axes[0].legend(fontsize=7, loc="upper left")
    save(fig, "fig01_scale_ratio")


def fig_scale_counts(ind, cands, runs):
    """2. library size vs number of generalizations."""
    c = cands.merge(runs[["library", "run", "set", "domain", "size", "mode"]], on=["library", "run"])
    c = c[(c["mode"] == "independent") & (c.base == "golfed") & (c.method == "llm")]
    base = ind[(ind.base == "golfed") & (ind.method == "llm")][["set", "domain", "size", "n_groups", "adopted_c"]]
    kinds = [("groups searched", "n_groups", "#9c9c9c"), ("verified G", "verified", "#257de0"),
             ("G with positive net (rule c)", "positive", "#f47230"), ("adopted (rule c)", "adopted_c", "#00b894")]
    if "nontrivial" in c:
        kinds.insert(2, ("non-trivial G (E/F/G, instance, not in Mathlib)", "nontrivial", "#6a4ce2"))
    agg = c.groupby(["set", "size"]).agg(verified=("rank", "count"), positive=("net_c", lambda x: (x > 0).sum()),
                                         **({"nontrivial": ("nontrivial", "sum")} if "nontrivial" in c else {})).reset_index()
    t = base.merge(agg, on=["set", "size"], how="left").fillna(0)
    sizes = sorted(t["size"].unique())
    fig, axes = plt.subplots(1, 3, figsize=(9.6, 3.1), sharey=True)
    for ax, (dom, (name, _)) in zip(axes, DOM.items()):
        td = t[t.domain == dom]
        for label, col, color in kinds:
            mm = td.groupby("size")[col].mean()
            lo = [ci(td[td["size"] == s][col])[0] for s in mm.index]
            hi = [ci(td[td["size"] == s][col])[1] for s in mm.index]
            ax.plot(mm.index, mm.values, color=color, lw=2, marker="o", ms=4, label=label)
            ax.fill_between(mm.index, lo, hi, color=color, alpha=0.12, lw=0)
        ax.set_xscale("log", base=2)
        ax.set_yscale("log", base=2)
        ax.set_xticks(sizes, [str(s) for s in sizes])
        ax.minorticks_off()
        ax.set_title(name)
        ax.set_xlabel("statements in the library")
    axes[0].set_ylabel("count per library (direct LLM groups)")
    axes[0].legend(fontsize=7, loc="upper left")
    save(fig, "fig02_scale_counts")


def fig_h2(runs, libs):
    """3. independent vs sequential, paired by statement set."""
    S = runs[(runs.stage == "search") & (runs["size"] == 32)]
    panels = [("golf only", None), ("generalization after golf\n(direct LLM groups, rule c)", ("golfed", "llm")),
              ("generalization after golf\n(dependency groups, rule c)", ("golfed", "dependency")),
              ("generalization without golf\n(direct LLM groups, rule c)", ("raw", "llm"))]
    fig, axes = plt.subplots(1, 4, figsize=(11, 3.3))
    for ax, (title, key) in zip(axes, panels):
        if key is None:
            L = libs[libs["size"] == 32]
            a = L[L["mode"] == "independent"].set_index("set").golf_ratio
            sq = L[L["mode"] == "sequential"].groupby("set").golf_ratio
        else:
            d = S[(S.base == key[0]) & (S.method == key[1])]
            a = d[d["mode"] == "independent"].set_index("set").ratio_c
            sq = d[d["mode"] == "sequential"].groupby("set").ratio_c
        if not len(sq):
            continue
        b, lo, hi = sq.mean(), sq.min(), sq.max()
        sets = [s for s in a.index if s in b.index]
        for s in sets:
            color = DOM[s.rstrip("0123456789")][1]
            ax.plot([0, 1], [100 * a[s], 100 * b[s]], color=color, lw=0.9, alpha=0.6, marker="o", ms=3)
            ax.plot([1, 1], [100 * lo[s], 100 * hi[s]], color=color, lw=0.8, alpha=0.6)
        mean_ci(ax, -0.18, 100 * a[sets], INK)
        mean_ci(ax, 1.18, 100 * b[sets], INK)
        ax.set_xticks([0, 1], ["independent", "sequential\n(mean of 3 orders)"])
        ax.set_xlim(-0.45, 1.45)
        ax.set_title(title)
        ax.grid(axis="x", visible=False)
        zero(ax)
    axes[0].set_ylabel("net token reduction (%)")
    for dom, (name, color) in DOM.items():
        axes[-1].plot([], [], color=color, marker="o", ms=3, lw=0.9, label=name)
    axes[-1].plot([], [], color=INK, marker="o", ms=6, lw=2, label="mean, 95% CI")
    axes[-1].legend(fontsize=7, loc="upper left", bbox_to_anchor=(1.02, 1))
    save(fig, "fig03_independent_vs_sequential")


def fig_domains(ind, libs):
    """4. domains."""
    panels = [("golf only", libs[(libs["mode"] == "independent") & (libs["size"] == 32)].set_index("set").golf_ratio)]
    for n in sorted(ind["size"].unique()):
        d = ind[(ind["size"] == n) & (ind.base == "golfed") & (ind.method == "llm")].set_index("set").ratio_c
        if len(d) >= 6:
            panels.append((f"generalization after golf\n{n} statements", d))
    fig, axes = plt.subplots(1, len(panels), figsize=(2.5 * len(panels), 3.1))
    for ax, (title, v) in zip(np.atleast_1d(axes), panels):
        for i, (dom, (name, color)) in enumerate(DOM.items()):
            x = v[v.index.str.startswith(dom)]
            ax.scatter(i + RNG.uniform(-0.12, 0.12, len(x)), 100 * x, s=14, color=color, alpha=0.7, lw=0)
            if len(x) > 1:
                mean_ci(ax, i + 0.3, 100 * x, INK)
        ax.set_xticks(range(3), ["number\ntheory", "finite\nsums", "inequal-\nities"])
        ax.set_xlim(-0.5, 2.7)
        ax.set_title(title)
        ax.grid(axis="x", visible=False)
        zero(ax)
    np.atleast_1d(axes)[0].set_ylabel("net token reduction (%)")
    save(fig, "fig04_domains")


def fig_methods(ind):
    """5. candidate search methods."""
    fig, axes = plt.subplots(1, 3, figsize=(11, 3.4))
    specs = [(32, "fixed_net_c", "32 statements, 8 groups", "net token reduction (%)"),
             (128, "net_c", "128 statements, 32 groups", "net token reduction (%)"),
             (32, "eff", "32 statements: efficiency", "net tokens removed per 1,000 LLM tokens")]
    order = list(METHODS)
    for ax, (n, col, title, xl) in zip(axes, specs):
        d = ind[(ind["size"] == n) & (ind.base == "golfed")].copy()
        if not len(d):
            ax.set_visible(False)
            continue
        full = d.groupby("set").method.nunique()
        d = d[d.set.isin(full[full == full.max()].index)].copy()      # sets that have every method
        d["val"] = 1000 * d.fixed_net_c / d.fixed_llm_tokens if col == "eff" else 100 * d[col] / d.tokens_before
        for i, m in enumerate(order):
            x = d[d.method == m].val
            if not len(x):
                continue
            ax.scatter(x, i + RNG.uniform(-0.15, 0.15, len(x)), s=10, color=METHODS[m], alpha=0.55, lw=0)
            lo, hi = ci(x)
            ax.errorbar([x.mean()], [i], xerr=[[x.mean() - lo], [hi - x.mean()]], color=INK, marker="o", ms=5, lw=1.6, zorder=3)
        ax.set_yticks(range(len(order)), [MLABEL[m] for m in order] if ax is axes[0] else [""] * len(order))
        ax.invert_yaxis()
        ax.grid(axis="y", visible=False)
        ax.set_title(f"{title} ({d.set.nunique()} sets)")
        ax.set_xlabel(xl)
        zero(ax, False)
    save(fig, "fig05_methods")


def fig_intro_saving(c):
    """6. introduction cost of G vs reduction on the targets."""
    fig, axes = plt.subplots(1, 2, figsize=(8.2, 3.6))
    for ax, (ycol, title) in zip(axes, (("sum_saving_group", "whole group rewritten (rule a)"),
                                        ("saving_c", "selected targets + extension (rule c)"))):
        for pos, color, label in ((False, "#9c9c9c", "net ≤ 0"), (True, "#257de0", "net > 0")):
            d = c[(c[ycol] - c.intro_cost > 0) == pos]
            ax.scatter(d.intro_cost, d[ycol], s=7, color=color, alpha=0.5, lw=0, label=f"{label} ({len(d)})")
        hi = np.nanpercentile(c.intro_cost, 99.5)
        ax.plot([0, hi], [0, hi], color=INK2, lw=1, ls=(0, (3, 2)))
        ax.text(hi, hi, " break-even", color=INK2, fontsize=7, va="center")
        ax.set_xlim(0, hi * 1.15)
        ax.set_ylim(min(-20, np.nanpercentile(c[ycol], 0.5)), max(hi, np.nanpercentile(c[ycol], 99.5)) * 1.1)
        ax.set_xlabel("introduction cost of G and helpers (tokens)")
        ax.set_title(title)
        ax.legend(fontsize=7, loc="upper left")
    axes[0].set_ylabel("tokens removed from the rewritten theorems")
    save(fig, "fig06_intro_cost_vs_saving")


def fig_targets_net(c):
    """7. number of theorems G is applied to vs net compression."""
    fig, ax = plt.subplots(figsize=(5.2, 3.5))
    c = c.copy()
    c["k"] = c.n_targets_c.clip(upper=8)
    ks = sorted(c.k.unique())
    for k in ks:
        x = c[c.k == k].net_c
        ax.scatter(k + RNG.uniform(-0.18, 0.18, len(x)), x, s=6, color="#257de0", alpha=0.35, lw=0)
        ax.plot([k - 0.28, k + 0.28], [x.median()] * 2, color=INK, lw=2)
        ax.text(k, ax.get_ylim()[1], "", fontsize=7)
    lo, hi = np.percentile(c.net_c, [0.5, 99.5])
    ax.set_ylim(lo - 10, hi + 75)
    for k in ks:
        x = c[c.k == k].net_c
        ax.text(k, hi + 70, f"n={len(x)}\n{100 * (x > 0).mean():.0f}%>0", ha="center", va="top", fontsize=6.5, color=INK2)
    ax.set_xticks(ks, [str(int(k)) if k < 8 else "8+" for k in ks])
    ax.set_xlabel("theorems derived from G (rule c)")
    ax.set_ylabel("net tokens removed by the candidate")
    ax.set_title("verified candidates, all runs; bar = median")
    zero(ax)
    save(fig, "fig07_targets_vs_net")


def fig_curves(curves, runs):
    """8. cumulative LLM tokens vs cumulative net compression (mean step curve over sets)."""
    r = runs[(runs.stage == "search") & (runs["mode"] == "independent") & (runs.base == "golfed")]
    fig, axes = plt.subplots(1, 2, figsize=(9.6, 3.5))
    for ax, n in zip(axes, (32, 128)):
        rr = r[r["size"] == n][["library", "run", "method", "set"]]
        full = rr.groupby("set").method.nunique()
        rr = rr[rr.set.isin(full[full == full.max()].index)]        # sets that have every method
        d = curves.merge(rr, on=["library", "run"])
        if not len(d):
            ax.set_visible(False)
            continue
        for m, color in METHODS.items():
            dm = d[d.method == m]
            if not len(dm):
                continue
            end = dm.groupby("library").cum_llm_tokens.max().mean()
            grid = np.linspace(0, end, 200)
            ys = []
            for _, g in dm.groupby("library"):
                g = g.sort_values("order")
                x, y = np.r_[0, g.cum_llm_tokens], np.r_[0, g.cum_net_c]
                ys.append(y[np.searchsorted(x, grid, side="right") - 1])     # value held after the last group
            y = np.mean(ys, axis=0)
            ax.plot(grid / 1e6, y, color=color, lw=1.8, label=MLABEL[m])
            ax.plot([grid[-1] / 1e6], [y[-1]], color=color, marker="o", ms=4)
        ax.set_title(f"{n} statements, mean over {rr.set.nunique()} sets")
        ax.set_xlabel("cumulative LLM tokens of the generalization tasks (millions)")
        zero(ax)
    axes[0].set_ylabel("cumulative net tokens removed (rule c)")
    axes[0].legend(fontsize=7, loc="upper left")
    save(fig, "fig08_budget_curves")


def fig_orders(stats):
    """9. golf and generalization in different orders."""
    O = pd.DataFrame(stats.get("orders", []))
    if not len(O):
        return
    O = O.rename(columns={O.columns[0]: "set"})
    cols = [("golf_only", "golf only", "#9c9c9c"), ("generalize_only", "generalize only", "#f2a600"),
            ("golf_then_generalize", "golf → generalize", "#257de0"), ("generalize_then_golf", "generalize → golf", "#f47230")]
    fig, axes = plt.subplots(1, 3, figsize=(9.6, 3.0), sharex=True)
    for ax, (dom, (name, _)) in zip(axes, DOM.items()):
        d = O[O.set.str.startswith(dom)]
        for i, (c, label, color) in enumerate(cols):
            x = 100 * (1 - d[c] / d.generated)
            ax.scatter(x, i + RNG.uniform(-0.12, 0.12, len(x)), s=12, color=color, alpha=0.7, lw=0)
            if len(x) > 1:
                lo, hi = ci(x)
                ax.errorbar([x.mean()], [i], xerr=[[x.mean() - lo], [hi - x.mean()]], color=INK, marker="o", ms=5, lw=1.6, zorder=3)
                ax.text(hi + 0.8, i, f"{x.mean():.1f}%", va="center", fontsize=7.5)
        ax.set_yticks(range(4), [c[1] for c in cols] if ax is axes[0] else [""] * 4)
        ax.invert_yaxis()
        ax.grid(axis="y", visible=False)
        ax.set_title(f"{name} ({len(d)} sets)")
        ax.set_xlabel("token reduction from the generated library (%)" if dom == "sums" else "")
        ax.set_xlim(left=0)
    save(fig, "fig09_processing_order")


def fig_categories(c):
    """10. kinds of generalization: counts and net compression."""
    if "majority" not in c:
        return
    c = c.copy()
    c["majority"] = c.majority.fillna("")
    cats = [k for k in CAT if (c.majority == k).any()]
    fig, axes = plt.subplots(1, 3, figsize=(11, 3.3), sharey=True)
    n_all = c.groupby("majority").size()
    n_pos = c[c.net_c > 0].groupby("majority").size()
    y = np.arange(len(cats))
    axes[0].barh(y, [n_all.get(k, 0) for k in cats], height=0.6, color="#b6d5f8", label="verified")
    axes[0].barh(y, [n_pos.get(k, 0) for k in cats], height=0.6, color="#257de0", label="net > 0 (rule c)")
    for i, k in enumerate(cats):
        axes[0].text(n_all.get(k, 0), i, f" {n_all.get(k, 0)} / {n_pos.get(k, 0)}", va="center", fontsize=7.5)
    axes[0].set_xlabel("verified candidates (majority label of 3 LLM classifiers)")
    axes[0].legend(fontsize=7, loc="lower right")
    for i, k in enumerate(cats):
        x = c[c.majority == k]
        axes[1].scatter(x.net_c.clip(-150, 300), i + RNG.uniform(-0.2, 0.2, len(x)), s=5, color="#257de0", alpha=0.35, lw=0)
        axes[1].plot([x.net_c.median()] * 2, [i - 0.3, i + 0.3], color=INK, lw=2)
        if "inst_fraction" in x:
            f = x.inst_fraction.dropna()
            axes[2].barh(i, 100 * (f >= 0.5).mean() if len(f) else 0, height=0.6, color="#00b894")
            axes[2].text(100 * (f >= 0.5).mean() if len(f) else 0, i, f" {int((f >= 0.5).sum())}/{len(f)}", va="center", fontsize=7.5)
    axes[1].set_xlabel("net tokens removed per candidate (rule c; clipped to −150…300)")
    zero(axes[1], False)
    axes[2].set_xlabel("candidates whose targets are instances of G\n(Lean test, ≥ half of the targets) (%)")
    axes[0].set_yticks(y, [CAT[k] for k in cats])
    axes[0].invert_yaxis()
    for ax in axes:
        ax.grid(axis="y", visible=False)
    save(fig, "fig10_categories")


def load_candidates(runs):
    c = pd.read_csv(RES / "candidates.csv")
    c = c[~c.library.str.startswith(("dev", "ctrl"))].copy()
    c["saving_c"] = c.net_c + c.intro_cost
    c["task"] = c["rank"].map(lambda r: f"task{r:03d}")
    for name in ("labels.csv", "judge.csv"):
        p = RES / name
        if p.exists():
            x = pd.read_csv(p)
            keep = [k for k in ("library", "run", "task", "majority", "n_agree", "inst_fraction", "mathlib_exact",
                                "mathlib_auto") if k in x]
            c = c.merge(x[keep], on=["library", "run", "task"], how="left")
    p = RES / "nontrivial.csv"
    if p.exists():
        c = c.merge(pd.read_csv(p)[["library", "run", "task", "nontrivial"]], on=["library", "run", "task"], how="left")
    return c


def main():
    import json
    runs = pd.read_csv(RES / "runs.csv")
    libs = pd.read_csv(RES / "libraries.csv")
    curves = pd.read_csv(RES / "curves.csv")
    runs = runs[~runs.domain.isin(["ctrl", "dev"])]
    libs = libs[~libs.domain.isin(["ctrl", "dev"])]
    ind = runs[(runs.stage == "search") & (runs["mode"] == "independent")]
    c = load_candidates(runs)
    stats = json.loads((RES / "stats.json").read_text()) if (RES / "stats.json").exists() else {}
    for f, args in ((fig_scale_ratio, (ind,)), (fig_scale_counts, (ind, c, runs)), (fig_h2, (runs, libs)),
                    (fig_domains, (ind, libs)), (fig_methods, (ind,)), (fig_intro_saving, (c,)),
                    (fig_targets_net, (c,)), (fig_curves, (curves, runs)), (fig_orders, (stats,)),
                    (fig_categories, (c,))):
        try:
            f(*args)
        except Exception as e:                       # a figure whose data are not there yet
            print(f"skipped {f.__name__}: {type(e).__name__}: {e}")


if __name__ == "__main__":
    main()
