"""Figures for the pilot report, from the aggregate CSVs (no API, no Lean).
Usage: PILOT_TAG=pilot2 python experiments/pilot/figures.py      -> docs/figures/<tag>/*.png
The development library is excluded. Every figure has its numbers in a CSV under results/<tag>/.
"""
import csv
import os
from collections import defaultdict
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

TAG = os.environ.get("PILOT_TAG", "pilot")
RES, OUT = Path("results") / TAG, Path("docs/figures") / TAG
INK, INK2, GRID, AXIS = "#191919", "#666666", "#e7e7e7", "#c2c2c2"
# fixed colour per entity (never by rank); validated with the dataviz palette validator
METHODS = {"llm": "#257de0", "syntactic": "#f47230", "dependency": "#00b894", "random": "#f2a600"}
BASE = {"raw": "#257de0", "golfed": "#f47230"}
LIB_NAMES = {"nt": "number theory", "sums": "finite sums", "ineq": "inequalities",
             "ctrl": "controlled families"}

plt.rcParams.update({"font.size": 9, "axes.edgecolor": AXIS, "axes.labelcolor": INK2,
                     "xtick.color": INK2, "ytick.color": INK2, "text.color": INK,
                     "axes.spines.top": False, "axes.spines.right": False,
                     "axes.grid": True, "grid.color": GRID, "grid.linewidth": 0.6,
                     "axes.axisbelow": True, "figure.dpi": 150, "savefig.bbox": "tight"})


def rows(name):
    with open(RES / f"{name}.csv", encoding="utf-8") as f:
        return [r for r in csv.DictReader(f) if r["library"] in LIBS]


def base_of(run):
    return "raw" if run.startswith("raw") else "golfed"


def fig_breakdown(runs):
    """Share of the generated library removed by each stage, per library."""
    stages = [("golf", "golf only (no new theorem)", "#9c9c9c")] + \
             [("raw_llm", "generalization on the raw library (llm groups)", "#0f4a96")] + \
             [(f"golfed_{m}", f"generalization after golf ({m} groups)", c) for m, c in METHODS.items()]
    by = {(r["library"], r["run"]): r for r in runs}
    fig, axes = plt.subplots(1, len(LIBS), figsize=(2.9 * len(LIBS), 3.0), sharey=True, sharex=True)
    for ax, lib in zip(axes, LIBS):
        for i, (run, _label, color) in enumerate(stages):
            r = by.get((lib, run))
            if r is None:
                ax.text(0.2, i, "not run", va="center", color=INK2, fontsize=8)
                continue
            v = 100 * float(r["ratio"])
            ax.barh(i, v, height=0.62, color=color)
            ax.text(v + 0.6, i, f"{v:.1f}%", va="center", fontsize=8)
        ax.set_title(f"{LIB_NAMES.get(lib, lib)}", fontsize=9, loc="left")
        ax.set_yticks(range(len(stages)), [s[1] for s in stages])
        ax.invert_yaxis()
        ax.grid(axis="y", visible=False)
        ax.set_xlabel("net token reduction (%)")
    axes[0].set_xlim(0, max(45, axes[0].get_xlim()[1] * 1.12))
    fig.suptitle("Net compression by stage (share of the input library's Lean tokens removed)",
                 x=0.01, y=1.04, ha="left", fontsize=10)
    fig.savefig(OUT / "breakdown.png")
    plt.close(fig)


def fig_cost_saving(cands):
    """Verified candidates: tokens added by the new declarations vs tokens saved in the targets."""
    ver = [r for r in cands if r["verified"] == "True" and r["intro_cost_tokens"]]
    fig, axes = plt.subplots(1, 2, figsize=(7.4, 3.5), sharex=True, sharey=True)
    lim = max([float(r["intro_cost_tokens"]) for r in ver] +
              [float(r["rewrite_saving_tokens"]) for r in ver] + [10]) * 1.08
    lo = min([float(r["rewrite_saving_tokens"]) for r in ver] + [0]) * 1.08
    for ax, base in zip(axes, ("raw", "golfed")):
        sub = [r for r in ver if base_of(r["run"]) == base]
        ax.plot([0, lim], [0, lim], color=AXIS, linewidth=1)
        ax.text(lim * 0.97, lim * 0.9, "break-even", color=INK2, fontsize=8, ha="right")
        for acc, marker, face in ((False, "o", "none"), (True, "o", BASE[base])):
            pts = [r for r in sub if (r["status"] == "accepted") == acc]
            ax.scatter([float(r["intro_cost_tokens"]) for r in pts],
                       [float(r["rewrite_saving_tokens"]) for r in pts], s=26, marker=marker,
                       facecolors=face, edgecolors=BASE[base], linewidths=1.2,
                       label=("adopted" if acc else "verified, not adopted"))
        n_pos = sum(1 for r in sub if float(r["net_tokens"]) > 0)
        ax.set_title(f"{'raw library' if base == 'raw' else 'after golf'}: "
                     f"{n_pos} of {len(sub)} with net > 0", fontsize=9, loc="left")
        ax.set_xlabel("tokens added by new declarations")
        ax.set_xlim(0, lim)
        ax.set_ylim(lo, lim)
        ax.legend(frameon=False, fontsize=8, loc="upper left")
    axes[0].set_ylabel("tokens saved in the rewritten targets")
    fig.suptitle("Introduction cost vs saving of verified generalization candidates",
                 x=0.01, y=1.02, ha="left", fontsize=10)
    fig.savefig(OUT / "cost_vs_saving.png")
    plt.close(fig)


def fig_net_distribution(cands):
    """Net compression of every verified candidate, one row per library and base."""
    ver = [r for r in cands if r["verified"] == "True"]
    keys = [(lib, b) for lib in LIBS for b in ("raw", "golfed")]
    fig, ax = plt.subplots(figsize=(7.2, 0.42 * len(keys) + 1.2))
    for i, (lib, b) in enumerate(keys):
        xs = sorted(float(r["net_tokens"]) for r in ver
                    if r["library"] == lib and base_of(r["run"]) == b)
        seen = defaultdict(int)
        for x in xs:                      # stack identical values instead of overplotting
            k = round(x / 4)
            ax.scatter(x, i - 0.09 * seen[k], s=22, facecolors=BASE[b] if x > 0 else "none",
                       edgecolors=BASE[b], linewidths=1.1)
            seen[k] += 1
        ax.text(1.01, i, f"n={len(xs)}", transform=ax.get_yaxis_transform(), va="center",
                fontsize=8, color=INK2)
    ax.axvline(0, color=AXIS, linewidth=1)
    ax.set_yticks(range(len(keys)), [f"{LIB_NAMES.get(l, l)} · {'raw' if b == 'raw' else 'after golf'}"
                                     for l, b in keys])
    ax.invert_yaxis()
    ax.grid(axis="y", visible=False)
    ax.set_xlabel("net tokens removed by the candidate (filled: > 0)")
    ax.set_title("Net compression of verified generalization candidates (all methods)",
                 fontsize=10, loc="left")
    fig.savefig(OUT / "net_distribution.png")
    plt.close(fig)


def fig_curves(curves):
    """Cumulative net compression against cumulative LLM tokens, failures included."""
    fig, axes = plt.subplots(1, len(LIBS), figsize=(2.9 * len(LIBS), 2.9), sharey=True)
    for ax, lib in zip(axes, LIBS):
        for m, color in METHODS.items():
            pts = sorted((r for r in curves if r["library"] == lib and r["run"] == f"golfed_{m}"),
                         key=lambda r: int(r["order"]))
            if not pts:
                continue
            xs = [0] + [float(r["cum_llm_tokens"]) / 1000 for r in pts]
            ys = [0] + [float(r["cum_net_tokens"]) for r in pts]
            ax.step(xs, ys, where="post", color=color, linewidth=2, label=m)
        ax.set_title(LIB_NAMES.get(lib, lib), fontsize=9, loc="left")
        ax.set_xlabel("cumulative LLM tokens (thousands)")
    axes[0].set_ylabel("cumulative net tokens removed")
    # flat curves coincide at zero, so identity goes in a legend rather than end labels
    handles, labels = axes[0].get_legend_handles_labels()
    fig.legend(handles, labels, frameon=False, fontsize=8, ncol=4, loc="lower left",
               bbox_to_anchor=(0.01, -0.2), title="candidate groups chosen by", title_fontsize=8,
               alignment="left")
    fig.suptitle("Compression curves on the golfed libraries, by candidate-group method "
                 "(every attempt counted)", x=0.01, y=1.04, ha="left", fontsize=10)
    fig.savefig(OUT / "curves.png")
    plt.close(fig)


def fig_breakeven(be):
    """Break-even number of targets of every verified candidate (post-hoc analysis)."""
    keys = [(lib, b) for lib in LIBS for b in ("raw", "golfed")]
    fig, ax = plt.subplots(figsize=(7.4, 0.5 * len(keys) + 1.3))
    ax.axvspan(2, 4, color="#f0f0f0", zorder=0)
    ax.text(2.05, -0.75, "group sizes tried (2-4)", fontsize=8, color=INK2, va="center")
    for i, (lib, b) in enumerate(keys):
        sub = [r for r in be if r["library"] == lib and r["base"] == b]
        xs = sorted(int(r["breakeven_targets"]) for r in sub if r["breakeven_targets"])
        seen = defaultdict(int)
        for x in xs:
            ax.scatter(x, i - 0.1 * seen[x] + 0.15, s=20, facecolors=BASE[b], edgecolors="white",
                       linewidths=0.6)
            seen[x] += 1
        ax.text(1.01, i, f"{len(sub) - len(xs)} of {len(sub)} never",
                transform=ax.get_yaxis_transform(), va="center", fontsize=8, color=INK2)
    ax.set_xscale("log")
    ax.set_xticks([1, 2, 4, 8, 16, 32, 64], ["1", "2", "4", "8", "16", "32", "64"])
    ax.set_ylim(len(keys) - 0.4, -1.1)
    ax.set_yticks(range(len(keys)), [f"{LIB_NAMES.get(l, l)} · {'raw' if b == 'raw' else 'after golf'}"
                                     for l, b in keys])
    ax.grid(axis="y", visible=False)
    ax.set_xlabel("targets needed for net > 0 (introduction cost / mean saving per target; log scale)")
    ax.set_title("Break-even size of verified generalizations; 'never' = derivations not shorter "
                 "than the proofs", fontsize=10, loc="left")
    fig.savefig(OUT / "breakeven.png")
    plt.close(fig)


if __name__ == "__main__":
    OUT.mkdir(parents=True, exist_ok=True)
    with open(RES / "generation.csv", encoding="utf-8") as f:
        LIBS = [r["library"] for r in csv.DictReader(f) if r["role"] != "dev"]
    LIBS.sort(key=lambda l: list(LIB_NAMES).index(l) if l in LIB_NAMES else 99)
    runs, cands, curves = rows("runs"), rows("candidates"), rows("curves")
    fig_breakdown(runs)
    fig_cost_saving(cands)
    fig_net_distribution(cands)
    fig_curves(curves)
    if (RES / "breakeven.csv").exists():
        fig_breakeven(rows("breakeven"))
    print("wrote", sorted(p.name for p in OUT.glob("*.png")))
