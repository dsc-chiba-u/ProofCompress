"""Post-hoc (exploratory) analyses of existing pilot runs. No API; Lean runs in the sandbox.
Planned after the pilot2 results were seen (docs/experiment_design.md §11, 2026-12-14),
so nothing here is a pre-registered analysis.

  PILOT_TAG=pilot2 python experiments/pilot/posthoc.py [-j 12]

  results/<tag>/breakeven.csv    one row per verified candidate: introduction cost, saving per
                                 target, break-even number of targets
  results/<tag>/transplant.csv   candidates found on the raw library, re-evaluated on the golfed
                                 library (same G, same derivations; only the baseline changes)
  results/<tag>/orders.csv       library-level comparison of processing orders
  results/<tag>/funnel.csv       per run: groups -> declined / unverified / verified / net > 0

Break-even model: a new theorem costs c tokens once; each derived target saves s tokens on
average (old proof minus derivation). n targets give n*s - c, positive iff n > c/s. The
break-even n* = floor(c/s) + 1 assumes further instances would save the same s, which is an
extrapolation, not an observation.
"""
import argparse
import csv
import json
import math
import os
import sys
import tempfile
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from proofcompress.generalize import ResponseFormatError, assemble, parse_response
from proofcompress.library import CompileError, analyze
from proofcompress.verify import verify_compression

TAG = os.environ.get("PILOT_TAG", "pilot")
RES = Path("results") / TAG


def decl_tokens(lib):
    return {n: {"tokens": d.stats["tokens"], "proof": d.value_stats.get("tokens", 0)}
            for n, d in lib.decls.items()}


def job_sizes(args):
    """Per-declaration sizes of one source file."""
    key, source, module = args
    with tempfile.TemporaryDirectory() as tmp:
        try:
            lib = analyze(source, module, Path(tmp))
        except CompileError as e:
            return key, {"error": e.output[:300]}
        return key, {"decls": decl_tokens(lib), "total": lib.totals()["tokens"]}


def job_transplant(args):
    """Apply proposals (in order) to the golfed library; verify each one."""
    key, golf_src, module, steps, policy = args
    out = []
    with tempfile.TemporaryDirectory() as tmp:
        lib = analyze(golf_src, module, Path(tmp) / "base")
        start = lib.totals()["tokens"]
        for i, (sid, response, targets) in enumerate(steps):
            rec = {"id": sid}
            try:
                prop = parse_response(response, targets)
                src = assemble(lib, prop)
                rep = verify_compression(lib, src, Path(tmp) / f"s{i}", targets=targets)
            except (ResponseFormatError, KeyError, ValueError) as e:
                out.append({**rec, "verified": False, "detail": str(e)[:200]})
                continue
            rec["verified"] = rep.accepted
            if rep.after is None:
                rec["detail"] = rep.compile_output[:200]
            else:
                rec["net"] = lib.totals()["tokens"] - rep.after.totals()["tokens"]
                rec["detail"] = " ".join(c.name for c in rep.failed)
                before, after = decl_tokens(lib), decl_tokens(rep.after)
                rec["intro"] = sum(after[n]["tokens"] for n in rep.new_decls if n in after)
                rec["target_proof_before"] = [before[t]["proof"] for t in targets]
                rec["target_proof_after"] = [after[t]["proof"] for t in targets]
                apply = rep.accepted and (policy == "all" or (policy == "gain" and rec["net"] > 0))
                if apply:
                    lib = rep.after
                rec["applied"] = bool(apply)
            out.append(rec)
        return key, {"start": start, "end": lib.totals()["tokens"], "steps": out}


def write(name, rows):
    keys = list(dict.fromkeys(k for r in rows for k in r))
    with open(RES / name, "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=keys)
        w.writeheader()
        w.writerows(rows)
    print(f"{name}: {len(rows)} rows")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("-j", type=int, default=12)
    a = ap.parse_args()
    libs = sorted(d.name for d in RES.iterdir()
                  if d.is_dir() and any(d.glob("*/meta.json")) and not d.name.startswith("dev_"))

    tasks, size_jobs = [], {}
    for lib in libs:
        for mp in sorted((RES / lib).glob("*/meta.json")):
            run = mp.parent.name
            if run == "golf":
                continue
            for tp in sorted(mp.parent.glob("task*/result.json")):
                r = json.loads(tp.read_text())
                before = next(tp.parent.glob("*.before.lean"))
                module = before.name.split(".")[0]
                bkey = f"{lib}/{run}/{tp.parent.name}/before"
                size_jobs[bkey] = (bkey, before.read_text(encoding="utf-8"), module)
                for att in r["attempts"]:
                    if att.get("report") and att["report"]["accepted"]:
                        akey = f"{lib}/{run}/{tp.parent.name}/{att['index']}"
                        size_jobs[akey] = (akey, att["after_source"], module)
                tasks.append((lib, run, tp.parent.name, module, r))

    with ProcessPoolExecutor(a.j) as ex:
        sizes = dict(ex.map(job_sizes, size_jobs.values()))

    # ---- break-even -----------------------------------------------------------------
    be, funnel = [], {}
    for lib, run, task, module, r in tasks:
        f = funnel.setdefault((lib, run), {"library": lib, "run": run, "groups": 0, "declined": 0,
                                           "no_verified_candidate": 0, "verified_no_gain": 0,
                                           "accepted": 0})
        f["groups"] += 1
        ver = [x for x in r["attempts"] if x.get("report") and x["report"]["accepted"]]
        f["accepted" if r["accepted"] else "declined" if r["stop_reason"] == "declined"
          else "verified_no_gain" if ver else "no_verified_candidate"] += 1
        b = sizes[f"{lib}/{run}/{task}/before"]["decls"]
        for att in ver:
            s = sizes[f"{lib}/{run}/{task}/{att['index']}"]
            if "error" in s:
                continue
            ad = s["decls"]
            new = [n for n in ad if n not in b]
            c = sum(ad[n]["tokens"] for n in new)
            sav = [b[t]["tokens"] - ad[t]["tokens"] for t in r["targets"]]
            n, mean = len(sav), sum(sav) / len(sav)
            be.append({
                "library": lib, "run": run, "base": "raw" if run.startswith("raw") else "golfed",
                "task": task, "attempt": att["index"], "status": att["status"],
                "n_targets": n, "new_decls": " ".join(new), "intro_cost_tokens": c,
                "target_proof_tokens_before": " ".join(str(b[t]["proof"]) for t in r["targets"]),
                "derivation_tokens": " ".join(str(ad[t]["proof"]) for t in r["targets"]),
                "saving_per_target": " ".join(map(str, sav)),
                "mean_saving_per_target": round(mean, 2),
                "mean_derivation_tokens": round(sum(ad[t]["proof"] for t in r["targets"]) / n, 2),
                "mean_proof_tokens_before": round(sum(b[t]["proof"] for t in r["targets"]) / n, 2),
                "net_tokens": sum(sav) - c,
                "breakeven_targets": (math.floor(c / mean) + 1) if mean > 0 else "",
                "extra_targets_needed": max(0, math.floor(c / mean) + 1 - n) if mean > 0 else "",
            })
    write("breakeven.csv", be)
    write("funnel.csv", list(funnel.values()))

    # ---- raw-library candidates on the golfed library ---------------------------------
    tjobs, index = [], {}
    for lib in libs:
        raw = [(task, module, r) for l, run, task, module, r in tasks if l == lib and run == "raw_llm"]
        if not raw or not (RES / lib / "golf" / f"{raw[0][1]}.lean").exists():
            continue
        module = raw[0][1]
        golf_src = (RES / lib / "golf" / f"{module}.lean").read_text(encoding="utf-8")
        accepted_steps = []
        for task, _m, r in raw:
            for att in r["attempts"]:
                if not (att.get("report") and att["report"]["accepted"]):
                    continue
                sid = f"{lib}/{task}/{att['index']}"
                index[sid] = (lib, task, att, r)
                # each verified candidate alone on the golfed library
                tjobs.append((f"single:{sid}", golf_src, module,
                              [(sid, att["response"], r["targets"])], "none"))
                if att["status"] == "accepted":
                    accepted_steps.append((sid, att["response"], r["targets"]))
        # every candidate that was adopted on the raw library, kept regardless of its net on the
        # golfed library: composite of "generalize first, then golf the remaining proofs"
        tjobs.append((f"all:{lib}", golf_src, module, accepted_steps, "all"))
        # the same candidates, each kept only if it shortens the golfed library
        tjobs.append((f"gain:{lib}", golf_src, module, accepted_steps, "gain"))
    with ProcessPoolExecutor(a.j) as ex:
        tres = dict(ex.map(job_transplant, tjobs))

    tr = []
    for key, v in tres.items():
        if not key.startswith("single:"):
            continue
        s = v["steps"][0]
        lib, task, att, r = index[s["id"]]
        raw_net = att["compression"]["tokens"]["net"]
        row = {"library": lib, "task": task, "attempt": att["index"], "status_on_raw": att["status"],
               "n_targets": len(r["targets"]), "net_on_raw": raw_net,
               "verified_on_golfed": s["verified"], "net_on_golfed": s.get("net", ""),
               "intro_cost_tokens": s.get("intro", ""),
               "golfed_proof_tokens": " ".join(map(str, s.get("target_proof_before", []))),
               "derivation_tokens": " ".join(map(str, s.get("target_proof_after", []))),
               "detail": s.get("detail", "")}
        if s.get("intro") is not None and s.get("target_proof_before"):
            sav = [x - y for x, y in zip(s["target_proof_before"], s["target_proof_after"])]
            mean = sum(sav) / len(sav)
            row["mean_saving_per_target_on_golfed"] = round(mean, 2)
            row["breakeven_targets_on_golfed"] = (math.floor(s["intro"] / mean) + 1) if mean > 0 else ""
        tr.append(row)
    tr.sort(key=lambda x: (x["library"], x["task"], x["attempt"]))
    write("transplant.csv", tr)

    runs = {(r["library"], r["run"]): r for r in csv.DictReader(open(RES / "runs.csv"))}
    gen = {r["library"]: int(r["tokens"]) for r in csv.DictReader(open(RES / "generation.csv"))}
    orders = []
    for lib in libs:
        if f"all:{lib}" not in tres or (lib, "golfed_llm") not in runs or lib not in gen:
            continue
        g, x = gen[lib], lambda run, k: int(runs[(lib, run)][k])
        al, ga = tres[f"all:{lib}"], tres[f"gain:{lib}"]
        orders.append({
            "library": lib, "generated_tokens": g,
            "golf_only": x("golf", "tokens_after"),
            "golf_then_generalize_llm": x("golfed_llm", "tokens_after"),
            "generalize_raw_only": x("raw_llm", "tokens_after"),
            "generalize_raw_then_golfed_rest": al["end"],
            "search_raw_keep_if_gain_on_golfed": ga["end"],
            "raw_adopted": len(al["steps"]),
            "raw_adopted_verified_on_golfed": sum(s["verified"] for s in al["steps"]),
            "raw_adopted_gain_on_golfed": sum(bool(s.get("applied")) for s in ga["steps"]),
        })
    write("orders.csv", orders)
    (RES / "posthoc_transplant.json").write_text(json.dumps(tres, indent=1), encoding="utf-8")


if __name__ == "__main__":
    sys.exit(main())
