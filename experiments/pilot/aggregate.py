"""Collect pilot outputs into CSV tables (no API, no Lean).

  results/pilot/generation.csv   one row per library: statement statuses, sizes, cost
  results/pilot/runs.csv         one row per library x stage (golf / search method)
  results/pilot/candidates.csv   one row per generalization attempt that produced Lean code
  results/pilot/curves.csv       cumulative budget vs cumulative net compression, per task
"""
import csv
import json
import os
import sys
from pathlib import Path

TAG = os.environ.get("PILOT_TAG", "pilot")     # pilot = OpenRouter preliminary run; pilot2 = Bedrock
DATA, RES = Path("datasets") / TAG, Path("results") / TAG


def write(name, rows):
    if not rows:
        return
    keys = list(dict.fromkeys(k for r in rows for k in r))
    with open(RES / name, "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=keys)
        w.writeheader()
        w.writerows(rows)
    print(f"{name}: {len(rows)} rows")


def main():
    gen, runs, cands, curves = [], [], [], []
    for mp in sorted(DATA.glob("*/meta.json")):
        m = json.loads(mp.read_text())
        log = json.loads((mp.parent / "generation_log.json").read_text())
        sc = m["status_counts"]
        valid = sc.get("accepted", 0) + sc.get("proof_failed", 0)
        attempts = [len(r.get("attempts", [])) for r in log if r["status"] == "accepted"]
        gen.append({
            "library": m["library"], "role": m["spec"].get("role"), "mode": m["mode"],
            "proposed": len(log), **{k: sc.get(k, 0) for k in
                                     ("format_invalid", "statement_invalid", "duplicate",
                                      "proof_failed", "accepted")},
            "proof_success_rate": round(sc.get("accepted", 0) / valid, 3) if valid else "",
            "mean_attempts_accepted": round(sum(attempts) / len(attempts), 2) if attempts else "",
            "tokens": m["totals"]["tokens"], "term_size": m["totals"]["term_size"],
            "tokens_per_theorem": round(m["totals"]["tokens"] / max(1, m["n_theorems"]), 1),
            "prover_model": m["prover"]["model"], "prover_cost_usd": m["prover"]["cost_usd"],
            "prover_calls": m["prover"]["calls"],
        })
    for mp in sorted(RES.glob("*/*/meta.json")):
        lib, run = mp.parent.parent.name, mp.parent.name
        m = json.loads(mp.read_text())
        events = [json.loads(x) for x in (mp.parent / "events.jsonl").read_text().splitlines()]
        row = {"library": lib, "run": run, "stage": m["stage"],
               "tokens_before": m["before"]["tokens"], "tokens_after": m["after"]["tokens"],
               "net_tokens": m["net_tokens"], "ratio": m["ratio_tokens"],
               "term_before": m["before"]["term_size"], "term_after": m["after"]["term_size"],
               "tasks": len(events), "tasks_accepted": sum(e["accepted"] for e in events),
               "llm_calls": m["llm"]["calls"], "prompt_tokens": m["llm"]["prompt_tokens"],
               "completion_tokens": m["llm"]["completion_tokens"], "cost_usd": m["llm"]["cost_usd"],
               "lean_verifications": events[-1]["cum_lean_verifications"] if events else 0,
               "seconds": events[-1]["cum_seconds"] if events else 0}
        llm_tok = row["prompt_tokens"] + row["completion_tokens"]
        row["net_per_1k_llm_tokens"] = round(1000 * row["net_tokens"] / llm_tok, 3) if llm_tok else ""
        if m["stage"] != "golf":
            row["targets_generalized"] = sum(len(e["targets"]) for e in events if e["accepted"])
            row["tasks_declined"] = sum(e.get("stop_reason") == "declined" for e in events)
            row["tasks_verified_no_gain"] = sum(
                (not e["accepted"]) and any(a["verified"] for a in e["attempts"]) for e in events)
        runs.append(row)
        for e in events:
            curves.append({"library": lib, "run": run, "order": e["order"],
                           "accepted": e["accepted"], "cum_net_tokens": e["cum_net_tokens"],
                           "cum_ratio": round(e["cum_net_tokens"] / m["before"]["tokens"], 4),
                           "cum_llm_tokens": e["cum_prompt_tokens"] + e["cum_completion_tokens"],
                           "cum_llm_calls": e["cum_llm_calls"], "cum_cost_usd": e["cum_cost_usd"],
                           "cum_lean_verifications": e["cum_lean_verifications"],
                           "cum_seconds": e["cum_seconds"]})
        for tp in sorted(mp.parent.glob("task*/result.json")):
            r = json.loads(tp.read_text())
            for a in r["attempts"]:
                if not a.get("compression"):
                    continue
                intro = sum(d["tokens"] for d in a.get("new_decls") or [])
                net = a["compression"]["tokens"]["net"]
                cands.append({
                    "library": lib, "run": run, "task": tp.parent.name, "attempt": a["index"],
                    "status": a["status"], "verified": a["report"]["accepted"],
                    "failed_checks": " ".join(c["name"] for c in a["report"]["checks"]
                                              if not c["passed"]),
                    "n_targets": len(r["targets"]), "targets": " ".join(r["targets"]),
                    "new_decls": " ".join(d["name"] for d in a.get("new_decls") or []),
                    "new_types": " || ".join(d["type"] for d in a.get("new_decls") or []),
                    "intro_cost_tokens": intro, "rewrite_saving_tokens": net + intro,
                    "net_tokens": net, "net_term_size": a["compression"]["term_size"]["net"]})
    write("generation.csv", gen)
    write("runs.csv", runs)
    write("candidates.csv", cands)
    write("curves.csv", curves)


if __name__ == "__main__":
    sys.exit(main())
