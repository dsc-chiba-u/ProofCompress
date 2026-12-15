"""Collect Phase 2 outputs into CSV tables (no API, no Lean).

  results/phase2/generation.csv   one row per generated library (pools, sequential libraries)
  results/phase2/libraries.csv    one row per library used in a search: sizes before/after golf
  results/phase2/runs.csv         one row per search run (three adoption rules, budgets)
  results/phase2/candidates.csv   one row per group with a verified candidate
  results/phase2/groups.csv       one row per group (funnel)
  results/phase2/curves.csv       cumulative budget vs cumulative net compression per group
"""
import csv
import json
import re
from pathlib import Path

DATA, RES = Path("datasets/phase2"), Path("results/phase2")
FIXED_K = 8


def write(name, rows):
    if not rows:
        return
    keys = list(dict.fromkeys(k for r in rows for k in r))
    with open(RES / name, "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=keys)
        w.writeheader()
        w.writerows(rows)
    print(f"{name}: {len(rows)} rows")


def parse_lib(lib: str) -> dict:
    """nt3_n064 / nt3_seq2 / nt3_pool / ctrl12 -> set, domain, kind, size, mode."""
    if lib == "ctrl12":
        return {"set": "ctrl12", "domain": "ctrl", "kind": "ctrl", "size": 54, "mode": "independent"}
    s, kind = lib.split("_")
    dom = re.match(r"[a-z]+", s).group(0)
    if kind.startswith("seq"):
        return {"set": s, "domain": dom, "kind": kind, "size": 32, "mode": "sequential", "order": int(kind[3:])}
    return {"set": s, "domain": dom, "kind": kind, "size": int(kind[1:]) if kind[1:].isdigit() else 0,
            "mode": "independent"}


def main():
    gen = []
    for mp in sorted(DATA.glob("*/pool/meta.json")) + sorted(DATA.glob("*_seq*/meta.json")):
        m = json.loads(mp.read_text())
        log = json.loads((mp.parent / "generation_log.json").read_text())
        sc = m["status_counts"]
        valid = sc.get("accepted", 0) + sc.get("proof_failed", 0)
        ok = [r for r in log if r["status"] == "accepted"]
        att = [len(r.get("attempts", [])) for r in ok]
        name = mp.parent.parent.name + "_pool" if mp.parent.name == "pool" else mp.parent.name
        pu, su = m["prover"], m.get("statement_generator", {})
        gen.append({"library": name, **parse_lib(name), "proposed": len(log),
                    **{k: sc.get(k, 0) for k in ("format_invalid", "statement_invalid", "duplicate",
                                                 "proof_failed", "accepted")},
                    "proof_success_rate": round(sc.get("accepted", 0) / valid, 4) if valid else "",
                    "mean_attempts_accepted": round(sum(att) / len(att), 3) if att else "",
                    "theorems_with_aux": sum(bool(r.get("aux")) for r in ok),
                    "aux_lemmas": sum(len(r.get("aux_names", [])) for r in ok),
                    "tokens": m["totals"]["tokens"], "n_decls": m["n_theorems"],
                    "prover_calls": pu["calls"], "prover_prompt_tokens": pu["prompt_tokens"],
                    "prover_completion_tokens": pu["completion_tokens"], "prover_cost_usd": pu["cost_usd"],
                    "statement_cost_usd": su.get("cost_usd", 0)})
    write("generation.csv", gen)

    libs = []
    for mp in sorted(RES.glob("*/golf/meta.json")):
        lib = mp.parent.parent.name
        m = json.loads(mp.read_text())
        row = {"library": lib, **parse_lib(lib), "n_theorems": m.get("n_theorems", ""),
               "tokens_raw": m["before"]["tokens"], "tokens_golfed": m["after"]["tokens"],
               "golf_ratio": m["ratio_tokens"]}
        if "llm" in m:
            row.update(golf_cost_usd=m["llm"]["cost_usd"], golf_calls=m["llm"]["calls"],
                       golf_llm_tokens=m["llm"]["prompt_tokens"] + m["llm"]["completion_tokens"],
                       golf_wall_seconds=m.get("wall_seconds", ""))
        libs.append(row)
    write("libraries.csv", libs)

    runs, cands, groups, curves = [], [], [], []
    for mp in sorted(RES.glob("*/*/meta.json")):
        lib, run = mp.parent.parent.name, mp.parent.name
        m = json.loads(mp.read_text())
        if not m["stage"].startswith("search") or lib.startswith("dev"):
            if run.endswith("_golf") and m["stage"] == "golf":       # generalize -> golf
                runs.append({"library": lib, **parse_lib(lib), "run": run, "base": "raw", "method": "llm",
                             "stage": "golf_after_generalize", "tokens_before": m["before"]["tokens"],
                             "tokens_after_c": m["after"]["tokens"], "net_c": m["net_tokens"],
                             "cost_usd": m["llm"]["cost_usd"],
                             "llm_tokens": m["llm"]["prompt_tokens"] + m["llm"]["completion_tokens"],
                             "wall_seconds": m.get("wall_seconds", "")})
            continue
        base, method = run.split("_", 1)
        events = [json.loads(x) for x in (mp.parent / "events.jsonl").read_text().splitlines()]
        tasks = [json.loads(tp.read_text()) for tp in sorted(mp.parent.glob("task*/result.json"))]
        b = m["before"]["tokens"]
        u = m["usage"]
        row = {"library": lib, **parse_lib(lib), "run": run, "base": base, "method": method,
               "stage": "search", "n_theorems": m["n_theorems"], "k_requested": m["search"]["k_groups"],
               "n_groups": m["n_groups"], "tokens_before": b}
        for v in "abc":
            x = m["variants"][v]
            row.update({f"net_{v}": x["net_tokens"], f"ratio_{v}": round(x["net_tokens"] / b, 5),
                        f"adopted_{v}": len(x["adopted"]),
                        f"targets_{v}": sum(len(a["targets"]) for a in x["adopted"]),
                        f"final_check_{v}": x["final_check"],
                        f"dropped_{v}": len(x["dropped_on_whole_library"])})
        row["tokens_after_c"] = b - row["net_c"]
        row.update(groups_verified=sum(t["best"] is not None for t in tasks),
                   groups_declined=sum(t["stop_reason"].startswith("declined") and t["best"] is None
                                       for t in tasks),
                   llm_calls=u.get("calls", 0), llm_tokens=u.get("prompt_tokens", 0) + u.get("completion_tokens", 0),
                   cost_usd=round(u.get("cost_usd", 0), 4), grouping_cost_usd=m["grouping_usage"]["cost_usd"],
                   task_seconds=u.get("seconds", 0), wall_seconds=m["wall_seconds"])
        row["net_c_per_1k_llm_tokens"] = round(1000 * row["net_c"] / row["llm_tokens"], 4) if row["llm_tokens"] else ""
        row["net_c_per_hour"] = round(3600 * row["net_c"] / row["task_seconds"], 2) if row["task_seconds"] else ""
        fx = events[min(FIXED_K, len(events)) - 1] if events else None     # fixed budget: first 8 groups
        if fx:
            row.update(fixed_net_a=fx["cum_net_a"], fixed_net_b=fx["cum_net_b"], fixed_net_c=fx["cum_net_tokens"],
                       fixed_ratio_c=round(fx["cum_net_tokens"] / b, 5), fixed_cost_usd=fx["cum_cost_usd"],
                       fixed_llm_tokens=fx["cum_prompt_tokens"] + fx["cum_completion_tokens"])
        runs.append(row)
        ad = {v: {a["task"]: a for a in m["variants"][v]["adopted"]} for v in "abc"}
        for i, t in enumerate(tasks):
            e = events[i]
            g = {"library": lib, "run": run, "base": base, "method": method, "rank": i + 1,
                 "n_group": len(t["targets"]), "stop_reason": t["stop_reason"][:40],
                 "attempts": " ".join(a["status"] for a in t["attempts"]),
                 "verified": t["best"] is not None,
                 "cost_usd": t.get("usage", {}).get("cost_usd", 0),
                 "llm_tokens": t.get("usage", {}).get("prompt_tokens", 0) + t.get("usage", {}).get("completion_tokens", 0)}
            g.update({f"adopted_{v}": i in ad[v] for v in "abc"})
            groups.append(g)
            curves.append({"library": lib, "run": run, "order": i + 1, "cum_net_a": e["cum_net_a"],
                           "cum_net_b": e["cum_net_b"], "cum_net_c": e["cum_net_tokens"],
                           "cum_llm_tokens": e["cum_prompt_tokens"] + e["cum_completion_tokens"],
                           "cum_cost_usd": e["cum_cost_usd"], "cum_task_seconds": e["cum_task_seconds"],
                           "tokens_before": b})
            if t["best"] is None:
                continue
            bst, ext, va, vc = t["best"], t.get("extension", {}), t["variants"]["a"], t["variants"]["c"]
            sav = list(bst["savings"].values())
            exr = ext.get("results", {})
            exs = [x["saving"] for x in exr.values() if x["status"] == "verified"]
            cands.append({
                **{k: g[k] for k in ("library", "run", "base", "method", "rank", "n_group")},
                "new_decls": " ".join(d["name"] for d in bst["new_decls"]),
                "new_types": " || ".join(d["type"] for d in bst["new_decls"]),
                "packaging_flag": bst["packaging"], "intro_cost": bst["intro_cost"],
                "savings_group": " ".join(map(str, sav)), "sum_saving_group": sum(sav),
                "mean_saving_group": round(sum(sav) / len(sav), 2),
                "n_group_positive": sum(s > 0 for s in sav), "net_a": va["net"],
                "ext_retrieved": len(ext.get("retrieved", [])), "ext_attempted": len(exr),
                "ext_verified": len(exs), "ext_positive": sum(s > 0 for s in exs),
                "savings_ext": " ".join(str(s) for s in exs if s > 0),
                "n_targets_c": len(vc["targets"]), "net_c": vc["net"], "verified_c": vc.get("verified", False),
                "net_b": t["variants"]["b"]["net"], "verified_b": t["variants"]["b"].get("verified", False),
                "n_targets_b": len(t["variants"]["b"]["targets"]),
                **{f"adopted_{v}": i in ad[v] for v in "abc"},
                "adopted_targets_c": len(ad["c"][i]["targets"]) if i in ad["c"] else 0,
                "adopted_net_c": ad["c"][i]["net"] if i in ad["c"] else 0})
    write("runs.csv", runs)
    write("groups.csv", groups)
    write("candidates.csv", cands)
    write("curves.csv", curves)


if __name__ == "__main__":
    main()
