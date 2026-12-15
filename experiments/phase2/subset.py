"""Nested sub-libraries of a statement pool, and statement lists for sequential generation
(docs/phase2_design.md §2.2, §2.3). No API; Lean runs in the sandbox.

  subset.py <set>      e.g. nt1

The valid statements of the pool (proved or not) are shuffled with a fixed seed. The library
of nominal size n consists of the theorems proved among the first n valid statements, so
proof success does not select statements. Golf is per theorem, so the golfed version of a
sub-library is the projection of the golfed pool.

Writes
  datasets/phase2/<set>/subsets.json                 order, prefixes, theorem names per size
  datasets/phase2/<set>/n<size>/<Module>.lean        generated (raw) sub-library
  results/phase2/<set>_n<size>/golf/<Module>.lean    golfed sub-library (+ meta.json)
  datasets/phase2/<set>/seq_o<k>.txt                 the first statements in presentation order k
"""
import json
import random
import sys
import tempfile
from pathlib import Path

import yaml

from proofcompress.library import analyze
from proofcompress.phase2 import closure, project

CFG = yaml.safe_load(open("configs/phase2.yaml"))


def tokens(lib, names):
    by_start = {d.start: d.name for d in lib.decls.values()}
    return sum(c["stats"]["tokens"] for c in lib.parse["commands"]
               if by_start.get(c["start"]) is None or by_start[c["start"]] in names)


def main(name):
    spec = CFG["libraries"][name]
    pc, module = spec.get("pool", CFG["pool"]), spec["module"]
    D, R = Path("datasets/phase2") / name, Path("results/phase2")
    log = json.loads((D / "pool" / "generation_log.json").read_text())
    valid = [r for r in log if r["status"] in ("accepted", "proof_failed")]
    order = [r["name"] for r in valid]
    random.Random(pc["order_seed"]).shuffle(order)
    proved = {r["name"] for r in valid if r["status"] == "accepted"}
    stmt = {r["name"]: r["statement"] for r in valid}
    golf_events = [json.loads(x) for x in
                   (R / f"{name}_pool" / "golf" / "events.jsonl").read_text().splitlines()]
    info = {"set": name, "module": module, "order_seed": pc["order_seed"], "n_valid": len(valid),
            "n_proved": len(proved), "order": order, "sizes": {}}
    with tempfile.TemporaryDirectory() as tmp:
        raw = analyze((D / "pool" / f"{module}.lean").read_text(), module, Path(tmp) / "raw", 2400)
        golfed = analyze((R / f"{name}_pool" / "golf" / f"{module}.lean").read_text(), module,
                         Path(tmp) / "golf", 2400)
    for n in pc["sizes"]:
        if n > len(order):
            continue
        names = {f"{module}.{x}" for x in order[:n] if x in proved}
        assert names == closure(raw, names)
        (D / f"n{n:03d}").mkdir(parents=True, exist_ok=True)
        (D / f"n{n:03d}" / f"{module}.lean").write_text(project(raw, names), encoding="utf-8")
        g = R / f"{name}_n{n:03d}" / "golf"
        g.mkdir(parents=True, exist_ok=True)
        (g / f"{module}.lean").write_text(project(golfed, names), encoding="utf-8")
        ev = [e for e in golf_events if e["targets"][0] in names]
        b, a = tokens(raw, names), tokens(golfed, names)
        meta = {"stage": "golf", "derived_from": f"{name}_pool/golf (projection)", "n_theorems": len(names),
                "before": {"tokens": b}, "after": {"tokens": a}, "net_tokens": b - a,
                "ratio_tokens": round((b - a) / b, 4), "tasks": len(ev),
                "tasks_accepted": sum(e["accepted"] for e in ev)}
        (g / "meta.json").write_text(json.dumps(meta, indent=1), encoding="utf-8")
        info["sizes"][n] = {"statements": n, "theorems": sorted(names), "n_theorems": len(names),
                            "tokens_raw": b, "tokens_golfed": a}
    first = order[:pc["sizes"][0]]
    for k in (1, 2, 3):
        o = list(first)
        if k > 1:
            random.Random(k - 1).shuffle(o)
        (D / f"seq_o{k}.txt").write_text(
            "\n".join(f"<theorem>\n{stmt[x]}\n</theorem>" for x in o) + "\n", encoding="utf-8")
    (D / "subsets.json").write_text(json.dumps(info, indent=1), encoding="utf-8")
    print(name, {n: v["n_theorems"] for n, v in info["sizes"].items()})


if __name__ == "__main__":
    main(sys.argv[1])
