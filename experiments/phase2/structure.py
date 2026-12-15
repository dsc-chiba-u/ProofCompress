"""Per-declaration sizes and intra-library dependencies of the 32-statement libraries
(independent and sequential, generated and golfed). No API; Lean in the sandbox.

  structure.py [-j N]  ->  results/phase2/decls.csv, results/phase2/structure.csv
"""
import argparse
import csv
import json
import tempfile
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import yaml

from proofcompress.library import CompileError, analyze

CFG = yaml.safe_load(open("configs/phase2.yaml"))
D, R = Path("datasets/phase2"), Path("results/phase2")
N0 = f"n{CFG['pool']['sizes'][0]:03d}"


def job(args):
    lib, version, path, module, aux = args
    with tempfile.TemporaryDirectory() as tmp:
        try:
            L = analyze(Path(path).read_text(), module, Path(tmp), 1800)
        except CompileError as e:
            return [], {"library": lib, "version": version, "error": e.output[:200]}
    indeg = {n: 0 for n in L.decls}
    for d in L.decls.values():
        for x in d.deps_own:
            indeg[x] += 1
    rows = [{"library": lib, "version": version, "name": n.split(".", 1)[1], "is_aux": n in aux,
             "tokens": d.stats["tokens"], "proof_tokens": d.value_stats.get("tokens", 0),
             "deps_own": len(d.deps_own), "in_degree": indeg[n],
             "uses": " ".join(x.split(".", 1)[1] for x in d.deps_own)} for n, d in L.decls.items()]
    main = [r for r in rows if not r["is_aux"]]
    s = {"library": lib, "version": version, "n_decls": len(rows), "n_theorems": len(main),
         "n_aux": len(rows) - len(main), "tokens": L.totals()["tokens"],
         "edges": sum(r["deps_own"] for r in rows),
         "theorems_using_library": sum(r["deps_own"] > 0 for r in main),
         "theorems_using_earlier_theorem": sum(
             any(f"{module}.{u}" not in aux for u in r["uses"].split()) for r in main),
         "decls_reused": sum(v > 0 for v in indeg.values()), "max_in_degree": max(indeg.values(), default=0),
         "aux_used_more_than_once": sum(indeg[n] > 1 for n in aux if n in indeg), "error": ""}
    return rows, s


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("-j", type=int, default=12)
    a = ap.parse_args()
    jobs = []
    for sp in sorted(D.glob("*/subsets.json")):
        s = sp.parent.name
        if s == "dev":
            continue
        m = CFG["libraries"][s]["module"]
        jobs.append((f"{s}_{N0}", "raw", D / s / N0 / f"{m}.lean", m, set()))
        jobs.append((f"{s}_{N0}", "golfed", R / f"{s}_{N0}" / "golf" / f"{m}.lean", m, set()))
        for o in (1, 2, 3):
            g = D / f"{s}_seq{o}"
            if not (g / "meta.json").exists():
                continue
            log = json.loads((g / "generation_log.json").read_text())
            aux = {x for r in log for x in r.get("aux_names", [])}
            jobs.append((f"{s}_seq{o}", "raw", g / f"{m}.lean", m, aux))
            if (R / f"{s}_seq{o}" / "golf" / f"{m}.lean").exists():
                jobs.append((f"{s}_seq{o}", "golfed", R / f"{s}_seq{o}" / "golf" / f"{m}.lean", m, aux))
    with ProcessPoolExecutor(a.j) as ex:
        res = list(ex.map(job, jobs))
    for name, rows in (("decls.csv", [r for rs, _ in res for r in rs]), ("structure.csv", [s for _, s in res])):
        keys = list(dict.fromkeys(k for r in rows for k in r))
        with open(R / name, "w", newline="", encoding="utf-8") as f:
            w = csv.DictWriter(f, fieldnames=keys)
            w.writeheader()
            w.writerows(rows)
        print(f"{name}: {len(rows)} rows")


if __name__ == "__main__":
    main()
