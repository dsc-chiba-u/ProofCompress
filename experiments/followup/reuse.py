"""Intra-library reuse in the E2 libraries: how many theorems use another theorem of the
same library, in the generated library and after golf. Lean only, no API.
Output: results/followup/reuse.csv"""
import csv
import sys
import tempfile
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from proofcompress.library import analyze

D, R = Path("datasets/followup"), Path("results/followup")


def job(a):
    lib, stage, path = a
    with tempfile.TemporaryDirectory() as tmp:
        L = analyze(Path(path).read_text(encoding="utf-8"), Path(path).stem, Path(tmp))
    users = [d for d in L.decls.values() if d.deps_own]
    return {"library": lib, "stage": stage, "theorems": len(L.decls),
            "theorems_using_library": len(users),
            "dependency_edges": sum(len(d.deps_own) for d in L.decls.values()),
            "tokens": L.totals()["tokens"]}


def main():
    jobs = []
    for d in sorted(D.glob("*_*/meta.json")):
        lib = d.parent.name
        src = next(d.parent.glob("*.lean"))
        jobs.append((lib, "generated", str(src)))
        g = R / lib / "golf" / src.name
        if g.exists():
            jobs.append((lib, "golfed", str(g)))
    with ProcessPoolExecutor(12) as ex:
        rows = list(ex.map(job, jobs))
    with open(R / "reuse.csv", "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)
    for r in rows:
        print(r)


if __name__ == "__main__":
    sys.exit(main())
