"""For every new theorem of a verified generalization candidate, ask Lean's `exact?`
whether Mathlib already has a matching theorem (no API). Output: results/pilot/mathlib_check.csv

`found` means: `exact?` closed the statement with a single Mathlib term. `not_found` does not
show absence from Mathlib: `exact?` only finds statements matching up to instantiation.
"""
import os
import csv
import json
import re
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from proofcompress import lean
from proofcompress.library import CompileError, analyze

RES = Path("results") / os.environ.get("PILOT_TAG", "pilot")


def check(item):
    lib_id, run, task, attempt, module, after_source = item
    rows = []
    with tempfile.TemporaryDirectory() as tmp:
        try:
            lib = analyze(after_source, module, Path(tmp) / "a")
        except CompileError:
            return rows
        res = json.loads((RES / lib_id / run / task / "result.json").read_text())
        names = [d["name"] for d in res["attempts"][attempt - 1].get("new_decls") or []]
        for i, n in enumerate(names):
            d = lib.decls.get(n)
            if d is None or d.kind != "theorem":
                continue
            stmt = re.sub(r"^(?:/--.*?-/\s*)?(?:theorem|lemma)\s+\S+", "example", d.statement,
                          count=1, flags=re.S)
            src = f"import Mathlib\n\n{stmt} := by exact?\n"
            r = lean.compile_module(src, "Chk", Path(tmp) / f"c{i}", timeout=300)
            out = r.stdout + r.stderr
            m = re.search(r"Try this:\s*(?:\[apply\]\s*)?(exact[^\n]*)", out)
            status = "found" if r.ok and m else ("timeout" if r.timed_out else "not_found")
            rows.append({"library": lib_id, "run": run, "task": task, "attempt": attempt,
                         "new_decl": n, "type": d.type_pp, "mathlib": status,
                         "suggestion": m.group(1).strip() if m else ""})
    return rows


def main():
    items, seen = [], set()
    for tp in sorted(RES.glob("*/*/task*/result.json")):
        lib_id, run, task = tp.parts[-4], tp.parts[-3], tp.parts[-2]
        module = next(tp.parent.glob("*.before.lean")).name.split(".")[0]
        for a in json.loads(tp.read_text())["attempts"]:
            if a.get("report") and a["report"]["accepted"] and a["after_source"] not in seen:
                seen.add(a["after_source"])
                items.append((lib_id, run, task, a["index"], module, a["after_source"]))
    with ThreadPoolExecutor(int(sys.argv[1]) if len(sys.argv) > 1 else 4) as ex:
        rows = [r for rs in ex.map(check, items) for r in rs]
    with open(RES / "mathlib_check.csv", "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=["library", "run", "task", "attempt", "new_decl", "type",
                                          "mathlib", "suggestion"])
        w.writeheader()
        w.writerows(rows)
    print(f"{len(rows)} new theorems checked; found: {sum(r['mathlib'] == 'found' for r in rows)}")


if __name__ == "__main__":
    main()
