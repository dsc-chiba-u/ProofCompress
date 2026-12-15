"""LLM labelling (A-H) of verified generalization candidates: per task, the accepted attempt,
or else the verified attempt with the largest net compression. Output: results/pilot/labels.csv
Usage: classify.py [--replay]
"""
import csv
import difflib
import json
import os
import re
import sys
from pathlib import Path

import yaml

from proofcompress.llm import BudgetExceeded, LLMClient, LLMConfig

RES = Path("results") / os.environ.get("PILOT_TAG", "pilot")
NAME = os.environ.get("LABELS_NAME", "labels")    # output table and cache name
FIELDS = ("primary", "secondary", "mathlib", "mathlib_name", "targets_are_instances",
          "interpretation")


def main():
    cfg = yaml.safe_load(open(os.environ.get("PILOT_CONFIG", "configs/pilot.yaml")))
    llm = LLMClient(LLMConfig.from_dict(cfg["classifier"]), RES / NAME / "llm_cache",
                    "replay" if "--replay" in sys.argv else "live")
    system = Path("prompts/classify.md").read_text(encoding="utf-8")
    rows = []
    for tp in sorted(RES.glob("*/*/task*/result.json")):
        lib, run, task = tp.parts[-4], tp.parts[-3], tp.parts[-2]
        res = json.loads(tp.read_text())
        ok = [a for a in res["attempts"] if a.get("report") and a["report"]["accepted"]]
        if not ok:
            continue
        a = max(ok, key=lambda a: (a["status"] == "accepted", a["compression"]["tokens"]["net"]))
        before = next(tp.parent.glob("*.before.lean")).read_text(encoding="utf-8")
        diff = "\n".join(difflib.unified_diff(before.splitlines(), a["after_source"].splitlines(),
                                              "before", "after", lineterm="", n=2))
        user = (f"Targets: {', '.join(res['targets'])}\n\n```diff\n{diff}\n```")
        try:
            r = llm.chat([{"role": "system", "content": system}, {"role": "user", "content": user}])
        except BudgetExceeded as e:
            print("stopped:", e)
            break
        row = {"library": lib, "run": run, "task": task, "attempt": a["index"],
               "status": a["status"], "net_tokens": a["compression"]["tokens"]["net"]}
        for f in FIELDS:
            m = re.search(rf"<{f}>\s*(.*?)\s*</{f}>", r.text, re.S)
            row[f] = m.group(1).replace("\n", " ") if m else ""
        rows.append(row)
    with open(RES / f"{NAME}.csv", "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)
    print(f"{len(rows)} candidates labelled; ${llm.usage.cost_usd:.4f}")


if __name__ == "__main__":
    main()
