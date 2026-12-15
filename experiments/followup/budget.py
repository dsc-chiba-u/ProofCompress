"""Per-experiment spend from the response caches, and a guard for the workflow.
  budget.py            print spend per experiment
  budget.py E2         exit 1 if the experiment has reached its cap (docs/followup_design.md §6)
"""
import json
import sys
from pathlib import Path

CAPS = {"E1": 10.0, "E3a": 12.0, "E3b": 30.0, "E2": 65.0, "labels": 3.0}


def experiment(name: str) -> str:
    if name.startswith("e1_"):
        return "E1"
    if name.startswith("ctrl"):
        return "E3a"
    if name.startswith("nt120"):
        return "E3b"
    return "labels" if name == "labels" else "E2"


def spend() -> dict:
    tot = {k: 0.0 for k in CAPS}
    for root in ("datasets/followup", "results/followup"):
        for f in Path(root).glob("*/**/llm_cache/**/*.json"):
            lib = f.relative_to(root).parts[0]
            tot[experiment(lib)] += json.loads(f.read_text())["response"]["cost_usd"]
    return tot


if __name__ == "__main__":
    s = spend()
    if len(sys.argv) > 1:
        e = sys.argv[1]
        if s[e] >= CAPS[e]:
            sys.exit(f"{e}: spend ${s[e]:.2f} has reached the cap ${CAPS[e]:.2f}; not starting")
    else:
        for e, v in s.items():
            print(f"{e:7s} ${v:7.2f} / cap ${CAPS[e]:.0f}")
        print(f"total   ${sum(s.values()):7.2f}")
