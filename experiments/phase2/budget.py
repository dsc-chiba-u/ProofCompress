"""Estimated Phase 2 spend from the response caches, and the runaway guard of the workflow
(docs/phase2_design.md §7: no new run starts once the total reaches the guard).
  budget.py          print spend by stage directory
  budget.py guard    exit 1 if the guard is reached
"""
import json
import sys
from pathlib import Path

GUARD = 4000.0


def spend() -> dict:
    tot = {}
    for root in ("datasets/phase2", "results/phase2"):
        for f in Path(root).glob("**/llm_cache/**/*.json"):
            parts = f.relative_to(root).parts
            role = parts[parts.index("llm_cache") + 1] if len(parts) > parts.index("llm_cache") + 2 else "-"
            key = (root.split("/")[0], role)
            try:
                tot[key] = tot.get(key, 0.0) + json.loads(f.read_text())["response"]["cost_usd"]
            except (json.JSONDecodeError, KeyError):
                pass
    return tot


if __name__ == "__main__":
    s = spend()
    total = sum(s.values())
    if sys.argv[1:] == ["guard"]:
        if total >= GUARD:
            sys.exit(f"phase2: estimated spend ${total:.0f} has reached the guard ${GUARD:.0f}")
    else:
        for k, v in sorted(s.items()):
            print(f"{k[0]:9s} {k[1]:20s} ${v:9.2f}")
        print(f"total ${total:.2f} (guard ${GUARD:.0f})")
