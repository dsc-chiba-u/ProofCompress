"""Total API spend recorded in the response caches (each cached response was paid once)."""
import json
import os
import sys
from pathlib import Path

total, n = 0.0, 0
TAG = os.environ.get("PILOT_TAG", "pilot")
for root in sys.argv[1:] or [f"datasets/{TAG}", f"results/{TAG}"]:
    for f in Path(root).rglob("llm_cache/**/*.json"):
        total += json.loads(f.read_text())["response"]["cost_usd"]
        n += 1
print(f"{n} responses, ${total:.4f}")
