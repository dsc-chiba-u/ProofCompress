"""Total API spend recorded in the response caches (each cached response was paid once)."""
import json
import sys
from pathlib import Path

total, n = 0.0, 0
for root in sys.argv[1:] or ["datasets/pilot", "results/pilot"]:
    for f in Path(root).rglob("llm_cache/**/*.json"):
        total += json.loads(f.read_text())["response"]["cost_usd"]
        n += 1
print(f"{n} responses, ${total:.4f}")
