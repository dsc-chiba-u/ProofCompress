"""Compression accounting.

net = size(before) - size(after), where size(after) covers the whole library:
new general theorems and helpers, the re-derivations, and everything untouched.
"""
from __future__ import annotations

from .library import METRICS, Library

PRIMARY_METRIC = "tokens"


def compression(before: dict[str, int], after: dict[str, int]) -> dict[str, dict]:
    out = {}
    for m in METRICS:
        net = before[m] - after[m]
        out[m] = {"before": before[m], "after": after[m], "net": net,
                  "ratio": net / before[m] if before[m] else 0.0}
    return out


def library_compression(before: Library, after: Library) -> dict[str, dict]:
    return compression(before.totals(), after.totals())


def format_table(comp: dict[str, dict]) -> str:
    rows = [f"{'metric':<10} {'before':>8} {'after':>8} {'net':>8} {'ratio':>8}"]
    for m, c in comp.items():
        rows.append(f"{m:<10} {c['before']:>8} {c['after']:>8} {c['net']:>8} {c['ratio']:>8.1%}")
    return "\n".join(rows)
