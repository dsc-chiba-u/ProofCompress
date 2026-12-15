"""Nested random sub-libraries of a library of independent theorems (E3b).
  subset.py RAW.lean GOLFED.lean OUT_DIR 30 60 [--seed 20261215]
Writes OUT_DIR/s<n>/{raw,golfed}/<Module>.lean and OUT_DIR/subsets.json. The theorems are
split on blank lines between top-level `theorem` commands; no Lean and no API are needed.
"""
import json
import random
import re
import sys
from pathlib import Path


def split(src):
    head, body = src.split("\n\n", 2)[0:2], src.split("\n\n", 2)[2]
    foot = body[body.rindex("\nend "):]
    body = body[:body.rindex("\nend ")]
    thms = [t.strip() for t in re.split(r"\n\n(?=theorem )", body.strip())]
    names = [re.match(r"theorem\s+(\S+)", t).group(1) for t in thms]
    return "\n\n".join(head) + "\n\n", dict(zip(names, thms)), names, foot


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    seed = int(sys.argv[sys.argv.index("--seed") + 1]) if "--seed" in sys.argv else 20261215
    raw, golfed, out, sizes = Path(args[0]), Path(args[1]), Path(args[2]), sorted(map(int, args[3:]))
    h, rt, names, foot = split(raw.read_text(encoding="utf-8"))
    _, gt, gnames, _ = split(golfed.read_text(encoding="utf-8"))
    assert names == gnames, "raw and golfed libraries list different theorems"
    order = names[:]
    random.Random(seed).shuffle(order)
    rec = {"seed": seed, "n_total": len(names), "subsets": {}}
    for n in sizes:
        keep = set(order[:n])                       # nested: smaller sets are prefixes
        sel = [x for x in names if x in keep]       # file order preserved
        rec["subsets"][str(n)] = sel
        for kind, table in (("raw", rt), ("golfed", gt)):
            d = out / f"s{n}" / kind
            d.mkdir(parents=True, exist_ok=True)
            (d / raw.name).write_text(h + "\n\n".join(table[x] for x in sel) + foot,
                                      encoding="utf-8")
    (out / "subsets.json").write_text(json.dumps(rec, indent=1), encoding="utf-8")


if __name__ == "__main__":
    main()
