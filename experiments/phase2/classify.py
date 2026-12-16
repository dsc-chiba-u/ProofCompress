"""LLM labelling of verified generalization candidates by several models, independently
(docs/phase2_design.md §5). Labels are model judgments, not expert assessments.

  classify.py gold     label the 24 constructed items; results/phase2/gold_eval.csv
  classify.py run      label one candidate per task of every search run; results/phase2/labels.csv

A candidate is the best verified attempt of a task; the diff shown is the rewrite under
rule c (with extension) if it was verified, else the rewrite of the whole group.
"""
import csv
import difflib
import json
import os
import re
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import yaml

from proofcompress.llm import BudgetExceeded, LLMClient, LLMConfig

RES = Path("results/phase2")
CFG = yaml.safe_load(open("configs/phase2.yaml"))
FIELDS = ("primary", "secondary", "mathlib", "mathlib_name", "targets_are_instances", "interpretation")
SYSTEM = Path("prompts/classify_v2.md").read_text(encoding="utf-8")


def diff(before: str, after: str) -> str:
    return "\n".join(difflib.unified_diff(before.splitlines(), after.splitlines(),
                                          "before", "after", lineterm="", n=2))


def label(llm, targets, before, after) -> dict:
    user = f"Targets: {', '.join(targets)}\n\n```diff\n{diff(before, after)}\n```"
    try:
        r = llm.chat([{"role": "system", "content": SYSTEM}, {"role": "user", "content": user}])
    except BudgetExceeded:
        return {}
    except RuntimeError as e:          # e.g. a request rejected by one provider
        return {"primary": "", "interpretation": f"error: {e}"[:200]}
    out = {}
    for f in FIELDS:
        m = re.search(rf"<{f}>\s*(.*?)\s*</{f}>", r.text, re.S)
        out[f] = m.group(1).replace("\n", " ").strip() if m else ""
    out["primary"] = out["primary"][:1].upper()
    return out


def clients(sub: str, key: str = "classifiers") -> dict:
    out = {}
    only = os.environ.get("CLASSIFY_ONLY")          # warm the cache of one model in a separate process
    for name, c in CFG[key].items():
        if only and name != only:
            continue
        c = dict(c, cost_limit_usd=150.0, token_budget=10 ** 9)
        out[name] = LLMClient(LLMConfig.from_dict(c), RES / sub / "llm_cache" / name,
                              "replay" if "--replay" in sys.argv else "live")
    return out


def items_gold():
    for d in sorted(Path("datasets/phase2/gold/classification").glob("*/item.json")):
        it = json.loads(d.read_text())      # the label is never shown to the classifier
        yield ({"id": it["id"], "gold": it["label"]}, it["targets"],
               (d.parent / "before.lean").read_text(), (d.parent / "after.lean").read_text())


def items_run():
    for tp in sorted(RES.glob("*/*/task*/result.json")):
        t = json.loads(tp.read_text())
        if not t.get("best"):
            continue
        v = t["variants"].get("c", {})
        rule = "c"
        if not (v.get("verified") and v.get("after_source")):
            v, rule = t["variants"]["a"], "a"
        before = v.get("before_source") or t["before_source"]
        yield ({"library": tp.parts[-4], "run": tp.parts[-3], "task": tp.parts[-2], "rule": rule,
                "n_targets": len(v["targets"]), "net_tokens": v["net"]},
               v["targets"], before, v["after_source"])


def main():
    mode = sys.argv[1]
    cl = clients("labels_gold", "classifier_candidates") if mode == "gold" else clients("labels")
    items = list(items_gold() if mode == "gold" else items_run())
    rows = [dict(key) for key, *_ in items]
    for name, llm in cl.items():
        with ThreadPoolExecutor(16) as ex:
            res = list(ex.map(lambda it: label(llm, it[1], it[2], it[3]), items))
        for row, r in zip(rows, res):
            row[name] = r.get("primary", "")
            row[f"{name}_instances"] = r.get("targets_are_instances", "")
            row[f"{name}_mathlib"] = r.get("mathlib", "")
            row[f"{name}_mathlib_name"] = r.get("mathlib_name", "")
            row[f"{name}_interpretation"] = r.get("interpretation", "")
        print(f"{name}: {len(items)} items, ${llm.usage.cost_usd:.2f}")
    names = list(cl)
    for row in rows:
        c = Counter(row[n] for n in names if row[n]).most_common()
        row["majority"] = c[0][0] if c and (len(c) == 1 or c[0][1] > c[1][1]) else ""
        row["n_agree"] = c[0][1] if c else 0
    if os.environ.get("CLASSIFY_ONLY"):
        return
    out = RES / ("gold_eval.csv" if mode == "gold" else "labels.csv")
    keys = list(dict.fromkeys(k for r in rows for k in r))
    with open(out, "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=keys)
        w.writeheader()
        w.writerows(rows)
    if mode == "gold":
        for n in names + ["majority"]:
            print(n, "accuracy", sum(r[n] == r["gold"] for r in rows), "/", len(rows))


if __name__ == "__main__":
    main()
