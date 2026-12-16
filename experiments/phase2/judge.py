"""Deterministic judgments on verified candidates with Lean (docs/phase2_design.md §5).
No API. Generated code is compiled in the sandbox as usual.

  judge.py gold [-j N]      the 24 constructed items  -> results/phase2/gold_judge.csv
  judge.py run  [-j N]      one candidate per task    -> results/phase2/judge.csv
  judge.py names [-j N]     Mathlib names suggested by the classifiers (needs labels.csv)
                            -> results/phase2/judge_names.csv

Instance test, per target T and new theorem G (the target's own statement is re-proved):
  unify    `exact G ..`, or `apply G` with side goals closed by standard automation
  convert  `convert G .. using 3` with the differences closed by standard automation
A target that passes is a special case of G up to that automation; one that fails uses G
as a lemma inside a longer argument (or the test is too weak: it is a lower bound).

Mathlib test, per new theorem G:
  exact_q     `exact?` closes the statement placed right before G (a single lemma of Mathlib,
              or an earlier declaration of the library, applies)
  automation  `simp` / `aesop` / `omega` / `norm_num` / `positivity` closes it
"""
import argparse
import csv
import json
import re
import sys
import tempfile
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from proofcompress.library import CompileError, analyze
from proofcompress.phase2 import splice

RES = Path("results/phase2")
SIDE = "first | assumption | rfl | omega | positivity | (norm_num; done) | (simp_all; done)"
AUTO = {"simp": "simp", "aesop": "aesop", "omega": "omega", "norm_num": "norm_num", "positivity": "positivity"}


def rename(statement: str, short: str, new: str) -> str:
    """`theorem short ...` -> `theorem new ...` (first occurrence of the name after the keyword)."""
    return re.sub(rf"^((?:private\s+|protected\s+)?(?:theorem|lemma)\s+){re.escape(short)}(?![\w'.])",
                  rf"\g<1>{new}", statement.strip(), count=1, flags=re.S)


def judge(job) -> dict:
    key, module, after_source, targets, names = job
    out = {**key, "error": ""}
    with tempfile.TemporaryDirectory() as tmp:
        try:
            lib = analyze(after_source, module, Path(tmp) / "a", 900)
        except CompileError as e:
            return dict(out, error="after: " + e.output[:200])
        new = [n for n in lib.decls if n not in targets and lib.decls[n].kind == "theorem"
               and any(n in lib.decls[t].deps_own for t in targets)]
        tests, plan = [], []
        for ti, t in enumerate(targets):
            d = lib.decls[t]
            short = t.split(".")[-1]
            for gi, g in enumerate(new):
                gs = g.split(".")[-1]
                for kind, tac in (("unify", f"first | exact {gs} .. | (apply {gs} <;> {SIDE})"),
                                  ("convert", f"convert {gs} .. using 3 <;> {SIDE}")):
                    nm = f"pc_test_{kind}_{ti}_{gi}"
                    tests.append(f"{rename(d.statement, short, nm)} := by\n  first | (({tac}); done) | sorry")
                    plan.append((nm, "inst", kind, t, g))
        early = []          # Mathlib tests go right before G, where G itself is not yet known
        for gi, g in enumerate(new):
            d = lib.decls[g]
            gs = g.split(".")[-1]
            for kind, tac in [("exact_q", "exact?")] + list(AUTO.items()):
                nm = f"pc_test_m_{kind}_{gi}"
                early.append((d.start, d.start, f"{rename(d.statement, gs, nm)} := by\n  first | (({tac}); done) | sorry\n\n"))
                plan.append((nm, "mathlib", kind, g, g))
        for gi, (g, cands) in enumerate((names or {}).items()):
            if g not in lib.decls:
                continue
            d, gs = lib.decls[g], g.split(".")[-1]
            for ci, c in enumerate(cands):
                nm = f"pc_test_n_{gi}_{ci}"
                tac = (f"first | exact {c} | exact {c} .. | simpa using {c} | simpa using {c} .. "
                       f"| (apply {c} <;> {SIDE})")
                tests.append(f"{rename(d.statement, gs, nm)} := by\n  first | (({tac}); done) | sorry")
                plan.append((nm, "name", c, g, g))
        after_source = splice(lib, early)
        end = after_source.rstrip().rsplit("\nend ", 1)
        src = end[0] + "\n\n" + "\n\n".join(tests) + "\n\nend " + end[1] + "\n"
        try:
            lib2 = analyze(src, module, Path(tmp) / "b", 1500)
        except CompileError as e:
            return dict(out, error="tests: " + e.output[:300], new=" ".join(new))
        ok = {n.split(".")[-1]: "sorryAx" not in d.axioms for n, d in lib2.decls.items()}
    res = {}
    for nm, group, kind, a, b in plan:
        res.setdefault((group, kind), {}).setdefault(a, False)
        res[(group, kind)][a] |= ok.get(nm, False)
    uni, conv = res.get(("inst", "unify"), {}), res.get(("inst", "convert"), {})
    inst = {t: uni.get(t, False) or conv.get(t, False) for t in targets}
    out.update(new=" ".join(new), n_targets=len(targets),
               inst_unify=sum(uni.values()), inst_any=sum(inst.values()),
               inst_fraction=round(sum(inst.values()) / len(targets), 3) if targets else "",
               mathlib_exact=any(res.get(("mathlib", "exact_q"), {}).values()),
               mathlib_auto=" ".join(k for k in AUTO if any(res.get(("mathlib", k), {}).values())),
               name_ok=" ".join(sorted({k for (g, k), v in res.items() if g == "name" and any(v.values())})))
    return out


def jobs_gold():
    for d in sorted(Path("datasets/phase2/gold/classification").glob("*/item.json")):
        it = json.loads(d.read_text())
        after = (d.parent / "after.lean").read_text()
        yield ({"id": it["id"], "gold": it["label"]}, re.search(r"^namespace (\S+)", after, re.M).group(1),
               after, it["targets"], None)


def jobs_run(names=None):
    for tp in sorted(RES.glob("*/*/task*/result.json")):
        if tp.parts[-4].startswith("dev"):
            continue
        t = json.loads(tp.read_text())
        if not t.get("best"):
            continue
        v = t["variants"].get("c", {})
        if not (v.get("verified") and v.get("after_source")):
            v = t["variants"]["a"]
        key = {"library": tp.parts[-4], "run": tp.parts[-3], "task": tp.parts[-2]}
        nm = None
        if names is not None:
            nm = names.get((key["library"], key["run"], key["task"]))
            if not nm:
                continue
            nm = {d["name"]: nm for d in t["best"]["new_decls"] if d["kind"] == "theorem"}
        yield (key, re.search(r"^namespace (\S+)", v["after_source"], re.M).group(1),
               v["after_source"], v["targets"], nm)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["gold", "run", "names"])
    ap.add_argument("-j", type=int, default=12)
    a = ap.parse_args()
    if a.mode == "gold":
        jobs, out = list(jobs_gold()), "gold_judge.csv"
    elif a.mode == "run":
        jobs, out = list(jobs_run()), "judge.csv"

        def prio(j):        # primary conditions first, so that an interrupted run covers them
            lib, run = j[0]["library"], j[0]["run"]
            if lib.startswith("ctrl"):
                return 4
            if run in ("golfed_llm", "golfed_dependency"):
                return 0 if "_seq" not in lib else 1
            return 1 if run == "raw_llm" else (2 if lib.endswith("n032") else 3)
        jobs.sort(key=prio)
    else:
        names = {}
        for r in csv.DictReader(open(RES / "labels.csv")):
            c = sorted({r[k].strip("` ") for k in r if k.endswith("_mathlib_name")} - {"", "empty", "none"})
            c = [x for x in c if re.fullmatch(r"[A-Za-z_][\w.']*", x)]
            if c:
                names[(r["library"], r["run"], r["task"])] = c
        jobs, out = list(jobs_run(names)), "judge_names.csv"
    done = {}
    path = RES / out
    part = path.with_suffix(".partial.jsonl")      # one line per finished job: an interrupted run resumes
    if part.exists() and a.mode != "gold":
        for line in part.read_text(encoding="utf-8").splitlines():
            r = json.loads(line)
            if not r.get("error"):
                done[(r["library"], r["run"], r["task"])] = r
        jobs = [j for j in jobs if (j[0]["library"], j[0]["run"], j[0]["task"]) not in done]
    rows = list(done.values())
    with ProcessPoolExecutor(a.j) as ex, open(part, "a", encoding="utf-8") as f:
        for r in ex.map(judge, jobs, chunksize=1):
            rows.append(r)
            if a.mode != "gold":
                f.write(json.dumps(r, ensure_ascii=False) + "\n")
                f.flush()
    keys = list(dict.fromkeys(k for r in rows for k in r))
    with open(path, "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=keys)
        w.writeheader()
        w.writerows(rows)
    print(f"{out}: {len(rows)} rows ({len(jobs)} new); errors {sum(bool(r.get('error')) for r in rows)}")


if __name__ == "__main__":
    sys.exit(main())
