"""Phase 2 measuring instrument (docs/phase2_design.md §3).

Differences from compress.py (pilot):
  * every task is verified on the *projection* of the library onto the targets and their
    dependencies; the run ends with one verification of the whole rewritten library
  * groups are evaluated independently (in parallel) against the base library and adopted
    in rank order
  * a verified general theorem G is applied only to the targets it shortens, and is offered
    to other theorems of the library (extension)

Three adoption rules are computed from the same evaluations:
  a  all targets of the group are rewritten (pilot rule)
  b  only the group targets with a positive saving are rewritten
  c  b plus the theorems found by the extension step
"""
from __future__ import annotations

import json
import os
import re
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from . import lean
from .candidates import eligible
from .generalize import (Declined, Proposal, ResponseFormatError, _strip_fence, assemble,
                         generalize, parse_response)
from .generate import parse_proof
from .library import CompileError, Library, analyze
from .llm import BudgetExceeded
from .verify import verify_compression

PROMPTS = Path(__file__).resolve().parents[2] / "prompts"
VARIANTS = ("a", "b", "c")

# at most PC_LEAN_JOBS Lean processes at a time in this process
_LEAN = threading.BoundedSemaphore(int(os.environ.get("PC_LEAN_JOBS", "6")))
_orig_sandbox_run = lean.sandbox_run


def _sandbox_run(*a, **kw):
    with _LEAN:
        return _orig_sandbox_run(*a, **kw)


lean.sandbox_run = _sandbox_run


# ---- projection ----------------------------------------------------------------------------
def closure(lib: Library, names) -> set[str]:
    out, todo = set(), list(names)
    while todo:
        n = todo.pop()
        if n in out:
            continue
        out.add(n)
        todo += lib.decls[n].deps_own
    return out


def project(lib: Library, names) -> str:
    """Source of the sub-library with the declarations `names` (which must be closed under
    dependencies); all other commands (namespace, end) are kept."""
    keep = set(names)
    by_start = {d.start: d.name for d in lib.decls.values()}
    src = lib.src_bytes
    parts = [src[:lib.parse["headerStop"]].decode().strip()]
    for c in lib.parse["commands"]:
        n = by_start.get(c["start"])
        if n is None or n in keep:
            parts.append(src[c["start"]:c["stop"]].decode().strip())
    return "\n\n".join(parts) + "\n"


def splice(lib: Library, edits: list[tuple[int, int, str]]) -> str:
    """Apply (start, stop, replacement) byte edits; equal positions keep their order."""
    src, out, pos = lib.src_bytes, [], 0
    for start, stop, text in sorted(edits, key=lambda e: (e[0], e[1])):
        out.append(src[pos:start])
        out.append(text.encode())
        pos = max(pos, stop)
    out.append(src[pos:])
    return b"".join(out).decode()


class TaskLLM:
    """Per-task view of a shared client: same budget and cache, own usage counters."""

    def __init__(self, llm):
        self.llm, self.config = llm, llm.config
        self.calls = self.prompt_tokens = self.completion_tokens = 0
        self.cost_usd = self.seconds = 0.0

    def chat(self, messages):
        r = self.llm.chat(messages)
        self.calls += 1
        self.prompt_tokens += r.prompt_tokens
        self.completion_tokens += r.completion_tokens
        self.cost_usd += r.cost_usd
        self.seconds += r.seconds
        return r

    def usage(self) -> dict:
        return {"calls": self.calls, "prompt_tokens": self.prompt_tokens,
                "completion_tokens": self.completion_tokens, "cost_usd": round(self.cost_usd, 6),
                "llm_seconds": round(self.seconds, 1)}


def _add(a: dict, b: dict) -> dict:
    return {k: round(a.get(k, 0) + b.get(k, 0), 6) for k in set(a) | set(b)}


# ---- golf ----------------------------------------------------------------------------------
def _golf_one(lib: Library, name: str, llm, workdir: Path, max_attempts: int, timeout: float) -> dict:
    t0, tl = time.time(), TaskLLM(llm)
    rec = {"target": name, "accepted": False, "attempts": [], "net": 0, "body": None}
    try:
        sub = analyze(project(lib, closure(lib, [name])), lib.module, workdir / "base", timeout)
    except CompileError as e:
        rec["attempts"].append({"status": "projection_error", "detail": e.output[:500]})
        return rec
    d = sub.decls[name]
    system = (PROMPTS / "golf.md").read_text(encoding="utf-8")
    messages = [{"role": "system", "content": system},
                {"role": "user", "content": f"```lean\n{d.statement} {d.proof}\n```"}]
    for i in range(1, max_attempts + 1):
        try:
            r = tl.chat(messages)
        except BudgetExceeded as e:
            rec["attempts"].append({"status": f"budget: {e}"})
            break
        att = {"index": i, "response": r.text}
        rec["attempts"].append(att)
        messages = messages + [{"role": "assistant", "content": r.text}]
        if re.search(r"<decline>", r.text) and "<proof>" not in r.text:
            att["status"] = "declined"
            break
        body = parse_proof(r.text)
        if body is None:
            att["status"], fb = "format_error", "No <proof> block starting with `:=` found."
        else:
            new = splice(sub, [(d.value_start, d.value_stop, body)])
            rep = verify_compression(sub, new, workdir / f"a{i}", timeout=timeout)
            if rep.after is None:
                att["status"] = "compile_error"
                fb = "Lean failed to compile:\n\n" + rep.compile_output[:6000]
            elif not rep.accepted or rep.new_decls:
                att["status"] = "check_failed"
                fb = "Rejected:\n" + "\n".join(f"- {c.name}: {c.detail}" for c in rep.failed) \
                     + (f"\n- new declarations are not allowed: {rep.new_decls}" if rep.new_decls else "")
            else:
                att["net"] = sub.totals()["tokens"] - rep.after.totals()["tokens"]
                if att["net"] > 0:
                    att["status"] = "accepted"
                    rec.update(accepted=True, net=att["net"], body=body)
                    break
                att["status"] = "no_gain"
                fb = "The new proof is verified but not shorter than the current one."
        messages.append({"role": "user", "content": fb + "\n\nAnswer again in the required format."})
    rec["usage"] = dict(tl.usage(), seconds=round(time.time() - t0, 1))
    return rec


def golf_parallel(lib: Library, llm, workdir: Path, out_dir: Path, max_attempts: int = 2,
                  workers: int = 8, timeout: float = 600) -> tuple[Library, dict]:
    out_dir, workdir = Path(out_dir), Path(workdir)
    out_dir.mkdir(parents=True, exist_ok=True)
    names = eligible(lib)
    with ThreadPoolExecutor(workers) as ex:
        recs = list(ex.map(lambda n: _golf_one(lib, n, llm, workdir / n.replace(".", "_"),
                                               max_attempts, timeout), names))
    ok = [r for r in recs if r["accepted"]]
    make = lambda rs: splice(lib, [(lib.decls[r["target"]].value_start,  # noqa: E731
                                    lib.decls[r["target"]].value_stop, r["body"]) for r in rs])
    rep = verify_compression(lib, make(ok), workdir / "final", timeout=4 * timeout)
    dropped = []
    if not (rep.accepted and not rep.new_decls):      # slow path: add rewrites one at a time
        kept = []
        for r in ok:
            rp = verify_compression(lib, make(kept + [r]), workdir / "final_step", timeout=4 * timeout)
            if rp.accepted and not rp.new_decls:
                kept.append(r)
            else:
                dropped.append(r["target"])
                r.update(accepted=False, net=0, dropped="failed on the whole library")
        ok = kept
        rep = verify_compression(lib, make(ok), workdir / "final", timeout=4 * timeout)
        assert rep.accepted and not rep.new_decls
    start, cum, usage = lib.totals()["tokens"], 0, {}
    with open(out_dir / "events.jsonl", "w", encoding="utf-8") as f:
        for i, r in enumerate(recs, 1):
            cum += r["net"]
            usage = _add(usage, r.get("usage", {}))
            f.write(json.dumps(dict(
                stage="golf", order=i, targets=[r["target"]], accepted=r["accepted"],
                attempts=[{k: v for k, v in a.items()} for a in r["attempts"]],
                lib_tokens=start - cum, cum_net_tokens=cum,
                cum_llm_calls=usage.get("calls", 0), cum_prompt_tokens=usage.get("prompt_tokens", 0),
                cum_completion_tokens=usage.get("completion_tokens", 0),
                cum_cost_usd=usage.get("cost_usd", 0), cum_task_seconds=usage.get("seconds", 0)),
                ensure_ascii=False) + "\n")
    (out_dir / f"{lib.module}.lean").write_text(rep.after.source, encoding="utf-8")
    return rep.after, {"usage": usage, "dropped": dropped, "final_check": rep.to_json()["accepted"]}


# ---- generalization of one group, with extension ---------------------------------------------
def _proofs(text: str, names: list[str]) -> dict[str, str]:
    out = {}
    for m in re.finditer(r'<proof\s+name="([^"]+)"\s*>\s*\n?(.*?)\s*</proof>', text, re.S):
        raw = m.group(1).strip()
        hits = [t for t in names if t == raw or t.endswith("." + raw)]
        body = _strip_fence(m.group(2)).strip()
        if len(hits) == 1 and body.startswith(":="):
            out[hits[0]] = body
    return out


def _extend(lib: Library, group: list[str], new_decls: str, new_names: list[str], tl: TaskLLM,
            workdir: Path, m_ext: int, timeout: float) -> dict:
    """Offer G to the other theorems of the library. Returns the retrieved names and, per
    theorem, the verified saving of its derivation from G."""
    ext = {"retrieved": [], "results": {}}
    dependents = {n for n in lib.decls if set(group) & closure(lib, [n])} | set(group)
    others = [n for n in eligible(lib) if n not in dependents]
    if not others:
        return ext
    listing = "\n".join(f"- `{n}` : {lib.decls[n].type_pp}" for n in others)
    system = (PROMPTS / "extend_retrieve.md").read_text(encoding="utf-8").format(m=m_ext)
    r = tl.chat([{"role": "system", "content": system},
                 {"role": "user", "content": f"New declarations:\n```lean\n{new_decls}\n```\n\n"
                                             f"Theorems of the library:\n{listing}"}])
    m = re.search(r"<theorems>\s*(.*?)\s*</theorems>", r.text, re.S)
    got = []
    for raw in re.split(r"[,\s]+", m.group(1)) if m else []:
        raw = raw.strip("`")
        hits = [n for n in others if n == raw or n.endswith("." + raw)]
        if raw and len(hits) == 1 and hits[0] not in got:
            got.append(hits[0])
    got = ext["retrieved"] = got[:m_ext]
    if not got:
        return ext
    system = (PROMPTS / "extend_derive.md").read_text(encoding="utf-8")
    parts = [f"New declarations (verified):\n```lean\n{new_decls}\n```", "", "Theorems:"]
    for n in got:
        d = lib.decls[n]
        parts += [f"\nFull name: `{n}`", f"```lean\n{d.statement} {d.proof}\n```"]
    messages = [{"role": "system", "content": system}, {"role": "user", "content": "\n".join(parts)}]
    base_deps = closure(lib, group) - set(group)

    def check(item):
        n, body, rnd = item
        try:
            sub = analyze(project(lib, closure(lib, [n]) | base_deps), lib.module,
                          workdir / f"x{rnd}_{n.replace('.', '_')}" / "base", timeout)
            src = assemble(sub, Proposal("", new_decls, {n: body}))
            rep = verify_compression(sub, src, workdir / f"x{rnd}_{n.replace('.', '_')}" / "after",
                                     targets=[n], timeout=timeout)
        except (CompileError, ValueError) as e:
            return n, {"status": "error", "detail": str(e)[:300], "body": body}
        if rep.after is None:
            return n, {"status": "compile_error", "detail": rep.compile_output[:1500], "body": body}
        if not rep.accepted:
            return n, {"status": "check_failed", "body": body,
                       "detail": "; ".join(f"{c.name}: {c.detail}" for c in rep.failed)[:1500]}
        s = sub.decls[n].stats["tokens"] - rep.after.decls[n].stats["tokens"]
        return n, {"status": "verified", "saving": s, "body": body, "round": rnd}

    for rnd in (1, 2):
        try:
            r = tl.chat(messages)
        except BudgetExceeded:
            break
        proofs = _proofs(r.text, got)
        with ThreadPoolExecutor(4) as ex:
            res = dict(ex.map(check, [(n, b, rnd) for n, b in proofs.items()]))
        ext["results"].update(res)
        bad = {n: v for n, v in res.items() if v["status"] in ("compile_error", "check_failed")}
        if rnd == 2 or not bad:
            break
        fb = "These proofs were rejected:\n" + "\n".join(
            f"\n`{n}`: {v['status']}\n{v['detail']}" for n, v in bad.items())
        messages = messages + [{"role": "assistant", "content": r.text},
                               {"role": "user", "content": fb[:8000] + "\n\nGive corrected <proof> blocks "
                                "for these theorems only (omit those that cannot be shortened)."}]
    return ext


def eval_group(lib: Library, group: list[str], llm, workdir: Path, max_attempts: int = 3,
               extend: bool = True, m_ext: int = 12, timeout: float = 600) -> dict:
    t0, tl = time.time(), TaskLLM(llm)
    workdir = Path(workdir)
    out = {"targets": group, "stop_reason": "", "attempts": [], "best": None, "variants": {}}
    try:
        sub = analyze(project(lib, closure(lib, group)), lib.module, workdir / "base", timeout)
    except CompileError as e:
        out["stop_reason"] = "projection_error: " + e.output[:300]
        return out
    out["before_source"] = sub.source
    res = generalize(sub, group, tl, workdir / "gen", max_attempts=max_attempts,
                     lean_timeout=timeout, prompt_path=PROMPTS / "generalize_v2.md")
    out["stop_reason"] = res.stop_reason
    out["attempts"] = [a.__dict__ for a in res.attempts]
    out["usage_group"] = tl.usage()
    ver = [a for a in res.attempts if a.report and a.report["accepted"]]
    if not ver:
        out["usage"] = dict(tl.usage(), seconds=round(time.time() - t0, 1))
        return out
    best = max(ver, key=lambda a: (a.status == "accepted", a.compression["tokens"]["net"]))
    prop = parse_response(best.response, group)
    c = sum(d["tokens"] for d in best.new_decls)
    sav = {t: sub.decls[t].stats["tokens"] - best.target_tokens[t] for t in group}
    out["best"] = {"index": best.index, "new_decls": best.new_decls, "new_declarations": prop.new_declarations,
                   "analysis": prop.analysis, "intro_cost": c, "savings": sav,
                   "packaging": not all(ch["passed"] for ch in best.report["checks"]
                                        if ch["name"] == "not_packaging")}
    out["variants"]["a"] = {"targets": group, "net": sum(sav.values()) - c, "verified": True,
                            "after_source": best.after_source, "proofs": prop.proofs}
    ext = {"retrieved": [], "results": {}}
    if extend:
        try:
            ext = _extend(lib, group, prop.new_declarations, [d["name"] for d in best.new_decls],
                          tl, workdir / "ext", m_ext, timeout)
        except BudgetExceeded:
            out["stop_reason"] += " (extension stopped: budget)"
    out["extension"] = ext
    keep = [t for t in group if sav[t] > 0]
    more = {n: v for n, v in ext["results"].items() if v["status"] == "verified" and v["saving"] > 0}
    base_deps = closure(lib, group) - set(group)

    def variant(targets: list[str], proofs: dict, savings: dict) -> dict:
        v = {"targets": targets, "net": sum(savings[t] for t in targets) - c, "verified": False,
             "savings": {t: savings[t] for t in targets}}
        if len(targets) < 2:
            return v
        if set(targets) == set(group):
            return dict(v, verified=True, after_source=best.after_source, proofs=prop.proofs)
        try:
            names = set().union(*(closure(lib, [t]) for t in targets)) | base_deps
            s2 = analyze(project(lib, names), lib.module, workdir / f"v{len(targets)}" / "base", timeout)
            src = assemble(s2, Proposal("", prop.new_declarations, {t: proofs[t] for t in targets}))
            rep = verify_compression(s2, src, workdir / f"v{len(targets)}" / "after",
                                     targets=targets, timeout=timeout)
        except (CompileError, ValueError) as e:
            return dict(v, detail=str(e)[:300])
        if rep.after is not None:
            v["net"] = s2.totals()["tokens"] - rep.after.totals()["tokens"]
        return dict(v, verified=rep.accepted, before_source=s2.source, after_source=src,
                    proofs={t: proofs[t] for t in targets},
                    detail="; ".join(ch.name for ch in rep.failed))

    out["variants"]["b"] = variant(keep, prop.proofs, sav)
    allp = dict(prop.proofs, **{n: v["body"] for n, v in more.items()})
    alls = dict(sav, **{n: v["saving"] for n, v in more.items()})
    out["variants"]["c"] = variant(keep + sorted(more, key=lambda n: lib.decls[n].start), allp, alls) \
        if more else out["variants"]["b"]
    out["usage"] = dict(tl.usage(), seconds=round(time.time() - t0, 1))
    return out


# ---- a whole search run ----------------------------------------------------------------------
def adopt(lib: Library, tasks: list[dict], variant: str) -> list[dict]:
    """Rank-order adoption. Targets used by an earlier adopted candidate are removed."""
    used, adopted = set(), []
    for i, t in enumerate(tasks):
        v = t["variants"].get(variant)
        if not v or not v.get("verified"):
            continue
        targets = [x for x in v["targets"] if x not in used]
        c = t["best"]["intro_cost"]
        if len(targets) == len(v["targets"]):
            net = v["net"]
        else:
            net = sum(v["savings"][x] for x in targets) - c if "savings" in v else -1
        if len(targets) >= 2 and net > 0:
            adopted.append({"task": i, "targets": targets, "net": net,
                            "new_declarations": t["best"]["new_declarations"],
                            "proofs": {x: v["proofs"][x] for x in targets}})
            used |= set(targets)
    return adopted


def build(lib: Library, adopted: list[dict]) -> str:
    edits = []
    for a in adopted:
        first = min(lib.decls[t].start for t in a["targets"])
        edits.append((first, first, a["new_declarations"].strip("\n") + "\n\n"))
        edits += [(lib.decls[t].value_start, lib.decls[t].value_stop, a["proofs"][t]) for t in a["targets"]]
    return splice(lib, edits)


def search_parallel(lib: Library, groups: list[list[str]], llm, workdir: Path, out_dir: Path,
                    method: str, max_attempts: int = 3, extend: bool = True, m_ext: int = 12,
                    workers: int = 8, timeout: float = 600, grouping_usage: dict | None = None) -> dict:
    out_dir, workdir = Path(out_dir), Path(workdir)
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "groups.json").write_text(json.dumps(groups, indent=1), encoding="utf-8")

    def one(ig):
        i, g = ig
        try:
            return eval_group(lib, g, llm, workdir / f"task{i:03d}", max_attempts, extend, m_ext, timeout)
        except BudgetExceeded as e:
            return {"targets": g, "stop_reason": f"budget: {e}", "attempts": [], "best": None, "variants": {}}

    with ThreadPoolExecutor(workers) as ex:
        tasks = list(ex.map(one, enumerate(groups, 1)))
    for i, t in enumerate(tasks, 1):
        d = out_dir / f"task{i:03d}"
        d.mkdir(exist_ok=True)
        (d / "result.json").write_text(json.dumps(t, ensure_ascii=False, indent=1), encoding="utf-8")

    start = lib.totals()["tokens"]
    summary = {"variants": {}}
    for v in VARIANTS:
        ad = adopt(lib, tasks, v)
        src = build(lib, ad)
        targets = [x for a in ad for x in a["targets"]]
        dropped = []
        if not ad:                      # nothing to apply: the library is unchanged
            summary["variants"][v] = {"adopted": [], "dropped_on_whole_library": [], "final_check": True,
                                      "after": lib.totals(), "net_tokens": 0, "sum_candidate_net": 0}
            (out_dir / f"{lib.module}.{v}.lean").write_text(lib.source, encoding="utf-8")
            continue
        rep = verify_compression(lib, src, workdir / f"final_{v}", targets=targets or None,
                                 timeout=4 * timeout)
        if not rep.accepted:            # slow path: add candidates one at a time
            kept = []
            for a in ad:
                rp = verify_compression(lib, build(lib, kept + [a]), workdir / f"final_{v}_step",
                                        targets=[x for k in kept + [a] for x in k["targets"]],
                                        timeout=4 * timeout)
                (kept.append(a) if rp.accepted else dropped.append(a["task"]))
            ad, src = kept, build(lib, kept)
            rep = verify_compression(lib, src, workdir / f"final_{v}", timeout=4 * timeout,
                                     targets=[x for a in ad for x in a["targets"]] or None)
        after = rep.after.totals() if rep.after is not None else lib.totals()
        summary["variants"][v] = {
            "adopted": [{k: a[k] for k in ("task", "targets", "net")} for a in ad],
            "dropped_on_whole_library": dropped, "final_check": rep.accepted,
            "after": after, "net_tokens": start - after["tokens"],
            "sum_candidate_net": sum(a["net"] for a in ad)}
        (out_dir / f"{lib.module}.{v}.lean").write_text(src if rep.accepted else lib.source, encoding="utf-8")
    (out_dir / f"{lib.module}.lean").write_text((out_dir / f"{lib.module}.c.lean").read_text(encoding="utf-8"),
                                                encoding="utf-8")
    # one event per group in rank order: cumulative budget and cumulative net of each rule
    usage = dict(grouping_usage or {})
    cum = {v: 0 for v in VARIANTS}
    took = {v: {a["task"]: a["net"] for a in summary["variants"][v]["adopted"]} for v in VARIANTS}
    with open(out_dir / "events.jsonl", "w", encoding="utf-8") as f:
        for i, t in enumerate(tasks):
            usage = _add(usage, t.get("usage", t.get("usage_group", {})))
            for v in VARIANTS:
                cum[v] += took[v].get(i, 0)
            f.write(json.dumps(dict(
                stage=f"search:{method}", order=i + 1, method=method, targets=t["targets"],
                stop_reason=t["stop_reason"], verified=t["best"] is not None,
                accepted=i in took["c"], accepted_a=i in took["a"], accepted_b=i in took["b"],
                n_targets_c=len(t["variants"].get("c", {}).get("targets", [])),
                cum_net_tokens=cum["c"], cum_net_a=cum["a"], cum_net_b=cum["b"],
                lib_tokens=start - cum["c"],
                cum_llm_calls=usage.get("calls", 0), cum_prompt_tokens=usage.get("prompt_tokens", 0),
                cum_completion_tokens=usage.get("completion_tokens", 0),
                cum_cost_usd=usage.get("cost_usd", 0), cum_task_seconds=usage.get("seconds", 0)),
                ensure_ascii=False) + "\n")
    summary["usage"] = usage
    return summary
