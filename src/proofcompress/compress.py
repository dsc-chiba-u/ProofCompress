"""Library-level compression runs used as the measuring instrument:

  golf    per-theorem proof shortening without new declarations (categories A/B)
  search  generalization of candidate groups, applied one after another

Every task appends one line to events.jsonl with the cumulative search budget, so that
compression curves can be drawn, including the budget spent on failures.
"""
from __future__ import annotations

import json
import re
import time
from pathlib import Path

from .candidates import eligible
from .generalize import generalize, save_result
from .generate import parse_proof
from .library import Library
from .llm import BudgetExceeded
from .metrics import PRIMARY_METRIC
from .verify import verify_compression

PROMPTS = Path(__file__).resolve().parents[2] / "prompts"


class EventLog:
    def __init__(self, out_dir: Path, llm, stage: str, start_size: int):
        self.out_dir, self.llm, self.stage = Path(out_dir), llm, stage
        self.out_dir.mkdir(parents=True, exist_ok=True)
        self.path = self.out_dir / "events.jsonl"
        self.path.write_text("", encoding="utf-8")
        self.t0, self.lean_runs, self.start_size, self.n = time.time(), 0, start_size, 0

    def write(self, lib_size: int, **fields) -> None:
        u = self.llm.usage
        self.n += 1
        rec = dict(stage=self.stage, order=self.n, **fields, lib_tokens=lib_size,
                   cum_net_tokens=self.start_size - lib_size,
                   cum_llm_calls=u.calls, cum_prompt_tokens=u.prompt_tokens,
                   cum_completion_tokens=u.completion_tokens, cum_cost_usd=round(u.cost_usd, 6),
                   cum_lean_verifications=self.lean_runs,
                   cum_seconds=round(time.time() - self.t0, 1))
        with open(self.path, "a", encoding="utf-8") as f:
            f.write(json.dumps(rec, ensure_ascii=False) + "\n")


def golf(lib: Library, llm, workdir: Path, out_dir: Path, max_attempts: int = 2,
         metric: str = PRIMARY_METRIC, lean_timeout: float = 600) -> Library:
    """Shorten each proof on its own. A rewrite is applied only if it passes every
    acceptance check, adds no declaration and makes the library shorter."""
    system = (PROMPTS / "golf.md").read_text(encoding="utf-8")
    start = lib.totals()[metric]
    log = EventLog(out_dir, llm, "golf", start)
    for name in eligible(lib):
        d = lib.decls[name]
        messages = [{"role": "system", "content": system},
                    {"role": "user", "content": f"```lean\n{d.statement} {d.proof}\n```"}]
        attempts, accepted = [], False
        for i in range(1, max_attempts + 1):
            try:
                r = llm.chat(messages)
            except BudgetExceeded as e:
                attempts.append({"status": f"budget: {e}"})
                break
            att = {"index": i, "response": r.text}
            attempts.append(att)
            messages = messages + [{"role": "assistant", "content": r.text}]
            if re.search(r"<decline>", r.text) and "<proof>" not in r.text:
                att["status"] = "declined"
                break
            body = parse_proof(r.text)
            if body is None:
                att["status"], fb = "format_error", "No <proof> block starting with `:=` found."
            else:
                src = lib.src_bytes
                new = (src[:d.value_start] + body.encode() + src[d.value_stop:]).decode()
                rep = verify_compression(lib, new, Path(workdir) / f"{d.name}.{i}",
                                         timeout=lean_timeout)
                log.lean_runs += 1
                if rep.after is None:
                    att["status"] = "compile_error"
                    fb = "Lean failed to compile:\n\n" + rep.compile_output[:6000]
                elif not rep.accepted or rep.new_decls:
                    att["status"] = "check_failed"
                    fb = "Rejected:\n" + "\n".join(f"- {c.name}: {c.detail}" for c in rep.failed) \
                         + (f"\n- new declarations are not allowed: {rep.new_decls}" if rep.new_decls else "")
                else:
                    att["net"] = lib.totals()[metric] - rep.after.totals()[metric]
                    if att["net"] > 0:
                        att["status"], accepted, lib = "accepted", True, rep.after
                        break
                    att["status"] = "no_gain"
                    fb = "The new proof is verified but not shorter than the current one."
            messages.append({"role": "user", "content": fb + "\n\nAnswer again in the required format."})
        log.write(lib.totals()[metric], targets=[name], accepted=accepted, attempts=attempts)
    (Path(out_dir) / f"{lib.module}.lean").write_text(lib.source, encoding="utf-8")
    return lib


def search(lib: Library, groups: list[list[str]], llm, workdir: Path, out_dir: Path,
           method: str, max_attempts: int, prompt_path: Path | None = None,
           metric: str = PRIMARY_METRIC, lean_timeout: float = 600) -> Library:
    """Try to generalize each group in turn; accepted rewrites are applied before the
    next group is tried. Unaccepted candidates are kept on disk with their measurements."""
    out_dir = Path(out_dir)
    start = lib.totals()[metric]
    log = EventLog(out_dir, llm, f"search:{method}", start)
    (out_dir / "groups.json").write_text(json.dumps(groups, indent=1), encoding="utf-8")
    for gi, group in enumerate(groups, 1):
        res = generalize(lib, group, llm, Path(workdir) / f"task{gi:02d}",
                         max_attempts=max_attempts, metric=metric, lean_timeout=lean_timeout,
                         prompt_path=prompt_path or PROMPTS / "generalize_v2.md")
        save_result(res, out_dir / f"task{gi:02d}", lib, llm)
        log.lean_runs += sum(1 for a in res.attempts if a.report is not None)
        if res.accepted:
            lib = res.after_lib
        log.write(lib.totals()[metric], method=method, targets=res.targets,
                  accepted=res.accepted, stop_reason=res.stop_reason, new_decls=res.new_decls,
                  net_tokens=res.compression[metric]["net"] if res.accepted else 0,
                  attempts=[{"status": a.status,
                             "verified": bool(a.report and a.report["accepted"]),
                             "net": a.compression[metric]["net"] if a.compression else None}
                            for a in res.attempts])
        if res.stop_reason.startswith("budget"):
            break
    (out_dir / f"{lib.module}.lean").write_text(lib.source, encoding="utf-8")
    return lib
