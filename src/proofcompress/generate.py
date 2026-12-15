"""Generation of a Lean library by an LLM: statements, then proofs.

The generator never learns that the library will later be compressed. Every proposed
statement ends in exactly one recorded status:
  format_invalid | statement_invalid | duplicate | proof_failed | accepted
"""
from __future__ import annotations

import hashlib
import json
import re
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from .library import CompileError, Library, analyze
from .llm import BudgetExceeded
from .verify import verify_compression

PROMPTS = Path(__file__).resolve().parents[2] / "prompts"
NAME_RE = re.compile(r"^theorem\s+([A-Za-z_][A-Za-z0-9_']*)(?=[\s:({\[⦃])")


def header(module: str) -> str:
    return f"import Mathlib\n\nnamespace {module}\n\n"


def footer(module: str) -> str:
    return f"\nend {module}\n"


def parse_statements(text: str) -> list[dict]:
    """Blocks <theorem>theorem name ... : type</theorem> -> records with a status."""
    out, seen = [], set()
    for m in re.finditer(r"<theorem>\s*(.*?)\s*</theorem>", text, re.S):
        stmt = m.group(1).strip()
        nm = NAME_RE.match(stmt)
        rec = {"name": nm.group(1) if nm else None, "statement": stmt, "status": None,
               "detail": ""}
        if not nm:
            rec.update(status="format_invalid", detail="does not start with `theorem <name>`")
        elif ":=" in stmt:
            rec.update(status="format_invalid", detail="contains `:=`")
        elif rec["name"] in seen:
            rec.update(status="format_invalid", detail="repeated name")
        else:
            seen.add(rec["name"])
        out.append(rec)
    return out


def propose_statements(topic: str, n: int, llm) -> tuple[list[dict], str]:
    prompt = (PROMPTS / "generate_statements.md").read_text(encoding="utf-8")
    r = llm.chat([{"role": "user", "content": prompt.format(topic=topic, n=n)}])
    return parse_statements(r.text), r.text


def propose_statement_pool(topic: str, module: str, n_valid: int, batch: int, max_batches: int,
                           llm, workdir: Path, workers: int = 6) -> list[dict]:
    """Collect at least `n_valid` statements that elaborate and are pairwise different, in
    batches of `batch`. From the second batch on the model is shown the statements proposed
    so far and asked for different ones. Records carry `batch`; invalid ones are kept."""
    first = (PROMPTS / "generate_statements.md").read_text(encoding="utf-8")
    more = (PROMPTS / "generate_statements_more.md").read_text(encoding="utf-8")
    records: list[dict] = []
    for b in range(1, max_batches + 1):
        if b == 1:
            content = first.format(topic=topic, n=batch)
        else:
            existing = "\n".join(r["statement"] for r in records if r["name"])
            content = more.format(topic=topic, n=batch, existing=existing)
        r = llm.chat([{"role": "user", "content": content}])
        names = {x["name"] for x in records}
        new = parse_statements(r.text)
        for x in new:
            x["batch"] = b
            if x["status"] is None and x["name"] in names:
                x.update(status="format_invalid", detail="repeated name")
        records += new
        # validity and duplicates are decided over everything proposed so far
        for x in records:
            if x["status"] in ("duplicate",):
                x.update(status=None, detail="")
        check_statements(records, module, Path(workdir) / f"batch{b}", workers, recheck=True)
        if sum(x["status"] is None for x in records) >= n_valid:
            break
    return records


def _skeleton(prefix: str, rec: dict, module: str) -> str:
    return f"{prefix}{rec['statement']} := by sorry\n{footer(module)}"


def check_statements(records: list[dict], module: str, workdir: Path,
                     workers: int = 6, recheck: bool = False) -> None:
    """Elaborate every statement on its own (proof replaced by sorry); mark invalid ones
    and statements whose elaborated type duplicates an earlier one. With `recheck`, the
    elaborated type is remembered in the record, so repeated calls compile only new ones."""
    todo = [r for r in records if r["status"] is None]

    def one(rec):
        if recheck and rec.get("type_hash"):
            return rec["type_hash"], ""
        try:
            lib = analyze(_skeleton(header(module), rec, module), module,
                          Path(workdir) / "statements" / rec["name"])
        except CompileError as e:
            return None, e.output[:2000]
        d = lib.decls.get(f"{module}.{rec['name']}")
        if d is None or d.kind != "theorem" or len(lib.decls) != 1:
            return None, "not exactly one theorem with the given name"
        c = next(c for c in lib.extract["constants"] if c["name"] == d.name)
        return hashlib.sha1(c["typeRepr"].encode()).hexdigest(), ""

    with ThreadPoolExecutor(workers) as ex:
        results = list(ex.map(one, todo))
    seen: dict[str, str] = {}
    for rec, (type_repr, err) in zip(todo, results):
        if type_repr is None:
            rec.update(status="statement_invalid", detail=err)
            continue
        rec["type_hash"] = type_repr       # sha1 of the elaborated type
        if type_repr in seen:
            rec.update(status="duplicate", detail=f"same elaborated type as {seen[type_repr]}")
        else:
            seen[type_repr] = rec["name"]


def parse_proof(text: str) -> str | None:
    m = re.search(r"<proof>\s*(.*?)\s*</proof>", text, re.S)
    if not m:
        return None
    body = m.group(1)
    f = re.fullmatch(r"```[a-zA-Z0-9]*\n(.*?)\n?```", body, re.S)
    body = (f.group(1) if f else body).strip()
    return body if body.startswith(":=") else None


def parse_lemmas(text: str) -> str:
    m = re.search(r"<lemmas>\s*(.*?)\s*</lemmas>", text, re.S)
    if not m:
        return ""
    body = m.group(1)
    f = re.fullmatch(r"```[a-zA-Z0-9]*\n(.*?)\n?```", body, re.S)
    return (f.group(1) if f else body).strip()


def prove(rec: dict, prefix: str, module: str, llm, workdir: Path, system_prompt: str,
          max_attempts: int, lean_timeout: float = 600, allow_aux: bool = False) -> None:
    """Fill rec['proof'] (and status) for one statement. `prefix` is the file content
    before the statement: the bare header (independent generation) or the header plus
    the theorems proved so far (sequential generation)."""
    workdir = Path(workdir)
    rec["attempts"] = []
    try:
        skel = analyze(_skeleton(prefix, rec, module), module, workdir / "skeleton",
                       timeout=lean_timeout)
    except CompileError as e:     # can happen only with a prefix (name clash etc.)
        rec.update(status="statement_invalid", detail=e.output[:2000])
        return
    shown = prefix if prefix != header(module) else "import Mathlib\n\n"
    messages = [{"role": "system", "content": system_prompt},
                {"role": "user", "content": f"```lean\n{shown}{rec['statement']}\n```"}]
    for i in range(1, max_attempts + 1):
        try:
            r = llm.chat(messages)
        except BudgetExceeded as e:
            rec.update(status="proof_failed", detail=f"budget: {e}")
            return
        att = {"index": i, "response": r.text, "prompt_tokens": r.prompt_tokens,
               "completion_tokens": r.completion_tokens, "cost_usd": r.cost_usd}
        rec["attempts"].append(att)
        messages = messages + [{"role": "assistant", "content": r.text}]
        body = parse_proof(r.text)
        if body is None:
            att["status"] = "format_error"
            fb = "Your answer did not contain a <proof> block starting with `:=`."
        else:
            aux = parse_lemmas(r.text) if allow_aux else ""
            src = f"{prefix}{aux + chr(10) + chr(10) if aux else ''}{rec['statement']} {body}\n{footer(module)}"
            rep = verify_compression(skel, src, workdir / f"attempt{i}", timeout=lean_timeout)
            extra = [] if allow_aux else [n for n in rep.new_decls]
            if allow_aux and rep.after is not None:      # auxiliary declarations: theorems only
                extra = [n for n in rep.new_decls if rep.after.decls.get(n) is None
                         or rep.after.decls[n].kind != "theorem"]
            if rep.accepted and not extra:
                att["status"] = "accepted"
                rec.update(status="accepted", proof=body)
                if aux:
                    rec.update(aux=aux, aux_names=list(rep.new_decls))
                return
            if rep.after is None:
                att["status"] = "compile_error"
                fb = "Lean failed to compile your proof:\n\n" + rep.compile_output[:6000]
            else:
                att["status"] = "check_failed"
                fb = "The proof compiled but was rejected:\n" + "\n".join(
                    [f"- {c.name}: {c.detail}" for c in rep.failed]
                    + ([f"- additional declarations are not allowed: {extra}"] if extra else []))
            att["detail"] = fb[:3000]
        messages.append({"role": "user", "content": fb + "\n\nAnswer again in the required format."})
    rec.update(status="proof_failed", detail=f"no verified proof in {max_attempts} attempts")


def assemble(records: list[dict], module: str) -> str:
    body = "\n\n".join((r["aux"] + "\n\n" if r.get("aux") else "") + f"{r['statement']} {r['proof']}"
                       for r in records if r["status"] == "accepted")
    return f"{header(module)}{body}\n{footer(module)}"


def generate_library(module: str, records: list[dict], prover, workdir: Path, mode: str,
                     max_attempts: int, workers: int = 6, lean_timeout: float = 600) -> Library:
    """Prove the valid statements. mode: 'independent' (each theorem in a fresh context,
    in parallel) or 'sequential' (in order, earlier theorems visible and usable)."""
    assert mode in ("independent", "sequential", "sequential2")
    workdir = Path(workdir)
    check_statements(records, module, workdir, workers, recheck=True)
    todo = [r for r in records if r["status"] is None]
    if mode == "independent":
        system = (PROMPTS / "prove.md").read_text(encoding="utf-8")
        with ThreadPoolExecutor(workers) as ex:
            list(ex.map(lambda r: prove(r, header(module), module, prover,
                                        workdir / "proofs" / r["name"], system, max_attempts,
                                        lean_timeout), todo))
    else:
        v2 = mode == "sequential2"       # v2: auxiliary lemmas may be added
        system = (PROMPTS / ("prove_sequential_v2.md" if v2 else "prove_sequential.md")
                  ).read_text(encoding="utf-8")
        prefix = header(module)
        for r in todo:
            prove(r, prefix, module, prover, workdir / "proofs" / r["name"], system,
                  max_attempts, lean_timeout, allow_aux=v2)
            if r["status"] == "accepted":
                prefix += (r["aux"] + "\n\n" if r.get("aux") else "") \
                    + f"{r['statement']} {r['proof']}\n\n"
    return analyze(assemble(records, module), module, workdir / "library", timeout=lean_timeout)


def save_generation(out_dir: Path, module: str, lib: Library, records: list[dict],
                    meta: dict) -> None:
    out_dir = Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / f"{module}.lean").write_text(lib.source, encoding="utf-8")
    (out_dir / "generation_log.json").write_text(
        json.dumps(records, ensure_ascii=False, indent=1), encoding="utf-8")
    counts: dict[str, int] = {}
    for r in records:
        counts[r["status"]] = counts.get(r["status"], 0) + 1
    meta = dict(meta, module=module, status_counts=counts, totals=lib.totals(),
                n_theorems=len(lib.decls),
                library_sha256=hashlib.sha256(lib.source.encode()).hexdigest(),
                timestamp=time.strftime("%Y-%m-%dT%H:%M:%S%z"))
    (out_dir / "meta.json").write_text(json.dumps(meta, ensure_ascii=False, indent=1),
                                       encoding="utf-8")
