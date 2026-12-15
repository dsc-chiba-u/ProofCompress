"""Command line interface: proofcompress {analyze,verify,generalize,generate,golf,search,ping}."""
from __future__ import annotations

import argparse
import csv
import json
import sys
import tempfile
import time
from pathlib import Path

import yaml

from .generalize import generalize, save_result
from .library import analyze
from .llm import AuthError, LLMClient, LLMConfig
from .metrics import format_table, library_compression
from .verify import verify_compression


def _load(path: str, workdir: Path):
    p = Path(path)
    return analyze(p.read_text(encoding="utf-8"), p.stem, workdir)


def _llm_config(args, role: str = "compressor") -> tuple[LLMConfig, dict]:
    cfg = yaml.safe_load(Path(args.config).read_text(encoding="utf-8"))
    d = dict(cfg[role])
    for k in ("model", "temperature", "max_output_tokens", "max_attempts", "token_budget",
              "cost_limit_usd", "base_url"):
        v = getattr(args, k, None)
        if v is not None:
            d[k] = v
    return LLMConfig.from_dict(d), cfg


def cmd_analyze(args) -> int:
    with tempfile.TemporaryDirectory() as tmp:
        lib = _load(args.file, Path(tmp))
        if args.json:
            print(json.dumps({"totals": lib.totals(),
                              "decls": [d.__dict__ for d in lib.decls.values()]},
                             ensure_ascii=False, indent=1))
            return 0
        print(f"module {lib.module}: totals {lib.totals()}")
        for d in lib.decls.values():
            print(f"- {d.name} [{d.kind}] tokens={d.stats['tokens']} "
                  f"proof_tokens={d.value_stats.get('tokens', 0)} term={d.term_size}")
            print(f"    type: {d.type_pp}")
            print(f"    uses (library): {d.deps_own}")
            print(f"    uses (external): {len(d.deps_external)} constants; axioms {d.axioms}")
    return 0


def cmd_verify(args) -> int:
    with tempfile.TemporaryDirectory() as tmp:
        before = _load(args.before, Path(tmp) / "before")
        targets = [before.resolve(t) for t in args.targets] if args.targets else None
        rep = verify_compression(before, Path(args.after).read_text(encoding="utf-8"),
                                 Path(tmp) / "after", targets=targets)
        print(rep.summary())
        comp = library_compression(before, rep.after) if rep.after is not None else {}
        if comp:
            print(format_table(comp))
        if args.csv:
            Path(args.csv).parent.mkdir(parents=True, exist_ok=True)
            with open(args.csv, "w", newline="", encoding="utf-8") as f:
                w = csv.writer(f)
                w.writerow(["before", "after", "accepted", "failed_checks", "new_decls", "metric",
                            "size_before", "size_after", "net", "ratio"])
                for m, c in (comp or {"-": dict(before="", after="", net="", ratio="")}).items():
                    w.writerow([args.before, args.after, rep.accepted,
                                " ".join(c2.name for c2 in rep.failed), " ".join(rep.new_decls),
                                m, c["before"], c["after"], c["net"],
                                round(c["ratio"], 4) if c["ratio"] != "" else ""])
        print("ACCEPTED" if rep.accepted else "REJECTED")
        return 0 if rep.accepted else 1


def cmd_generalize(args) -> int:
    llm_cfg, cfg = _llm_config(args)
    out = Path(args.out)
    llm = LLMClient(llm_cfg, cache_dir=out / "llm_cache", mode="replay" if args.replay else "live")
    t0 = time.time()
    with tempfile.TemporaryDirectory() as tmp:
        lib = _load(args.file, Path(tmp) / "before")
        res = generalize(lib, args.targets, llm, Path(tmp) / "work",
                         metric=cfg.get("primary_metric", "tokens"),
                         lean_timeout=cfg.get("lean_timeout_sec", 600))
        save_result(res, out, lib, llm)
    u = llm.usage
    for a in res.attempts:
        print(f"attempt {a.index}: {a.status} {a.detail[:200]!r}")
    print(f"accepted={res.accepted} stop={res.stop_reason} new={res.new_decls}")
    if res.compression:
        print(format_table(res.compression))
    print(f"LLM: calls={u.calls} in={u.prompt_tokens} out={u.completion_tokens} "
          f"cost=${u.cost_usd:.4f}; wall={time.time() - t0:.0f}s")
    row = {
        "library": args.file, "targets": " ".join(res.targets), "model": llm_cfg.model,
        "temperature": llm_cfg.temperature, "accepted": res.accepted,
        "stop_reason": res.stop_reason, "attempts": len(res.attempts),
        "failure_reasons": " | ".join(a.status for a in res.attempts if a.status != "accepted"),
        "api_calls": u.calls, "prompt_tokens": u.prompt_tokens,
        "completion_tokens": u.completion_tokens, "cost_usd": round(u.cost_usd, 6),
        "wall_seconds": round(time.time() - t0, 1),
    }
    for m, c in (res.compression or {}).items():
        row.update({f"{m}_before": c["before"], f"{m}_after": c["after"],
                    f"{m}_net": c["net"], f"{m}_ratio": round(c["ratio"], 4)})
    if res.compression and u.total_tokens:
        row["net_tokens_per_1k_llm_tokens"] = round(
            1000 * res.compression["tokens"]["net"] / u.total_tokens, 3)
    with open(out / "summary.csv", "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=list(row))
        w.writeheader()
        w.writerow(row)
    return 0 if res.accepted else 2


def _client(args, role: str, out: Path) -> tuple[LLMClient, dict]:
    llm_cfg, cfg = _llm_config(args, role)
    return LLMClient(llm_cfg, cache_dir=out / "llm_cache" / role,
                     mode="replay" if args.replay else "live"), cfg


def _usage(llm) -> dict:
    u = llm.usage
    return {"provider": llm.config.provider, "region": llm.config.region,
            "model": llm.config.model, "temperature": llm.config.temperature,
            "extra_body": llm.config.extra_body,
            "calls": u.calls, "prompt_tokens": u.prompt_tokens,
            "completion_tokens": u.completion_tokens, "cost_usd": round(u.cost_usd, 6)}


def _sha(path: str) -> str:
    import hashlib
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()[:16]


def cmd_generate(args) -> int:
    from . import generate as gen
    out = Path(args.out)
    prover, cfg = _client(args, "prover", out)
    spec = cfg["libraries"][args.library]
    module = spec["module"]
    meta = {"library": args.library, "mode": args.mode, "spec": spec,
            "prompts": {n: _sha(f"prompts/{n}") for n in
                        ("generate_statements.md", "prove.md", "prove_sequential.md")}}
    if "statements_file" in spec:
        records = gen.parse_statements(Path(spec["statements_file"]).read_text(encoding="utf-8"))
    else:
        sg, _ = _client(args, "statement_generator", out)
        records, _raw = gen.propose_statements(spec["topic"], spec["n_statements"], sg)
        meta["statement_generator"] = _usage(sg)
    with tempfile.TemporaryDirectory() as tmp:
        lib = gen.generate_library(module, records, prover, Path(tmp), args.mode,
                                   prover.config.max_attempts,
                                   lean_timeout=cfg.get("lean_timeout_sec", 600))
        meta["prover"] = _usage(prover)
        gen.save_generation(out, module, lib, records, meta)
    counts = json.loads((out / "meta.json").read_text())["status_counts"]
    print(f"{args.library}: {counts}; totals {lib.totals()}; prover ${prover.usage.cost_usd:.4f}")
    return 0


def _run_meta(out: Path, args, llm, lib_before, lib_after, extra: dict) -> None:
    b, a = lib_before.totals(), lib_after.totals()
    meta = dict(extra, input=args.file, input_sha256=_sha(args.file), llm=_usage(llm),
                before=b, after=a, net_tokens=b["tokens"] - a["tokens"],
                ratio_tokens=round((b["tokens"] - a["tokens"]) / b["tokens"], 4),
                timestamp=time.strftime("%Y-%m-%dT%H:%M:%S%z"))
    (out / "meta.json").write_text(json.dumps(meta, ensure_ascii=False, indent=1), encoding="utf-8")
    print(f"{extra['stage']}: tokens {b['tokens']} -> {a['tokens']} "
          f"({meta['ratio_tokens']:.1%}); LLM ${llm.usage.cost_usd:.4f}")


def cmd_golf(args) -> int:
    from .compress import golf
    out = Path(args.out)
    llm, cfg = _client(args, "compressor", out)
    with tempfile.TemporaryDirectory() as tmp:
        lib = _load(args.file, Path(tmp) / "before")
        after = golf(lib, llm, Path(tmp) / "work", out,
                     max_attempts=cfg["search"]["golf_max_attempts"],
                     lean_timeout=cfg.get("lean_timeout_sec", 600))
        _run_meta(out, args, llm, lib, after, {"stage": "golf", "prompt": _sha("prompts/golf.md")})
    return 0


def cmd_search(args) -> int:
    from .candidates import make_groups
    from .compress import search
    out = Path(args.out)
    llm, cfg = _client(args, "compressor", out)
    sc = dict(cfg["search"])
    for k in ("k_groups", "max_group_size"):       # per-run overrides, recorded in meta.json
        if getattr(args, k, None) is not None:
            sc[k] = getattr(args, k)
    method = "fixed" if args.groups else args.method
    with tempfile.TemporaryDirectory() as tmp:
        lib = _load(args.file, Path(tmp) / "before")
        if args.groups:      # groups chosen elsewhere (e.g. by a search on another version)
            sc["groups_file"] = args.groups
            groups = [[lib.resolve(t) for t in g]
                      for g in json.loads(Path(args.groups).read_text(encoding="utf-8"))]
        else:
            groups = make_groups(args.method, lib, sc["k_groups"], sc["max_group_size"],
                                 sc["random_seed"], llm)
        after = search(lib, groups, llm, Path(tmp) / "work", out, method,
                       max_attempts=sc["max_attempts"],
                       lean_timeout=cfg.get("lean_timeout_sec", 600))
        _run_meta(out, args, llm, lib, after,
                  {"stage": f"search:{method}", "search": sc, "n_groups": len(groups),
                   "prompts": {n: _sha(f"prompts/{n}") for n in
                               ("generalize_v2.md", "propose_groups.md")}})
    return 0


def cmd_pool(args) -> int:
    """Phase 2: a pool of valid statements, each proved independently."""
    from . import generate as gen
    out = Path(args.out)
    prover, cfg = _client(args, "prover", out)
    sg, _ = _client(args, "statement_generator", out)
    spec = cfg["libraries"][args.library]
    pc = spec.get("pool", cfg["pool"])
    module = spec["module"]
    with tempfile.TemporaryDirectory() as tmp:
        records = gen.propose_statement_pool(spec["topic"], module, pc["n_valid"], pc["batch"],
                                             pc["max_batches"], sg, Path(tmp) / "pool", args.workers)
        lib = gen.generate_library(module, records, prover, Path(tmp), "independent",
                                   prover.config.max_attempts, workers=args.workers,
                                   lean_timeout=cfg.get("lean_timeout_sec", 600))
        meta = {"library": args.library, "mode": "independent", "spec": spec, "pool": pc,
                "statement_generator": _usage(sg), "prover": _usage(prover),
                "prompts": {n: _sha(f"prompts/{n}") for n in
                            ("generate_statements.md", "generate_statements_more.md", "prove.md")}}
        gen.save_generation(out, module, lib, records, meta)
    counts = json.loads((out / "meta.json").read_text())["status_counts"]
    print(f"{args.library}: {counts}; totals {lib.totals()}; prover ${prover.usage.cost_usd:.4f}")
    return 0


def cmd_seqgen(args) -> int:
    """Phase 2: prove a fixed list of statements in order (sequential2: lemmas allowed)."""
    from . import generate as gen
    out = Path(args.out)
    prover, cfg = _client(args, "prover", out)
    records = gen.parse_statements(Path(args.statements).read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory() as tmp:
        lib = gen.generate_library(args.module, records, prover, Path(tmp), args.mode,
                                   prover.config.max_attempts, workers=args.workers,
                                   lean_timeout=cfg.get("lean_timeout_sec", 600))
        meta = {"library": out.name, "mode": args.mode, "statements": args.statements,
                "spec": {"module": args.module, "role": args.mode}, "prover": _usage(prover),
                "prompts": {n: _sha(f"prompts/{n}") for n in ("prove.md", "prove_sequential_v2.md")}}
        gen.save_generation(out, args.module, lib, records, meta)
    counts = json.loads((out / "meta.json").read_text())["status_counts"]
    print(f"{out}: {counts}; totals {lib.totals()}; prover ${prover.usage.cost_usd:.4f}")
    return 0


def cmd_golf2(args) -> int:
    from .phase2 import golf_parallel
    out = Path(args.out)
    llm, cfg = _client(args, "compressor", out)
    t0 = time.time()
    with tempfile.TemporaryDirectory() as tmp:
        lib = _load(args.file, Path(tmp) / "before")
        after, info = golf_parallel(lib, llm, Path(tmp) / "work", out,
                                    max_attempts=cfg["search"]["golf_max_attempts"],
                                    workers=args.workers, timeout=cfg.get("lean_timeout_sec", 600))
        _run_meta(out, args, llm, lib, after, {"stage": "golf", "prompt": _sha("prompts/golf.md"),
                                               "wall_seconds": round(time.time() - t0, 1), **info})
    return 0


def cmd_search2(args) -> int:
    from .candidates import make_groups2
    from .phase2 import TaskLLM, search_parallel
    out = Path(args.out)
    llm, cfg = _client(args, "compressor", out)
    sc = dict(cfg["search"])
    for k in ("k_groups", "max_group_size"):
        if getattr(args, k, None) is not None:
            sc[k] = getattr(args, k)
    t0 = time.time()
    with tempfile.TemporaryDirectory() as tmp:
        lib = _load(args.file, Path(tmp) / "before")
        info, tl = {}, TaskLLM(llm)
        if args.groups:
            groups = [[lib.resolve(t) for t in g]
                      for g in json.loads(Path(args.groups).read_text(encoding="utf-8"))]
        else:
            groups = make_groups2(args.method, lib, sc["k_groups"], sc["max_group_size"],
                                  sc["random_seed"], tl, info)
        if info:
            out.mkdir(parents=True, exist_ok=True)
            (out / "grouping.json").write_text(json.dumps(info, ensure_ascii=False, indent=1),
                                               encoding="utf-8")
        gu = dict(tl.usage(), seconds=round(time.time() - t0, 1))
        summ = search_parallel(lib, groups, llm, Path(tmp) / "work", out, args.method,
                               max_attempts=sc["max_attempts"], extend=not args.no_extend,
                               m_ext=sc.get("m_ext", 12), workers=args.workers,
                               timeout=cfg.get("lean_timeout_sec", 600), grouping_usage=gu)
        b = lib.totals()
        vc = summ["variants"]["c"]
        meta = {"stage": f"search:{args.method}", "method": args.method, "search": sc,
                "n_groups": len(groups), "n_theorems": len(lib.decls),
                "input": args.file, "input_sha256": _sha(args.file), "llm": _usage(llm),
                "grouping_usage": gu, "before": b, "after": vc["after"],
                "net_tokens": vc["net_tokens"], "ratio_tokens": round(vc["net_tokens"] / b["tokens"], 4),
                "variants": summ["variants"], "usage": summ["usage"],
                "wall_seconds": round(time.time() - t0, 1),
                "prompts": {n: _sha(f"prompts/{n}") for n in
                            ("generalize_v2.md", "propose_groups.md", "extend_retrieve.md",
                             "extend_derive.md", "describe_theorem.md")},
                "timestamp": time.strftime("%Y-%m-%dT%H:%M:%S%z")}
        (out / "meta.json").write_text(json.dumps(meta, ensure_ascii=False, indent=1), encoding="utf-8")
        print(f"search:{args.method}: {len(groups)} groups; net a/b/c = "
              + "/".join(str(summ['variants'][v]['net_tokens']) for v in "abc")
              + f" of {b['tokens']}; LLM ${llm.usage.cost_usd:.4f}")
    return 0


def cmd_ping(args) -> int:
    llm_cfg, _ = _llm_config(args, args.role)
    llm_cfg.max_output_tokens = 64
    llm = LLMClient(llm_cfg)
    r = llm.chat([{"role": "user", "content": "Reply with the single word: pong"}])
    print(f"model={r.model} reply={r.text.strip()[:40]!r} in={r.prompt_tokens} "
          f"out={r.completion_tokens} cost=${r.cost_usd:.6f}")
    return 0


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(prog="proofcompress")
    sub = p.add_subparsers(dest="cmd", required=True)

    a = sub.add_parser("analyze", help="extract declarations, dependencies and sizes")
    a.add_argument("file")
    a.add_argument("--json", action="store_true")
    a.set_defaults(fn=cmd_analyze)

    v = sub.add_parser("verify", help="check a compressed library against the original")
    v.add_argument("before")
    v.add_argument("after")
    v.add_argument("--targets", nargs="*")
    v.add_argument("--csv", help="write the check result and compression table to this file")
    v.set_defaults(fn=cmd_verify)

    def llm_opts(sp):
        sp.add_argument("--config", default="configs/default.yaml")
        sp.add_argument("--model")
        sp.add_argument("--base-url", dest="base_url")
        sp.add_argument("--temperature", type=float)
        sp.add_argument("--max-output-tokens", dest="max_output_tokens", type=int)
        sp.add_argument("--max-attempts", dest="max_attempts", type=int)
        sp.add_argument("--token-budget", dest="token_budget", type=int)
        sp.add_argument("--cost-limit-usd", dest="cost_limit_usd", type=float)

    g = sub.add_parser("generalize", help="LLM generalization of manually chosen targets")
    g.add_argument("file")
    g.add_argument("--targets", nargs="+", required=True)
    g.add_argument("--out", required=True)
    g.add_argument("--replay", action="store_true",
                   help="use only recorded responses in OUT/llm_cache (no API calls)")
    llm_opts(g)
    g.set_defaults(fn=cmd_generalize)

    ge = sub.add_parser("generate", help="generate a library (statements + proofs) with an LLM")
    ge.add_argument("--library", required=True, help="key under `libraries` in the config")
    ge.add_argument("--mode", default="independent", choices=["independent", "sequential"])
    ge.add_argument("--out", required=True)
    ge.add_argument("--replay", action="store_true")
    llm_opts(ge)
    ge.set_defaults(fn=cmd_generate)

    go = sub.add_parser("golf", help="per-theorem proof shortening, no new declarations")
    go.add_argument("file")
    go.add_argument("--out", required=True)
    go.add_argument("--replay", action="store_true")
    llm_opts(go)
    go.set_defaults(fn=cmd_golf)

    se = sub.add_parser("search", help="generalize candidate groups of a whole library")
    se.add_argument("file")
    se.add_argument("--method", default="llm", choices=["llm", "syntactic", "dependency", "random"])
    se.add_argument("--groups", help="JSON file with the candidate groups (overrides --method)")
    se.add_argument("--k-groups", dest="k_groups", type=int)
    se.add_argument("--max-group-size", dest="max_group_size", type=int)
    se.add_argument("--out", required=True)
    se.add_argument("--replay", action="store_true")
    llm_opts(se)
    se.set_defaults(fn=cmd_search)

    po = sub.add_parser("pool", help="phase 2: statement pool with independent proofs")
    po.add_argument("--library", required=True)
    po.add_argument("--out", required=True)
    po.add_argument("--workers", type=int, default=8)
    po.add_argument("--replay", action="store_true")
    llm_opts(po)
    po.set_defaults(fn=cmd_pool)

    sq = sub.add_parser("seqgen", help="phase 2: prove a fixed statement list")
    sq.add_argument("--statements", required=True)
    sq.add_argument("--module", required=True)
    sq.add_argument("--mode", default="sequential2", choices=["independent", "sequential", "sequential2"])
    sq.add_argument("--out", required=True)
    sq.add_argument("--workers", type=int, default=8)
    sq.add_argument("--replay", action="store_true")
    llm_opts(sq)
    sq.set_defaults(fn=cmd_seqgen)

    g2 = sub.add_parser("golf2", help="phase 2: parallel golf on projections")
    g2.add_argument("file")
    g2.add_argument("--out", required=True)
    g2.add_argument("--workers", type=int, default=8)
    g2.add_argument("--replay", action="store_true")
    llm_opts(g2)
    g2.set_defaults(fn=cmd_golf2)

    s2 = sub.add_parser("search2", help="phase 2: parallel search with extension")
    s2.add_argument("file")
    s2.add_argument("--method", default="llm",
                    choices=["llm", "syntactic", "dependency", "random", "semantic", "antiunif",
                             "dep_syn", "dep_sem"])
    s2.add_argument("--groups")
    s2.add_argument("--k-groups", dest="k_groups", type=int)
    s2.add_argument("--max-group-size", dest="max_group_size", type=int)
    s2.add_argument("--no-extend", dest="no_extend", action="store_true")
    s2.add_argument("--out", required=True)
    s2.add_argument("--workers", type=int, default=8)
    s2.add_argument("--replay", action="store_true")
    llm_opts(s2)
    s2.set_defaults(fn=cmd_search2)

    pg = sub.add_parser("ping", help="minimal API connectivity check")
    pg.add_argument("--role", default="compressor", choices=["compressor", "prover", "statement_generator", "classifier"])
    llm_opts(pg)
    pg.set_defaults(fn=cmd_ping)

    args = p.parse_args(argv)
    try:
        return args.fn(args)
    except AuthError as e:
        # Answered calls are already in the response cache; the same command resumes there.
        print(f"STOPPED (credentials): {e}\nRenew the key and run the same command again.",
              file=sys.stderr)
        return 3


if __name__ == "__main__":
    sys.exit(main())
