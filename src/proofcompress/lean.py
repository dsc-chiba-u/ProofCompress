"""Sandboxed access to Lean: compiling untrusted files and running pctool.

Everything that touches generated Lean code runs inside bubblewrap with
no network, an empty environment, and a filesystem view that contains only
the Lean toolchain, the Mathlib build (read-only) and one scratch directory.
The repository itself (datasets, gold answers, configs) and $HOME are not visible.
"""
from __future__ import annotations

import functools
import json
import os
import shutil
import subprocess
from dataclasses import dataclass
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
LEAN_DIR = Path(os.environ.get("PROOFCOMPRESS_LEAN_DIR", REPO_ROOT / "lean"))


class LeanToolError(RuntimeError):
    pass


@dataclass(frozen=True)
class Toolchain:
    prefix: Path          # toolchain root (contains bin/lean)
    lean_path: str        # LEAN_PATH with Mathlib and dependencies
    pctool: Path

    @property
    def lean(self) -> Path:
        return self.prefix / "bin" / "lean"


@functools.lru_cache(maxsize=1)
def toolchain() -> Toolchain:
    env = dict(os.environ)
    env["PATH"] = f"{Path.home() / '.elan' / 'bin'}:{env.get('PATH', '')}"

    def run(*cmd: str) -> str:
        r = subprocess.run(cmd, cwd=LEAN_DIR, env=env, capture_output=True, text=True)
        if r.returncode != 0:
            raise LeanToolError(f"{' '.join(cmd)} failed: {r.stderr.strip()}")
        return r.stdout.strip()

    prefix = Path(run("lean", "--print-prefix"))
    lean_path = run("lake", "env", "printenv", "LEAN_PATH")
    pctool = LEAN_DIR / ".lake" / "build" / "bin" / "pctool"
    if not pctool.exists():
        raise LeanToolError(f"{pctool} not found; run `lake build pctool` in {LEAN_DIR}")
    return Toolchain(prefix, lean_path, pctool)


@dataclass
class RunResult:
    returncode: int
    stdout: str
    stderr: str
    timed_out: bool = False

    @property
    def ok(self) -> bool:
        return self.returncode == 0 and not self.timed_out


def sandbox_run(cmd: list[str], *, rw: Path, ro: tuple[Path, ...] = (),
                timeout: float = 600, lean_path_prefix: Path | None = None) -> RunResult:
    """Run `cmd` inside bubblewrap. `rw` is mounted read-write and is the cwd."""
    tc = toolchain()
    if shutil.which("bwrap") is None:
        raise LeanToolError("bubblewrap (bwrap) is required for sandboxed verification")
    rw = Path(rw).resolve()
    args = [
        "bwrap", "--unshare-all", "--die-with-parent", "--new-session", "--clearenv",
        "--ro-bind", "/usr", "/usr",
        "--symlink", "usr/lib", "/lib", "--symlink", "usr/lib64", "/lib64",
        "--symlink", "usr/bin", "/bin",
        "--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp",
        "--ro-bind", str(tc.prefix), str(tc.prefix),
        "--ro-bind", str(LEAN_DIR / ".lake"), str(LEAN_DIR / ".lake"),
    ]
    for p in ro:
        p = Path(p).resolve()
        args += ["--ro-bind", str(p), str(p)]
    lean_path = f"{lean_path_prefix}:{tc.lean_path}" if lean_path_prefix else tc.lean_path
    args += ["--bind", str(rw), str(rw), "--chdir", str(rw),
             "--setenv", "LEAN_PATH", lean_path,
             "--setenv", "PATH", f"{tc.prefix}/bin:/usr/bin",
             "--setenv", "LEAN_NUM_THREADS", "4"]
    try:
        r = subprocess.run(args + cmd, capture_output=True, text=True, timeout=timeout,
                           env={})
        return RunResult(r.returncode, r.stdout, r.stderr)
    except subprocess.TimeoutExpired as e:
        out = e.stdout.decode() if isinstance(e.stdout, bytes) else (e.stdout or "")
        return RunResult(-1, out, "timeout", timed_out=True)


def compile_module(source: str, module: str, workdir: Path, timeout: float = 600) -> RunResult:
    """Write `source` to workdir/<module>.lean and compile it to workdir/<module>.olean."""
    workdir = Path(workdir)
    workdir.mkdir(parents=True, exist_ok=True)
    for stale in workdir.glob(f"{module}.olean*"):
        stale.unlink()
    (workdir / f"{module}.lean").write_text(source, encoding="utf-8")
    tc = toolchain()
    # autoImplicit is off, as in Mathlib: an undefined name in a generated statement must be
    # an error, not a silently added universally quantified variable.
    return sandbox_run([str(tc.lean), "-DautoImplicit=false", "-o", f"{module}.olean",
                        f"{module}.lean"],
                       rw=workdir, timeout=timeout)


def _pctool(args: list[str], *, rw: Path, ro: tuple[Path, ...] = (), timeout: float = 600) -> dict:
    r = sandbox_run([str(toolchain().pctool), *args], rw=rw, ro=ro, timeout=timeout)
    if not r.ok:
        raise LeanToolError(f"pctool {args[0]} failed (rc={r.returncode}, timeout={r.timed_out}): {r.stderr.strip()[:2000]}")
    return json.loads(r.stdout)


def parse_file(workdir: Path, module: str) -> dict:
    workdir = Path(workdir).resolve()
    return _pctool(["parse", str(workdir / f"{module}.lean")], rw=workdir)


def extract_module(workdir: Path, module: str) -> dict:
    workdir = Path(workdir).resolve()
    return _pctool(["extract", str(workdir), module], rw=workdir)


def kernel_check(workdir: Path, module: str, timeout: float = 600) -> RunResult:
    """Re-check every declaration of the compiled module with the Lean kernel, in a
    separate process (`leanchecker`, shipped with the toolchain), on top of its imports."""
    workdir = Path(workdir).resolve()
    tc = toolchain()
    return sandbox_run([str(tc.prefix / "bin" / "leanchecker"), module], rw=workdir,
                       timeout=timeout, lean_path_prefix=workdir)
