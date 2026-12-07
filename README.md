# ProofCompress

A framework for automated generalization and compression of Lean 4 proof libraries using dependency analysis and LLMs.

**Status: proof of concept.** Given individually proved theorems A, B, C, an LLM proposes a general
theorem G; the original theorems are re-derived from G; the rewrite is accepted only if the original
statements are preserved exactly and the whole library (including G and its proof) gets shorter.

Documents (Japanese): [research plan](docs/research_plan.md) · [related work](docs/related_work.md) ·
[implementation design](docs/implementation_design.md) · [PoC summary](docs/PoC_summary.md)

## Requirements

- Linux with [bubblewrap](https://github.com/containers/bubblewrap) (`bwrap`) — used to sandbox generated Lean code
- Python ≥ 3.10
- [elan](https://github.com/leanprover/elan) (Lean toolchain manager)
- ~11 GB disk (Lean toolchain ≈ 3 GB, Mathlib with prebuilt cache ≈ 7.5 GB), ≥ 16 GB RAM

## Install

```bash
# Lean 4.36.0 + Mathlib v4.36.0 (versions pinned in lean/lean-toolchain and lean/lake-manifest.json)
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
export PATH=$HOME/.elan/bin:$PATH
cd lean && lake exe cache get && lake build pctool && cd ..

# Python
python3 -m venv .venv
.venv/bin/pip install -r requirements.lock.txt   # pinned versions
.venv/bin/pip install -e ".[dev]"
```

## Usage

```bash
# Tests: positive/negative controls, sandbox isolation, mock-LLM end-to-end (no API, ~2 min)
.venv/bin/pytest

# Extract declarations, dependencies and sizes
.venv/bin/proofcompress analyze datasets/tiny/before/Tiny.lean

# Check a compressed library against the original and report net compression
.venv/bin/proofcompress verify datasets/tiny/before/Tiny.lean datasets/tiny/gold/Tiny.lean \
    --targets six_dvd_seven_pow_sub_one four_dvd_five_pow_sub_one ten_dvd_eleven_pow_sub_one

# LLM generalization of manually chosen targets (calls the API; costs money)
export OPENROUTER_API_KEY=...      # never stored by the tool
.venv/bin/proofcompress ping
.venv/bin/proofcompress generalize datasets/tiny/before/Tiny.lean \
    --targets six_dvd_seven_pow_sub_one four_dvd_five_pow_sub_one ten_dvd_eleven_pow_sub_one \
    --out results/tiny/llm_run1 [--model MODEL_ID] [--cost-limit-usd 0.5]

# Re-run from recorded responses, without the API
.venv/bin/proofcompress generalize ... --out results/tiny/llm_run1 --replay
```

Model, temperature, output/token budgets, attempt limit and cost limit are set in
`configs/default.yaml` or by CLI flags. The same steps are available as a Snakemake workflow in
`experiments/tiny/Snakefile`.

## Layout

| Path | Content |
|---|---|
| `src/proofcompress/` | Python implementation |
| `lean/` | Lake project: pinned Mathlib and `pctool` (extraction) |
| `prompts/`, `configs/` | LLM prompt and settings |
| `datasets/` | Test libraries; `gold/` holds reference answers and is never shown to the compressor |
| `tests/` | Unit tests and controls |
| `experiments/`, `results/` | Workflows and outputs |
| `docs/` | Plans and reports |

## License

See [LICENSE](LICENSE).
