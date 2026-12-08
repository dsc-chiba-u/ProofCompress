# ProofCompress

An empirical study of how the **generation process** of formal mathematical knowledge shapes its
latent generalizability: how much can a Lean 4 library be shortened by introducing new general
theorems that subsume several existing ones, and does this differ between theorems an AI proved
independently, theorems it proved sequentially with access to earlier ones, and human-curated libraries?

The compression pipeline in this repository is the **measuring instrument**, not the contribution.
Given individually proved theorems A, B, C, an LLM proposes a general theorem G; the original
theorems are re-derived from G; the rewrite counts only if every original statement is preserved
exactly (after elaboration) and the whole library, including G and its proof, gets shorter.
The technical ingredients are known from prior work (DreamProver, VeriBase, LeanLean, REFACTOR,
TacMiner, ...) and are not claimed as novel. We make no claim about the mathematical novelty or
importance of any generated theorem.

**Status (2026-12-08).** Research direction changed from algorithm development to an empirical
study. Done: a tiny, artificial positive control showing the instrument works (the general theorem
found there already exists in Mathlib). Designed and implemented, not yet run: a pilot on naturally
generated libraries (`docs/experiment_design.md`).

Documents (Japanese): [research plan](docs/research_plan.md) ·
[experiment design (pre-registered pilot)](docs/experiment_design.md) ·
related work: [algorithms](docs/related_work.md), [empirical question](docs/related_work_empirical.md) ·
[implementation design](docs/implementation_design.md) · [tiny PoC summary](docs/PoC_summary.md) ·
[previous plan (history)](docs/archive/research_plan_2026-12-07_algorithm.md)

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

### Pilot pipeline (library generation → golf → generalization search)

```bash
# Generate a library: the LLM proposes statements, then proves each one in a fresh context
.venv/bin/proofcompress generate --config configs/pilot.yaml --library dev_algebra --out datasets/pilot/dev_algebra
# Per-theorem proof shortening without new declarations
.venv/bin/proofcompress golf datasets/pilot/dev_algebra/DevAlgebra.lean --config configs/pilot.yaml --out results/pilot/dev_algebra/golf
# Generalize candidate groups chosen by llm | syntactic | dependency | random
.venv/bin/proofcompress search results/pilot/dev_algebra/golf/DevAlgebra.lean --method syntactic \
    --config configs/pilot.yaml --out results/pilot/dev_algebra/golfed_syntactic
# Everything, as a workflow
snakemake -s experiments/pilot/Snakefile -j4 all
```

All three call the API and accept `--replay`. Every run writes `meta.json`, per-task records
(including verified candidates that did not shorten the library) and `events.jsonl` with the
cumulative search budget.

Model, temperature, output/token budgets, attempt limit and cost limit are set in
`configs/default.yaml` or by CLI flags. The same steps are available as a Snakemake workflow in
`experiments/tiny/Snakefile`.

## Layout

| Path | Content |
|---|---|
| `src/proofcompress/` | Python implementation |
| `lean/` | Lake project: pinned Mathlib and `pctool` (extraction) |
| `prompts/`, `configs/` | LLM prompt and settings |
| `datasets/` | Test libraries; `gold/` holds reference answers and is never shown to the compressor; `pilot/` holds generated libraries (immutable) |
| `tests/` | Unit tests and controls |
| `experiments/`, `results/` | Workflows and outputs |
| `docs/` | Plans and reports |

## License

See [LICENSE](LICENSE).
