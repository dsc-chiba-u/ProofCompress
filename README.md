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

**Status (2026-12-10).** Research direction changed from algorithm development to an empirical
study. Done: a tiny, artificial positive control showing the instrument works (the general theorem
found there already exists in Mathlib), and the Phase 1 pilot on naturally generated libraries
(three domains of about 30 theorems plus a controlled library; Amazon Bedrock). Pilot outcome, by
the pre-registered criteria: "intermediate". Per-proof shortening alone removed 26-51% of the
tokens; cross-theorem generalization after that removed 0-2.6%, and non-trivial generalizations
were adopted in one library only. Many verified generalizations exist but do not repay the cost
of the new theorem at this size. See the [pilot report](docs/pilot_report.md). A post-hoc
analysis (2026-12-14, exploratory) found that 57 of the 93 verified candidates on golfed libraries
can never pay off (the derivation is not shorter than the golfed proof) and the rest break even
at a median of 6 targets, above the group size limit of 4; candidates found on raw libraries
still verify after golf but lose their net gain. See the
[post-hoc analysis](docs/posthoc_analysis.md). Follow-up experiments (2026-12-15,
[design](docs/followup_design.md), [report](docs/followup_report.md)): with the same candidate
groups, golf did not reduce the discovery of verified generalizations (21 of 21 groups before and
after) but reduced those with a net gain from 12 to 2; generalizing before golf gave longer
libraries than golf alone; controlled families paid off at size 12 (4 of 4) but only 2 of 4 at
size 6; independent and sequential proof generation did not differ beyond replicate variation,
while the difference between domains was stable across six libraries each.
Phase 2 (2026-12-17, [design](docs/phase2_design.md), [report](docs/phase2_report.md)): 15 statement
sets (3 domains x 5), nested libraries of 32/64/128/256 statements, 8 candidate search methods, 419
runs, all passing the final whole-library check. Net compression by generalization after golf rose
from 1.2% at 32 statements to 3.8% at 256 (pre-registered test, Holm-adjusted p = 0.017), but only
when the search budget grows with the library and derivations are applied selectively and beyond
the initial group; the introduction cost of a new theorem stayed near 70 tokens, so the gain is
decided by how many theorems it applies to. Independent vs sequential generation, domains (at 32
statements) and search methods (dependency vs others, including DreamProver-style clustering)
showed no significant difference; only random and anti-unification grouping were clearly worse.
Golf alone still removes 27-38%. Statement sets of the same domain overlap by 29-42% at 256
statements, which weakens the replication at large sizes.

Documents (Japanese): [research plan](docs/research_plan.md) ·
[experiment design (pre-registered pilot)](docs/experiment_design.md) ·
[follow-up design](docs/followup_design.md) · [follow-up report](docs/followup_report.md) ·
[Phase 2 design](docs/phase2_design.md) · [Phase 2 report](docs/phase2_report.md) ·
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
# Default provider is Amazon Bedrock (configs/bedrock.yaml, configs/pilot_bedrock.yaml):
export AWS_BEARER_TOKEN_BEDROCK=...   # never stored by the tool; bound to the region it was issued in
.venv/bin/proofcompress ping --config configs/bedrock.yaml
# OpenRouter still works with `provider: openrouter` configs (configs/default.yaml, configs/pilot.yaml)
# and OPENROUTER_API_KEY. If a key expires mid-run the command exits with code 3; renew the key
# and run the same command again: answered calls are replayed from OUT/llm_cache.
.venv/bin/proofcompress generalize datasets/tiny/before/Tiny.lean \
    --targets six_dvd_seven_pow_sub_one four_dvd_five_pow_sub_one ten_dvd_eleven_pow_sub_one \
    --out results/tiny/llm_run1 [--model MODEL_ID] [--cost-limit-usd 0.5]

# Re-run from recorded responses, without the API
.venv/bin/proofcompress generalize ... --out results/tiny/llm_run1 --replay
```

### Pilot pipeline (library generation → golf → generalization search)

```bash
# Generate a library: the LLM proposes statements, then proves each one in a fresh context
C=configs/pilot_bedrock.yaml
.venv/bin/proofcompress generate --config $C --library dev_algebra --out datasets/pilot2/dev_algebra
# Per-theorem proof shortening without new declarations
.venv/bin/proofcompress golf datasets/pilot2/dev_algebra/DevAlgebra.lean --config $C --out results/pilot2/dev_algebra/golf
# Generalize candidate groups chosen by llm | syntactic | dependency | random
.venv/bin/proofcompress search results/pilot2/dev_algebra/golf/DevAlgebra.lean --method syntactic \
    --config $C --out results/pilot2/dev_algebra/golfed_syntactic
# Everything, as a workflow (resumable: run the same command again after an interruption)
snakemake -s experiments/pilot/Snakefile -j3 --keep-going --rerun-incomplete all \
    --config tag=pilot2 pilot_config=configs/pilot_bedrock.yaml
```

`pilot2` is the Amazon Bedrock run. `datasets/pilot/` and `results/pilot/` hold an earlier,
incomplete run through OpenRouter with other models; it is kept as a preliminary experiment
and is not pooled with `pilot2`.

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
