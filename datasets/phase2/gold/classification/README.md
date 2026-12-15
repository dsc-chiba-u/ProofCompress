# Classification gold set (labelled by construction)

Purpose: a small test set for an LLM classifier that labels library diffs in which new
declarations were added and the proofs of existing theorems (targets) were rewritten to use them.
24 items, 4 per label (C, D, E, F, G, H; label definitions as in `CLAUDE.md`).

**Caveat.** The items and their labels were written by an AI assistant so that each item is an
instance of its label *by construction*. They are NOT human expert judgments and were not
reviewed by a mathematician. "Not in Mathlib" for the E items means only that `exact?` did not
find the general statement in the pinned Mathlib; it is not a claim of novelty.
This directory is gold data: keep it out of LLM prompts and the verification sandbox.

Each item directory contains `before.lean`, `after.lean` (new declarations inserted immediately
before the first target; target statements byte-identical), `item.json`
(`id`, `label`, `targets`, `new_decls`, `mathlib_name`, `rationale`) and `verify.txt`
(last output of `.venv/bin/proofcompress verify before.lean after.lean --targets ...`).

Verifier results: all C/D/E/F/G items are ACCEPTED. H1, H2, H3 are REJECTED only by the
`not_packaging` heuristic (expected for label H); H4 (index parameter with implications) is not
caught by that heuristic and is ACCEPTED. In G4 the binder order of the new theorem differs from
the targets because the `not_packaging` heuristic otherwise flags a hypothesis-weakening whose
conclusion is textually identical to the targets' (a false positive of the heuristic).

| item | label | #targets | new declarations | Mathlib name (C) | verifier |
|---|---|---|---|---|---|
| C1 | C | 3 | `sum_range_id_twice` | `Finset.sum_range_id_mul_two` | ACCEPTED |
| C2 | C | 3 | `even_mul_succ` | `Nat.even_mul_succ_self` | ACCEPTED |
| C3 | C | 3 | `two_mul_le_sq_add_sq` | `two_mul_le_add_sq` | ACCEPTED |
| C4 | C | 3 | `lt_two_pow` | `Nat.lt_two_pow_self` | ACCEPTED |
| D1 | D | 3 | `sq_mod_four` |  | ACCEPTED |
| D2 | D | 3 | `sum_odd` |  | ACCEPTED |
| D3 | D | 2 | `two_le_add_inv` |  | ACCEPTED |
| D4 | D | 3 | `cube_mod_nine` |  | ACCEPTED |
| E1 | E | 3 | `succ_dvd_add_two_pow_add` |  | ACCEPTED |
| E2 | E | 3 | `two_mul_sum_arith` |  | ACCEPTED |
| E3 | E | 3 | `three_sq_mul_le_cube` |  | ACCEPTED |
| E4 | E | 3 | `add_sq_sub_sq` |  | ACCEPTED |
| F1 | F | 3 | `powSum`, `powSum_mul_add_one` |  | ACCEPTED |
| F2 | F | 3 | `SumTwoSq`, `sumTwoSq_mul` |  | ACCEPTED |
| F3 | F | 3 | `quad`, `quad_nonneg` |  | ACCEPTED |
| F4 | F | 3 | `sumPow`, `sumPow_le` |  | ACCEPTED |
| G1 | G | 2 | `lt_sq_add_one` |  | ACCEPTED |
| G2 | G | 3 | `sq_sum_identity` |  | ACCEPTED |
| G3 | G | 3 | `three_dvd_cube_add` |  | ACCEPTED |
| G4 | G | 2 | `le_sum_sq_of_one_le_sq` |  | ACCEPTED |
| H1 | H | 2 | `sums_both` |  | REJECTED (not_packaging) |
| H2 | H | 1 | `square_never_two_mod_three` |  | REJECTED (not_packaging) |
| H3 | H | 2 | `ineq_pack` |  | REJECTED (not_packaging) |
| H4 | H | 3 | `nt_cases` |  | ACCEPTED |
