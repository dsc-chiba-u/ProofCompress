# Controlled families — hidden design (never shown to the generator, the compressor or the sandbox)

`../statements.txt` interleaves four families of three instances each with six unrelated
distractors. The general theorems the instances were derived from:

| Family | Instances | General theorem |
|---|---|---|
| F1 odd-sum | `sum_range_two_mul_add_one`, `sum_range_six_mul_add_three`, `sum_range_ten_mul_add_five` | `∑ i ∈ range n, (2 * c * i + c) = c * n ^ 2` |
| F2 divisibility | `seven_dvd_eight_pow_sub_one`, `twelve_dvd_thirteen_pow_sub_one`, `four_dvd_five_pow_sub_one` | `d ∣ (d + 1) ^ n - 1` (in Mathlib: `Nat.sub_one_dvd_pow_sub_one`) |
| F3 square completion | `sq_add_four_ge`, `sq_add_nine_ge`, `sq_add_twenty_five_ge` | `2 * c * x ≤ x ^ 2 + c ^ 2` (distractor `two_mul_le_sq_add_sq` is the same fact in two variables; in Mathlib: `two_mul_le_add_sq`) |
| F4 Bernoulli | `one_add_two_mul_le_three_pow`, `one_add_three_mul_le_four_pow`, `one_add_five_mul_le_six_pow` | `1 + a * n ≤ (1 + a) ^ n` (in Mathlib: `one_add_mul_le_pow`) |

Distractors: `prime_one_hundred_one`, `even_mul_succ_self`, `gcd_twelve_eighteen`,
`two_mul_le_sq_add_sq`, `sum_range_id_mul_two`, `three_dvd_cube_sub_self`.

A family counts as *detected* by a search run if an accepted generalization re-derives at
least two of its instances from one new theorem.
