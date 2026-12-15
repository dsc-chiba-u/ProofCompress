import Mathlib

namespace GoldE2

theorem two_mul_sum_arith (a b n : ℕ) :
    2 * ∑ i ∈ Finset.range n, (a * i + b) + a * n = n * (a * n + 2 * b) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith

theorem sum_three_two (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (3 * i + 2) + 3 * n = n * (3 * n + 4) := by
  simpa using two_mul_sum_arith 3 2 n

theorem sum_five_one (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (5 * i + 1) + 5 * n = n * (5 * n + 2) := by
  simpa using two_mul_sum_arith 5 1 n

theorem sum_seven_four (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (7 * i + 4) + 7 * n = n * (7 * n + 8) := by
  simpa using two_mul_sum_arith 7 4 n

end GoldE2
