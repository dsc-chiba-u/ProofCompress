import Mathlib

namespace GoldE2

theorem sum_three_two (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (3 * i + 2) + 3 * n = n * (3 * n + 4) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith

theorem sum_five_one (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (5 * i + 1) + 5 * n = n * (5 * n + 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith

theorem sum_seven_four (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (7 * i + 4) + 7 * n = n * (7 * n + 8) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith

end GoldE2
