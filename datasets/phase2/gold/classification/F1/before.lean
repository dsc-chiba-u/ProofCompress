import Mathlib

namespace GoldF1

theorem pow_two_sum (n : ℕ) : (∑ i ∈ Finset.range n, 2 ^ i) + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem pow_three_sum (n : ℕ) : (∑ i ∈ Finset.range n, 3 ^ i) * 2 + 1 = 3 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem pow_five_sum (n : ℕ) : (∑ i ∈ Finset.range n, 5 ^ i) * 4 + 1 = 5 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

end GoldF1
