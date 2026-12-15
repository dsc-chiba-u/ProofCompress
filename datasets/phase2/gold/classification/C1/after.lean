import Mathlib

namespace GoldC1

theorem sum_range_id_twice (n : ℕ) : (∑ i ∈ Finset.range n, i) * 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

theorem sum_range_21 : ∑ i ∈ Finset.range 21, i = 210 := by
  have h := sum_range_id_twice 21
  omega

theorem sum_range_31 : ∑ i ∈ Finset.range 31, i = 465 := by
  have h := sum_range_id_twice 31
  omega

theorem sum_range_odd (n : ℕ) : ∑ i ∈ Finset.range (2 * n + 1), i = n * (2 * n + 1) := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by norm_num)
  rw [sum_range_id_twice, Nat.add_sub_cancel]
  ring

end GoldC1
