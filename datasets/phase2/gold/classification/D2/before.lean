import Mathlib

namespace GoldD2

theorem sum_two_mul_add_three (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 3) = n ^ 2 + 2 * n := by
  have key : ∀ m : ℕ, ∑ i ∈ Finset.range m, (2 * i + 1) = m ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have e : ∑ i ∈ Finset.range n, (2 * i + 3)
      = ∑ i ∈ Finset.range n, (2 * i + 1) + ∑ i ∈ Finset.range n, 2 := by
    rw [← Finset.sum_add_distrib]
  rw [e, key, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

theorem sum_four_mul_add_two (n : ℕ) : ∑ i ∈ Finset.range n, (4 * i + 2) = 2 * n ^ 2 := by
  have key : ∀ m : ℕ, ∑ i ∈ Finset.range m, (2 * i + 1) = m ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [← key n, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem sum_shift_by_len (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1 + n) = 2 * n ^ 2 := by
  have key : ∀ m : ℕ, ∑ i ∈ Finset.range m, (2 * i + 1) = m ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [Finset.sum_add_distrib, key, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

end GoldD2
