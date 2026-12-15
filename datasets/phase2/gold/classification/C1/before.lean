import Mathlib

namespace GoldC1

theorem sum_range_21 : ∑ i ∈ Finset.range 21, i = 210 := by
  decide

theorem sum_range_31 : ∑ i ∈ Finset.range 31, i = 465 := by
  decide

theorem sum_range_odd (n : ℕ) : ∑ i ∈ Finset.range (2 * n + 1), i = n * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    ring

end GoldC1
