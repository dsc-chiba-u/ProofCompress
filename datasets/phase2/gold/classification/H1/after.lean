import Mathlib

namespace GoldH1

theorem sums_both :
    (∀ n : ℕ, ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2) ∧
    (∀ n : ℕ, ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n) := by
  refine ⟨fun n => ?_, fun n => ?_⟩
  · induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  · induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega

theorem sum_odd_eq_sq (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  exact sums_both.1 n

theorem sum_pow_two_add_one (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n := by
  exact sums_both.2 n

end GoldH1
