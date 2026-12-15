import Mathlib

namespace GoldG4

theorem le_sum_sq_of_one_le_sq (n : ℕ) (a : ℕ → ℝ) (h : ∀ i, 1 ≤ a i ^ 2) :
    (n : ℝ) ≤ ∑ i ∈ Finset.range n, a i ^ 2 := by
  calc (n : ℝ) = ∑ _i ∈ Finset.range n, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ Finset.range n, a i ^ 2 := Finset.sum_le_sum (fun i _ => h i)

theorem le_sum_sq_of_one_le (a : ℕ → ℝ) (n : ℕ) (h : ∀ i, 1 ≤ a i) : (n : ℝ) ≤ ∑ i ∈ Finset.range n, a i ^ 2 := by
  exact le_sum_sq_of_one_le_sq n a (fun i => by nlinarith [h i])

theorem le_sum_sq_of_le_neg_one (a : ℕ → ℝ) (n : ℕ) (h : ∀ i, a i ≤ -1) : (n : ℝ) ≤ ∑ i ∈ Finset.range n, a i ^ 2 := by
  exact le_sum_sq_of_one_le_sq n a (fun i => by nlinarith [h i])

end GoldG4
