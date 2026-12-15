import Mathlib

namespace GoldH3

theorem ineq_pack (b : Bool) (x y : ℝ) :
    if b = true then 2 * x ≤ x ^ 2 + 1 else x * y ≤ x ^ 2 + y ^ 2 := by
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]
  · simp only [ite_true]
    nlinarith [sq_nonneg (x - 1)]

theorem two_mul_le_sq_add_one (x : ℝ) : 2 * x ≤ x ^ 2 + 1 := by
  have h := ineq_pack true x 0
  simp only [ite_true] at h
  exact h

theorem mul_le_sq_add_sq (x y : ℝ) : x * y ≤ x ^ 2 + y ^ 2 := by
  have h := ineq_pack false x y
  simp only [Bool.false_eq_true, ite_false] at h
  exact h

end GoldH3
