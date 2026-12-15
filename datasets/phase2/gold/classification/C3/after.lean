import Mathlib

namespace GoldC3

theorem two_mul_le_sq_add_sq (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem six_mul_le (x : ℝ) : 6 * x ≤ x ^ 2 + 9 := by
  have h := two_mul_le_sq_add_sq x 3
  norm_num at h
  linarith

theorem shifted_le (x y : ℝ) : 2 * (x + 1) * y ≤ (x + 1) ^ 2 + y ^ 2 := by
  exact two_mul_le_sq_add_sq (x + 1) y

theorem four_mul_le_sq_add (a b : ℝ) : 4 * a * b ≤ (a + b) ^ 2 := by
  have h := two_mul_le_sq_add_sq a b
  nlinarith [h]

end GoldC3
