import Mathlib

namespace GoldC3

theorem six_mul_le (x : ℝ) : 6 * x ≤ x ^ 2 + 9 := by
  nlinarith [sq_nonneg (x - 3)]

theorem shifted_le (x y : ℝ) : 2 * (x + 1) * y ≤ (x + 1) ^ 2 + y ^ 2 := by
  nlinarith [sq_nonneg (x + 1 - y)]

theorem four_mul_le_sq_add (a b : ℝ) : 4 * a * b ≤ (a + b) ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

end GoldC3
