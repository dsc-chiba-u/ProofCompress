import Mathlib

namespace GoldH3

theorem two_mul_le_sq_add_one (x : ℝ) : 2 * x ≤ x ^ 2 + 1 := by
  nlinarith [sq_nonneg (x - 1)]

theorem mul_le_sq_add_sq (x y : ℝ) : x * y ≤ x ^ 2 + y ^ 2 := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]

end GoldH3
