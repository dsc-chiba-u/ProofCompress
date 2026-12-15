import Mathlib

namespace GoldF3

theorem quad_a (x : ℝ) : 0 ≤ x ^ 2 + 2 * x + 3 := by
  nlinarith [sq_nonneg (x + 1)]

theorem quad_b (x : ℝ) : 0 ≤ x ^ 2 - 3 * x + 5 := by
  nlinarith [sq_nonneg (2 * x - 3)]

theorem quad_c (x : ℝ) : 0 ≤ x ^ 2 + x + 1 := by
  nlinarith [sq_nonneg (2 * x + 1)]

end GoldF3
