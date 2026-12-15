import Mathlib

namespace GoldE3

theorem cubic_one (x : ℝ) (hx : 0 ≤ x) : 3 * x ≤ x ^ 3 + 2 := by
  nlinarith [mul_nonneg (add_nonneg hx (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg (x - 1))]

theorem cubic_two (x : ℝ) (hx : 0 ≤ x) : 12 * x ≤ x ^ 3 + 16 := by
  nlinarith [mul_nonneg (add_nonneg hx (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg (x - 2))]

theorem cubic_three (x : ℝ) (hx : 0 ≤ x) : 27 * x ≤ x ^ 3 + 54 := by
  nlinarith [mul_nonneg (add_nonneg hx (by norm_num : (0 : ℝ) ≤ 6)) (sq_nonneg (x - 3))]

end GoldE3
