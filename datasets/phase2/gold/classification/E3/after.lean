import Mathlib

namespace GoldE3

theorem three_sq_mul_le_cube (c x : ℝ) (hc : 0 ≤ c) (hx : 0 ≤ x) :
    3 * c ^ 2 * x ≤ x ^ 3 + 2 * c ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg hx (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc)) (sq_nonneg (x - c))]

theorem cubic_one (x : ℝ) (hx : 0 ≤ x) : 3 * x ≤ x ^ 3 + 2 := by
  have h := three_sq_mul_le_cube 1 x (by norm_num) hx
  norm_num at h
  linarith

theorem cubic_two (x : ℝ) (hx : 0 ≤ x) : 12 * x ≤ x ^ 3 + 16 := by
  have h := three_sq_mul_le_cube 2 x (by norm_num) hx
  norm_num at h
  linarith

theorem cubic_three (x : ℝ) (hx : 0 ≤ x) : 27 * x ≤ x ^ 3 + 54 := by
  have h := three_sq_mul_le_cube 3 x (by norm_num) hx
  norm_num at h
  linarith

end GoldE3
