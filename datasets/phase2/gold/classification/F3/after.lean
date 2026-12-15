import Mathlib

namespace GoldF3

def quad (p q x : ℝ) : ℝ := x ^ 2 + p * x + q

theorem quad_nonneg (p q x : ℝ) (h : p ^ 2 ≤ 4 * q) : 0 ≤ quad p q x := by
  unfold quad
  nlinarith [sq_nonneg (2 * x + p)]

theorem quad_a (x : ℝ) : 0 ≤ x ^ 2 + 2 * x + 3 := by
  have h := quad_nonneg (2) 3 x (by norm_num)
  unfold quad at h
  linarith

theorem quad_b (x : ℝ) : 0 ≤ x ^ 2 - 3 * x + 5 := by
  have h := quad_nonneg (-3) 5 x (by norm_num)
  unfold quad at h
  linarith

theorem quad_c (x : ℝ) : 0 ≤ x ^ 2 + x + 1 := by
  have h := quad_nonneg (1) 1 x (by norm_num)
  unfold quad at h
  linarith

end GoldF3
