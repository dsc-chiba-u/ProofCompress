import Mathlib

namespace GoldG1

theorem lt_sq_add_one_of_pos (x : ℝ) (hx : 0 < x) : x < x ^ 2 + 1 := by
  nlinarith [sq_nonneg (x - 1)]

theorem lt_sq_add_one_of_mem (y : ℝ) (h1 : 1 ≤ y) (h2 : y ≤ 10) : y < y ^ 2 + 1 := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1)]

end GoldG1
