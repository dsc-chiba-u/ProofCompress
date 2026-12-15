import Mathlib

namespace GoldD3

theorem four_le_sum_mul_inv_sum (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 ≤ (a + b) * (1 / a + 1 / b) := by
  have key : ∀ t : ℝ, 0 < t → 2 ≤ t + 1 / t := by
    intro t ht
    have h1 : t + 1 / t - 2 = (t - 1) ^ 2 / t := by
      field_simp
      ring
    have h2 : 0 ≤ (t - 1) ^ 2 / t := by positivity
    linarith
  have h := key (a / b) (div_pos ha hb)
  have e : (a + b) * (1 / a + 1 / b) = 2 + (a / b + 1 / (a / b)) := by
    field_simp
    ring
  linarith

theorem six_le_cyclic (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 6 ≤ (a + b) / c + (b + c) / a + (c + a) / b := by
  have key : ∀ t : ℝ, 0 < t → 2 ≤ t + 1 / t := by
    intro t ht
    have h1 : t + 1 / t - 2 = (t - 1) ^ 2 / t := by
      field_simp
      ring
    have h2 : 0 ≤ (t - 1) ^ 2 / t := by positivity
    linarith
  have h1 := key (a / b) (div_pos ha hb)
  have h2 := key (b / c) (div_pos hb hc)
  have h3 := key (c / a) (div_pos hc ha)
  have e : (a + b) / c + (b + c) / a + (c + a) / b
      = (a / b + 1 / (a / b)) + (b / c + 1 / (b / c)) + (c / a + 1 / (c / a)) := by
    field_simp
    ring
  linarith

end GoldD3
