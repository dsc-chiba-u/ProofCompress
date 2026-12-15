import Mathlib

namespace GoldF2

theorem five_mul_sum_sq (a b : ℤ) : ∃ x y : ℤ, 5 * (a ^ 2 + b ^ 2) = x ^ 2 + y ^ 2 := by
  exact ⟨a - 2 * b, 2 * a + b, by ring⟩

theorem thirteen_mul_sum_sq (a b : ℤ) : ∃ x y : ℤ, 13 * (a ^ 2 + b ^ 2) = x ^ 2 + y ^ 2 := by
  exact ⟨2 * a - 3 * b, 3 * a + 2 * b, by ring⟩

theorem two_mul_sum_sq (a b : ℤ) : ∃ x y : ℤ, 2 * (a ^ 2 + b ^ 2) = x ^ 2 + y ^ 2 := by
  exact ⟨a - b, a + b, by ring⟩

end GoldF2
