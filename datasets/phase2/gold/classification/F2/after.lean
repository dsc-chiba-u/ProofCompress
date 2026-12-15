import Mathlib

namespace GoldF2

def SumTwoSq (n : ℤ) : Prop := ∃ x y : ℤ, n = x ^ 2 + y ^ 2

theorem sumTwoSq_mul {m n : ℤ} (hm : SumTwoSq m) (hn : SumTwoSq n) : SumTwoSq (m * n) := by
  obtain ⟨a, b, rfl⟩ := hm
  obtain ⟨c, d, rfl⟩ := hn
  exact ⟨a * c - b * d, a * d + b * c, by ring⟩

theorem five_mul_sum_sq (a b : ℤ) : ∃ x y : ℤ, 5 * (a ^ 2 + b ^ 2) = x ^ 2 + y ^ 2 := by
  exact sumTwoSq_mul (m := 5) (n := a ^ 2 + b ^ 2) ⟨1, 2, by norm_num⟩ ⟨a, b, rfl⟩

theorem thirteen_mul_sum_sq (a b : ℤ) : ∃ x y : ℤ, 13 * (a ^ 2 + b ^ 2) = x ^ 2 + y ^ 2 := by
  exact sumTwoSq_mul (m := 13) (n := a ^ 2 + b ^ 2) ⟨2, 3, by norm_num⟩ ⟨a, b, rfl⟩

theorem two_mul_sum_sq (a b : ℤ) : ∃ x y : ℤ, 2 * (a ^ 2 + b ^ 2) = x ^ 2 + y ^ 2 := by
  exact sumTwoSq_mul (m := 2) (n := a ^ 2 + b ^ 2) ⟨1, 1, by norm_num⟩ ⟨a, b, rfl⟩

end GoldF2
