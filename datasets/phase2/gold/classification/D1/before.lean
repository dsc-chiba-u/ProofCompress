import Mathlib

namespace GoldD1

theorem sum_two_sq_mod_four (a b : ℕ) : (a ^ 2 + b ^ 2) % 4 ≠ 3 := by
  have key : ∀ n : ℕ, n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
    intro n
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left
      ring_nf
      omega
    · right
      ring_nf
      omega
  have ha := key a
  have hb := key b
  omega

theorem sq_add_two_mod_four (a : ℕ) : (a ^ 2 + 2) % 4 ≠ 0 := by
  have key : ∀ n : ℕ, n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
    intro n
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left
      ring_nf
      omega
    · right
      ring_nf
      omega
  have ha := key a
  omega

theorem three_sq_mod_four (a b c : ℕ) (h : (a ^ 2 + b ^ 2 + c ^ 2) % 4 = 0) : a ^ 2 % 4 = 0 := by
  have key : ∀ n : ℕ, n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
    intro n
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left
      ring_nf
      omega
    · right
      ring_nf
      omega
  have ha := key a
  have hb := key b
  have hc := key c
  omega

end GoldD1
