import Mathlib

namespace GoldD4

theorem sum_two_cubes_mod_nine (a b : ℤ) : (a ^ 3 + b ^ 3) % 9 ≠ 4 := by
  have key : ∀ t : ℤ, t ^ 3 % 9 = 0 ∨ t ^ 3 % 9 = 1 ∨ t ^ 3 % 9 = 8 := by
    intro t
    have h : t % 9 = 0 ∨ t % 9 = 1 ∨ t % 9 = 2 ∨ t % 9 = 3 ∨ t % 9 = 4 ∨ t % 9 = 5 ∨ t % 9 = 6
        ∨ t % 9 = 7 ∨ t % 9 = 8 := by omega
    rcases h with h | h | h | h | h | h | h | h | h <;> simp [pow_succ, Int.mul_emod, h]
  have ha := key a
  have hb := key b
  omega

theorem sum_three_cubes_mod_nine (a b c : ℤ) : (a ^ 3 + b ^ 3 + c ^ 3) % 9 ≠ 4 := by
  have key : ∀ t : ℤ, t ^ 3 % 9 = 0 ∨ t ^ 3 % 9 = 1 ∨ t ^ 3 % 9 = 8 := by
    intro t
    have h : t % 9 = 0 ∨ t % 9 = 1 ∨ t % 9 = 2 ∨ t % 9 = 3 ∨ t % 9 = 4 ∨ t % 9 = 5 ∨ t % 9 = 6
        ∨ t % 9 = 7 ∨ t % 9 = 8 := by omega
    rcases h with h | h | h | h | h | h | h | h | h <;> simp [pow_succ, Int.mul_emod, h]
  have ha := key a
  have hb := key b
  have hc := key c
  omega

theorem cube_add_three_mod_nine (a : ℤ) : (a ^ 3 + 3) % 9 ≠ 0 := by
  have key : ∀ t : ℤ, t ^ 3 % 9 = 0 ∨ t ^ 3 % 9 = 1 ∨ t ^ 3 % 9 = 8 := by
    intro t
    have h : t % 9 = 0 ∨ t % 9 = 1 ∨ t % 9 = 2 ∨ t % 9 = 3 ∨ t % 9 = 4 ∨ t % 9 = 5 ∨ t % 9 = 6
        ∨ t % 9 = 7 ∨ t % 9 = 8 := by omega
    rcases h with h | h | h | h | h | h | h | h | h <;> simp [pow_succ, Int.mul_emod, h]
  have ha := key a
  omega

end GoldD4
