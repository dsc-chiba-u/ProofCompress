import Mathlib

namespace GoldH2

theorem two_dvd_mul_succ (n : ℕ) : 2 ∣ n * (n + 1) := by
  rw [← even_iff_two_dvd, Nat.even_mul, Nat.even_iff, Nat.even_iff]
  omega

theorem square_never_two_mod_three (m : ℕ) : m ^ 2 % 3 ≠ 2 := by
  have h : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [pow_two, Nat.mul_mod, h]

theorem sq_mod_three_ne_two (n : ℕ) : n ^ 2 % 3 ≠ 2 := by
  exact square_never_two_mod_three n

theorem four_dvd_sq_of_even (n : ℕ) (h : 2 ∣ n) : 4 ∣ n ^ 2 := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k ^ 2, by ring⟩

end GoldH2
