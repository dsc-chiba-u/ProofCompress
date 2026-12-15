import Mathlib

namespace GoldG3

theorem three_dvd_of_pos (n : ℕ) (hn : 1 ≤ n) : 3 ∣ n ^ 3 + 2 * n := by
  clear hn
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c + k ^ 2 + k + 1, by
      rw [show (k + 1) ^ 3 + 2 * (k + 1) = (k ^ 3 + 2 * k) + 3 * (k ^ 2 + k + 1) by ring, hc]
      ring⟩

theorem three_dvd_of_mod_one (n : ℕ) (hn : n % 3 = 1) : 3 ∣ n ^ 3 + 2 * n := by
  obtain ⟨q, rfl⟩ : ∃ q, n = 3 * q + 1 := ⟨n / 3, by omega⟩
  exact ⟨9 * q ^ 3 + 9 * q ^ 2 + 5 * q + 1, by ring⟩

theorem three_dvd_of_mod_two (n : ℕ) (hn : n % 3 = 2) : 3 ∣ n ^ 3 + 2 * n := by
  obtain ⟨q, rfl⟩ : ∃ q, n = 3 * q + 2 := ⟨n / 3, by omega⟩
  exact ⟨9 * q ^ 3 + 18 * q ^ 2 + 14 * q + 4, by ring⟩

end GoldG3
