import Mathlib

namespace GoldG3

theorem three_dvd_cube_add (n : ℕ) : 3 ∣ n ^ 3 + 2 * n := by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c + k ^ 2 + k + 1, by
      rw [show (k + 1) ^ 3 + 2 * (k + 1) = (k ^ 3 + 2 * k) + 3 * (k ^ 2 + k + 1) by ring, hc]
      ring⟩

theorem three_dvd_of_pos (n : ℕ) (hn : 1 ≤ n) : 3 ∣ n ^ 3 + 2 * n := by
  exact three_dvd_cube_add n

theorem three_dvd_of_mod_one (n : ℕ) (hn : n % 3 = 1) : 3 ∣ n ^ 3 + 2 * n := by
  exact three_dvd_cube_add n

theorem three_dvd_of_mod_two (n : ℕ) (hn : n % 3 = 2) : 3 ∣ n ^ 3 + 2 * n := by
  exact three_dvd_cube_add n

end GoldG3
