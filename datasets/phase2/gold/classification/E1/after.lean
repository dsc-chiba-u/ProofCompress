import Mathlib

namespace GoldE1

theorem succ_dvd_add_two_pow_add (a n : ℕ) : a + 1 ∣ (a + 2) ^ n + a := by
  have h1 : a + 1 ∣ (a + 2) ^ n - 1 := by
    simpa using Nat.sub_one_dvd_pow_sub_one (a + 2) n
  have h2 : 1 ≤ (a + 2) ^ n := Nat.one_le_pow _ _ (by omega)
  have h3 : (a + 2) ^ n + a = ((a + 2) ^ n - 1) + (a + 1) := by omega
  rw [h3]
  exact Dvd.dvd.add h1 (dvd_refl _)

theorem seven_dvd (n : ℕ) : 7 ∣ 8 ^ n + 6 := by
  simpa using succ_dvd_add_two_pow_add 6 n

theorem four_dvd (n : ℕ) : 4 ∣ 5 ^ n + 3 := by
  simpa using succ_dvd_add_two_pow_add 3 n

theorem ten_dvd (n : ℕ) : 10 ∣ 11 ^ n + 9 := by
  simpa using succ_dvd_add_two_pow_add 9 n

end GoldE1
