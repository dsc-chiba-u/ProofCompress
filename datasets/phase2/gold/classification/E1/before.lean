import Mathlib

namespace GoldE1

theorem seven_dvd (n : ℕ) : 7 ∣ 8 ^ n + 6 := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

theorem four_dvd (n : ℕ) : 4 ∣ 5 ^ n + 3 := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

theorem ten_dvd (n : ℕ) : 10 ∣ 11 ^ n + 9 := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

end GoldE1
