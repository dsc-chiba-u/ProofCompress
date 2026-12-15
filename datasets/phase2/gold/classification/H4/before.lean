import Mathlib

namespace GoldH4

theorem three_dvd_four_pow_add_two (n : ℕ) : 3 ∣ 4 ^ n + 2 := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

theorem lt_two_pow_self (n : ℕ) : n < 2 ^ n := by
  exact Nat.lt_two_pow_self

theorem two_dvd_mul_succ (n : ℕ) : 2 ∣ n * (n + 1) := by
  rw [← even_iff_two_dvd, Nat.even_mul, Nat.even_iff, Nat.even_iff]
  omega

end GoldH4
