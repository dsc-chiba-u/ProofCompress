import Mathlib

namespace GoldC4

theorem lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

theorem succ_lt_two_pow (k : ℕ) : k + 1 < 2 ^ (k + 1) := by
  exact lt_two_pow (k + 1)

theorem mul_lt_two_pow (a b : ℕ) : a * b < 2 ^ (a * b) := by
  exact lt_two_pow (a * b)

theorem sq_add_lt_two_pow (m : ℕ) : m ^ 2 + m < 2 ^ (m ^ 2 + m) := by
  exact lt_two_pow (m ^ 2 + m)

end GoldC4
