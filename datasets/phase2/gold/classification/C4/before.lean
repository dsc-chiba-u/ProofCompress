import Mathlib

namespace GoldC4

theorem succ_lt_two_pow (k : ℕ) : k + 1 < 2 ^ (k + 1) := by
  induction k with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ]
    omega

theorem mul_lt_two_pow (a b : ℕ) : a * b < 2 ^ (a * b) := by
  generalize a * b = n
  induction n with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ]
    omega

theorem sq_add_lt_two_pow (m : ℕ) : m ^ 2 + m < 2 ^ (m ^ 2 + m) := by
  generalize m ^ 2 + m = n
  induction n with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ]
    omega

end GoldC4
