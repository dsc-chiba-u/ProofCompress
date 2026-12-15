import Mathlib

namespace GoldC2

theorem even_mul_succ (n : ℕ) : Even (n * (n + 1)) := by
  rcases Nat.even_or_odd n with h | h
  · exact h.mul_right _
  · exact h.add_one.mul_left _

theorem even_shift (k : ℕ) : Even ((k + 3) * (k + 3 + 1)) := by
  exact even_mul_succ (k + 3)

theorem even_sq (m : ℕ) : Even (m ^ 2 * (m ^ 2 + 1)) := by
  exact even_mul_succ (m ^ 2)

theorem even_sum (a b : ℕ) : Even ((a + b) * (a + b + 1)) := by
  exact even_mul_succ (a + b)

end GoldC2
