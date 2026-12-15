import Mathlib

namespace GoldC2

theorem even_shift (k : ℕ) : Even ((k + 3) * (k + 3 + 1)) := by
  rw [Nat.even_mul, Nat.even_iff, Nat.even_iff]
  omega

theorem even_sq (m : ℕ) : Even (m ^ 2 * (m ^ 2 + 1)) := by
  generalize m ^ 2 = t
  rw [Nat.even_mul, Nat.even_iff, Nat.even_iff]
  omega

theorem even_sum (a b : ℕ) : Even ((a + b) * (a + b + 1)) := by
  rw [Nat.even_mul, Nat.even_iff, Nat.even_iff]
  omega

end GoldC2
