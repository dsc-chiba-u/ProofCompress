import Mathlib

namespace GoldE4

theorem add_sq_sub_sq (k n : ℕ) : (n + k) ^ 2 - n ^ 2 = 2 * k * n + k ^ 2 := by
  have h : (n + k) ^ 2 = n ^ 2 + (2 * k * n + k ^ 2) := by ring
  rw [h, Nat.add_sub_cancel_left]

theorem gap_three (n : ℕ) : (n + 3) ^ 2 - n ^ 2 = 6 * n + 9 := by
  simpa using add_sq_sub_sq 3 n

theorem gap_five (n : ℕ) : (n + 5) ^ 2 - n ^ 2 = 10 * n + 25 := by
  simpa using add_sq_sub_sq 5 n

theorem gap_ten (n : ℕ) : (n + 10) ^ 2 - n ^ 2 = 20 * n + 100 := by
  simpa using add_sq_sub_sq 10 n

end GoldE4
