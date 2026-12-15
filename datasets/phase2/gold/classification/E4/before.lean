import Mathlib

namespace GoldE4

theorem gap_three (n : ℕ) : (n + 3) ^ 2 - n ^ 2 = 6 * n + 9 := by
  have h : (n + 3) ^ 2 = n ^ 2 + (6 * n + 9) := by ring
  rw [h, Nat.add_sub_cancel_left]

theorem gap_five (n : ℕ) : (n + 5) ^ 2 - n ^ 2 = 10 * n + 25 := by
  have h : (n + 5) ^ 2 = n ^ 2 + (10 * n + 25) := by ring
  rw [h, Nat.add_sub_cancel_left]

theorem gap_ten (n : ℕ) : (n + 10) ^ 2 - n ^ 2 = 20 * n + 100 := by
  have h : (n + 10) ^ 2 = n ^ 2 + (20 * n + 100) := by ring
  rw [h, Nat.add_sub_cancel_left]

end GoldE4
