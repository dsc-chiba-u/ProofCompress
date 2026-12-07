import Mathlib

namespace Defs

/-- Twice a number. -/
def twice (n : ℕ) : ℕ := 2 * n

theorem twice_pos (n : ℕ) (h : 0 < n) : 0 < twice n := by
  unfold twice
  omega

theorem succ_pos' (n : ℕ) : 0 < Nat.succ n := by
  exact Nat.succ_pos n

end Defs
