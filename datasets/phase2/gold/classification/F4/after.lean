import Mathlib

namespace GoldF4

def sumPow (k n : ℕ) : ℕ := ∑ i ∈ Finset.range (n + 1), i ^ k

theorem sumPow_le (k n : ℕ) : sumPow k n ≤ (n + 1) * n ^ k := by
  unfold sumPow
  calc ∑ i ∈ Finset.range (n + 1), i ^ k ≤ ∑ _i ∈ Finset.range (n + 1), n ^ k :=
        Finset.sum_le_sum (fun i hi =>
          Nat.pow_le_pow_left (by rw [Finset.mem_range] at hi; omega) k)
    _ = (n + 1) * n ^ k := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem sum_sq_le (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i ^ 2 ≤ (n + 1) * n ^ 2 := by
  exact sumPow_le 2 n

theorem sum_cube_le (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i ^ 3 ≤ (n + 1) * n ^ 3 := by
  exact sumPow_le 3 n

theorem sum_fifth_le (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i ^ 5 ≤ (n + 1) * n ^ 5 := by
  exact sumPow_le 5 n

end GoldF4
