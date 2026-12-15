import Mathlib

namespace GoldF4

theorem sum_sq_le (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i ^ 2 ≤ (n + 1) * n ^ 2 := by
  calc ∑ i ∈ Finset.range (n + 1), i ^ 2 ≤ ∑ _i ∈ Finset.range (n + 1), n ^ 2 :=
        Finset.sum_le_sum (fun i hi =>
          Nat.pow_le_pow_left (by rw [Finset.mem_range] at hi; omega) 2)
    _ = (n + 1) * n ^ 2 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem sum_cube_le (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i ^ 3 ≤ (n + 1) * n ^ 3 := by
  calc ∑ i ∈ Finset.range (n + 1), i ^ 3 ≤ ∑ _i ∈ Finset.range (n + 1), n ^ 3 :=
        Finset.sum_le_sum (fun i hi =>
          Nat.pow_le_pow_left (by rw [Finset.mem_range] at hi; omega) 3)
    _ = (n + 1) * n ^ 3 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem sum_fifth_le (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i ^ 5 ≤ (n + 1) * n ^ 5 := by
  calc ∑ i ∈ Finset.range (n + 1), i ^ 5 ≤ ∑ _i ∈ Finset.range (n + 1), n ^ 5 :=
        Finset.sum_le_sum (fun i hi =>
          Nat.pow_le_pow_left (by rw [Finset.mem_range] at hi; omega) 5)
    _ = (n + 1) * n ^ 5 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

end GoldF4
