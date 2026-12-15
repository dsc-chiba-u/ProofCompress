import Mathlib

namespace GoldF1

def powSum (r n : ℕ) : ℕ := ∑ i ∈ Finset.range n, r ^ i

theorem powSum_mul_add_one (r n : ℕ) : powSum (r + 1) n * r + 1 = (r + 1) ^ n := by
  unfold powSum
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, pow_succ]
    linarith

theorem pow_two_sum (n : ℕ) : (∑ i ∈ Finset.range n, 2 ^ i) + 1 = 2 ^ n := by
  simpa [powSum] using powSum_mul_add_one 1 n

theorem pow_three_sum (n : ℕ) : (∑ i ∈ Finset.range n, 3 ^ i) * 2 + 1 = 3 ^ n := by
  simpa [powSum] using powSum_mul_add_one 2 n

theorem pow_five_sum (n : ℕ) : (∑ i ∈ Finset.range n, 5 ^ i) * 4 + 1 = 5 ^ n := by
  simpa [powSum] using powSum_mul_add_one 4 n

end GoldF1
