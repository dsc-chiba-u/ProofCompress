import Mathlib

namespace Controlled

theorem sum_range_two_mul_add_one (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> ring

theorem prime_one_hundred_one : Nat.Prime 101 := by norm_num

theorem dvdPows {d x r : ℤ} (h : d ∣ x - r)
    (a b : ℕ) (e : r ^ a = r ^ b) : d ∣ x ^ a - x ^ b := by
  rw [← Int.modEq_iff_dvd] at h ⊢
  exact (h.pow b).symm.trans (e ▸ h.pow a)

lemma dvdSucc (d n : ℕ) : d ∣ (d + 1) ^ n - 1 := by
  rw [← Int.natCast_dvd_natCast]
  push_cast [Nat.succ_le_of_lt (pow_pos d.succ_pos n)]
  simpa using dvdPows (d := d) (x := (d : ℤ) + 1)
    (r := 1) (by simp) n 0 (by simp)

theorem seven_dvd_eight_pow_sub_one (n : ℕ) : 7 ∣ 8 ^ n - 1 := dvdSucc 7 n

theorem sq_add_four_ge (x : ℝ) : 4 * x ≤ x ^ 2 + 4 := by
  nlinarith [sq_nonneg (x - 2)]

theorem one_add_two_mul_le_three_pow (n : ℕ) : 1 + 2 * n ≤ 3 ^ n := by
  induction n <;> simp [pow_succ] <;> omega

theorem even_mul_succ_self (n : ℕ) : Even (n * (n + 1)) := by
  cases Nat.even_or_odd n <;> solve_by_elim [Even.mul_right, Even.mul_left, Odd.add_one]

theorem sum_range_six_mul_add_three (n : ℕ) : ∑ i ∈ Finset.range n, (6 * i + 3) = 3 * n ^ 2 := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> ring

theorem twelve_dvd_thirteen_pow_sub_one (n : ℕ) : 12 ∣ 13 ^ n - 1 := dvdSucc 12 n

theorem sq_add_nine_ge (x : ℝ) : 6 * x ≤ x ^ 2 + 9 := by
  nlinarith [sq_nonneg (x - 3)]

theorem gcd_twelve_eighteen : Nat.gcd 12 18 = 6 := rfl

theorem one_add_three_mul_le_four_pow (n : ℕ) : 1 + 3 * n ≤ 4 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change _ ≤ 4 ^ n * 4
    omega

theorem two_mul_le_sq_add_sq (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg <| a - b]

theorem sum_range_ten_mul_add_five (n : ℕ) : ∑ i ∈ Finset.range n, (10 * i + 5) = 5 * n ^ 2 := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> ring

theorem four_dvd_five_pow_sub_one (n : ℕ) : 4 ∣ 5 ^ n - 1 := dvdSucc 4 n

theorem sq_add_twenty_five_ge (x : ℝ) : 10 * x ≤ x ^ 2 + 25 := by
  nlinarith [sq_nonneg (x - 5)]

theorem sum_range_id_mul_two (n : ℕ) : (∑ i ∈ Finset.range (n + 1), i) * 2 = n * (n + 1) := by
  induction n <;> rw [Finset.sum_range_succ] <;> first | nlinarith | simp

theorem one_add_five_mul_le_six_pow (n : ℕ) : 1 + 5 * n ≤ 6 ^ n := by induction n <;> simp [pow_succ] <;> omega

theorem three_dvd_cube_sub_self (n : ℤ) : 3 ∣ n ^ 3 - n := by
  nth_rw 2 [← pow_one n]
  have h : 3 ∣ n - 1 ∨ 3 ∣ n - 0 ∨ 3 ∣ n - (-1) := by omega
  rcases h with h | h | h <;> exact dvdPows h 3 1 (by decide)

end Controlled
