import Mathlib

namespace Controlled

theorem sum_range_lin_general (n b : ℕ) : ∑ i ∈ Finset.range n, (2 * b * i + b) = b * n ^ 2 := by
  induction n <;> simp_all [Finset.sum_range_succ]; ring

theorem sum_range_two_mul_add_one (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by simpa using sum_range_lin_general n 1

theorem prime_one_hundred_one : Nat.Prime 101 := by norm_num

theorem dvd_succ_pow_sub_one_gen (k n : ℕ) : k ∣ (k + 1) ^ n - 1 := by
  simpa using Nat.sub_dvd_pow_sub_pow (k + 1) 1 n

theorem seven_dvd_eight_pow_sub_one (n : ℕ) : 7 ∣ 8 ^ n - 1 := by simpa using dvd_succ_pow_sub_one_gen 7 n

theorem G {c d x : ℝ} (h : c ^ 2 ≤ 4 * d := by norm_num) : c * x ≤ x ^ 2 + d := by
  nlinarith [sq_nonneg (x + x - c)]

theorem sq_add_four_ge (x : ℝ) : 4 * x ≤ x ^ 2 + 4 := G

theorem one_add_mul_le_succ_pow (m n : ℕ) : 1 + m * n ≤ (m + 1) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ]; nlinarith [Nat.mul_le_mul_right m ih, Nat.zero_le (m * k)]

theorem one_add_two_mul_le_three_pow (n : ℕ) : 1 + 2 * n ≤ 3 ^ n := one_add_mul_le_succ_pow 2 n

theorem even_mul_succ_self (n : ℕ) : Even (n * (n + 1)) := Nat.even_mul_succ_self n

theorem sum_range_six_mul_add_three (n : ℕ) : ∑ i ∈ Finset.range n, (6 * i + 3) = 3 * n ^ 2 := sum_range_lin_general n 3

theorem twelve_dvd_thirteen_pow_sub_one (n : ℕ) : 12 ∣ 13 ^ n - 1 := by simpa using dvd_succ_pow_sub_one_gen 12 n

theorem sq_add_nine_ge (x : ℝ) : 6 * x ≤ x ^ 2 + 9 := G

theorem gcd_twelve_eighteen : Nat.gcd 12 18 = 6 := rfl

theorem one_add_three_mul_le_four_pow (n : ℕ) : 1 + 3 * n ≤ 4 ^ n := one_add_mul_le_succ_pow 3 n

theorem two_mul_le_sq_add_sq (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := two_mul_le_add_sq a b

theorem sum_range_ten_mul_add_five (n : ℕ) : ∑ i ∈ Finset.range n, (10 * i + 5) = 5 * n ^ 2 := sum_range_lin_general n 5

theorem four_dvd_five_pow_sub_one (n : ℕ) : 4 ∣ 5 ^ n - 1 := by simpa using dvd_succ_pow_sub_one_gen 4 n

theorem sq_add_twenty_five_ge (x : ℝ) : 10 * x ≤ x ^ 2 + 25 := G

theorem sum_range_id_mul_two (n : ℕ) : (∑ i ∈ Finset.range (n + 1), i) * 2 = n * (n + 1) := by
  rw [Finset.sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]

theorem one_add_five_mul_le_six_pow (n : ℕ) : 1 + 5 * n ≤ 6 ^ n := one_add_mul_le_succ_pow 5 n

theorem three_dvd_cube_sub_self (n : ℤ) : 3 ∣ n ^ 3 - n := by
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ (3:ℕ) - n) 3).mp (by push_cast; exact (by decide : ∀ x : ZMod 3, x ^ 3 - x = 0) _)

theorem sq_add_sixteen_ge (x : ℝ) : 8 * x ≤ x ^ 2 + 16 := G

theorem ten_dvd_eleven_pow_sub_one (n : ℕ) : 10 ∣ 11 ^ n - 1 := by simpa using dvd_succ_pow_sub_one_gen 10 n

theorem sum_range_twelve_mul_add_six (n : ℕ) : ∑ i ∈ Finset.range n, (12 * i + 6) = 6 * n ^ 2 := sum_range_lin_general n 6

theorem five_dvd_six_pow_sub_one (n : ℕ) : 5 ∣ 6 ^ n - 1 := dvd_succ_pow_sub_one_gen 5 n

theorem sq_add_forty_nine_ge (x : ℝ) : 14 * x ≤ x ^ 2 + 49 := G

theorem one_add_six_mul_le_seven_pow (n : ℕ) : 1 + 6 * n ≤ 7 ^ n := one_add_mul_le_succ_pow 6 n

theorem one_add_seven_mul_le_eight_pow (n : ℕ) : 1 + 7 * n ≤ 8 ^ n := one_add_mul_le_succ_pow 7 n

theorem sum_range_four_mul_add_two (n : ℕ) : ∑ i ∈ Finset.range n, (4 * i + 2) = 2 * n ^ 2 := by simpa using sum_range_lin_general n 2

theorem nine_dvd_ten_pow_sub_one (n : ℕ) : 9 ∣ 10 ^ n - 1 := dvd_succ_pow_sub_one_gen 9 n

theorem sq_add_thirty_six_ge (x : ℝ) : 12 * x ≤ x ^ 2 + 36 := G

theorem sum_range_eight_mul_add_four (n : ℕ) : ∑ i ∈ Finset.range n, (8 * i + 4) = 4 * n ^ 2 := by simpa using sum_range_lin_general n 4

theorem one_add_four_mul_le_five_pow (n : ℕ) : 1 + 4 * n ≤ 5 ^ n := one_add_mul_le_succ_pow 4 n

theorem sum_range_eighteen_mul_add_nine (n : ℕ) : ∑ i ∈ Finset.range n, (18 * i + 9) = 9 * n ^ 2 := by simpa using sum_range_lin_general n 9

theorem one_add_one_mul_le_two_pow (n : ℕ) : 1 + 1 * n ≤ 2 ^ n := one_add_mul_le_succ_pow 1 n

theorem six_dvd_seven_pow_sub_one (n : ℕ) : 6 ∣ 7 ^ n - 1 := dvd_succ_pow_sub_one_gen 6 n

theorem sq_add_one_ge (x : ℝ) : 2 * x ≤ x ^ 2 + 1 := G

theorem sum_range_sixteen_mul_add_eight (n : ℕ) : ∑ i ∈ Finset.range n, (16 * i + 8) = 8 * n ^ 2 := by simpa using sum_range_lin_general n 8

theorem sq_add_eighty_one_ge (x : ℝ) : 18 * x ≤ x ^ 2 + 81 := G

theorem sum_range_twenty_four_mul_add_twelve (n : ℕ) : ∑ i ∈ Finset.range n, (24 * i + 12) = 12 * n ^ 2 := by simpa using sum_range_lin_general n 12

theorem one_add_ten_mul_le_eleven_pow (n : ℕ) : 1 + 10 * n ≤ 11 ^ n := one_add_mul_le_succ_pow 10 n

theorem one_add_twelve_mul_le_thirteen_pow (n : ℕ) : 1 + 12 * n ≤ 13 ^ n := one_add_mul_le_succ_pow 12 n

theorem sum_range_twenty_mul_add_ten (n : ℕ) : ∑ i ∈ Finset.range n, (20 * i + 10) = 10 * n ^ 2 := by simpa using sum_range_lin_general n 10

theorem thirteen_dvd_fourteen_pow_sub_one (n : ℕ) : 13 ∣ 14 ^ n - 1 := dvd_succ_pow_sub_one_gen 13 n

theorem sq_add_one_hundred_ge (x : ℝ) : 20 * x ≤ x ^ 2 + 100 := G

theorem fourteen_dvd_fifteen_pow_sub_one (n : ℕ) : 14 ∣ 15 ^ n - 1 := dvd_succ_pow_sub_one_gen 14 n

theorem one_add_eight_mul_le_nine_pow (n : ℕ) : 1 + 8 * n ≤ 9 ^ n := one_add_mul_le_succ_pow 8 n

theorem eight_dvd_nine_pow_sub_one (n : ℕ) : 8 ∣ 9 ^ n - 1 := dvd_succ_pow_sub_one_gen 8 n

theorem one_add_nine_mul_le_ten_pow (n : ℕ) : 1 + 9 * n ≤ 10 ^ n := one_add_mul_le_succ_pow 9 n

theorem sum_range_fourteen_mul_add_seven (n : ℕ) : ∑ i ∈ Finset.range n, (14 * i + 7) = 7 * n ^ 2 := by simpa using sum_range_lin_general n 7

theorem sq_add_sixty_four_ge (x : ℝ) : 16 * x ≤ x ^ 2 + 64 := G

theorem sum_range_twenty_two_mul_add_eleven (n : ℕ) : ∑ i ∈ Finset.range n, (22 * i + 11) = 11 * n ^ 2 := by simpa using sum_range_lin_general n 11

theorem fifteen_dvd_sixteen_pow_sub_one (n : ℕ) : 15 ∣ 16 ^ n - 1 := dvd_succ_pow_sub_one_gen 15 n

theorem sq_add_one_hundred_forty_four_ge (x : ℝ) : 24 * x ≤ x ^ 2 + 144 := G

theorem one_add_eleven_mul_le_twelve_pow (n : ℕ) : 1 + 11 * n ≤ 12 ^ n := one_add_mul_le_succ_pow 11 n

theorem eleven_dvd_twelve_pow_sub_one (n : ℕ) : 11 ∣ 12 ^ n - 1 := dvd_succ_pow_sub_one_gen 11 n

theorem sq_add_one_hundred_twenty_one_ge (x : ℝ) : 22 * x ≤ x ^ 2 + 121 := G

end Controlled
