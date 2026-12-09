import Mathlib

namespace Controlled

theorem sum_range_two_mul_add_one (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem prime_one_hundred_one : Nat.Prime 101 := by norm_num

theorem dvd_succ_pow_sub_one (d n : ℕ) : d ∣ (d + 1) ^ n - 1 := by
  have h : ∃ k, (d + 1) ^ n = d * k + 1 := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k * (d + 1) + 1, by rw [pow_succ, hk]; ring⟩
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by simp [hk]⟩

theorem seven_dvd_eight_pow_sub_one (n : ℕ) : 7 ∣ 8 ^ n - 1 := dvd_succ_pow_sub_one 7 n

theorem sq_add_four_ge (x : ℝ) : 4 * x ≤ x ^ 2 + 4 := by
  nlinarith [sq_nonneg (x - 2)]

theorem one_add_mul_le_succ_pow (d n : ℕ) : 1 + d * n ≤ (d + 1) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    nlinarith [Nat.mul_le_mul_right (d + 1) ih, Nat.zero_le (d * d * k)]

theorem one_add_two_mul_le_three_pow (n : ℕ) : 1 + 2 * n ≤ 3 ^ n := one_add_mul_le_succ_pow 2 n

theorem prime_dvd_int_pow_sub_self (p : ℕ) (hp : p.Prime) (x : ℤ) :
    (p : ℤ) ∣ x ^ p - x := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow,
    ZMod.pow_card, sub_self]

theorem even_mul_succ_self (n : ℕ) : Even (n * (n + 1)) := by
  rw [even_iff_two_dvd]
  have h := prime_dvd_int_pow_sub_self 2 (by decide) (-(n : ℤ))
  rw [show (-(n : ℤ)) ^ 2 - (-(n : ℤ)) = (n : ℤ) * ((n : ℤ) + 1) by ring] at h
  exact_mod_cast h

theorem sum_range_six_mul_add_three (n : ℕ) : ∑ i ∈ Finset.range n, (6 * i + 3) = 3 * n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem twelve_dvd_thirteen_pow_sub_one (n : ℕ) : 12 ∣ 13 ^ n - 1 := dvd_succ_pow_sub_one 12 n

theorem sq_add_nine_ge (x : ℝ) : 6 * x ≤ x ^ 2 + 9 := by
  nlinarith [sq_nonneg (x - 3)]

theorem gcd_twelve_eighteen : Nat.gcd 12 18 = 6 := by
  decide

theorem one_add_three_mul_le_four_pow (n : ℕ) : 1 + 3 * n ≤ 4 ^ n := one_add_mul_le_succ_pow 3 n

theorem two_mul_le_sq_add_sq (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem sum_range_ten_mul_add_five (n : ℕ) : ∑ i ∈ Finset.range n, (10 * i + 5) = 5 * n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem four_dvd_five_pow_sub_one (n : ℕ) : 4 ∣ 5 ^ n - 1 := dvd_succ_pow_sub_one 4 n

theorem sq_add_twenty_five_ge (x : ℝ) : 10 * x ≤ x ^ 2 + 25 := by
  nlinarith [sq_nonneg (x - 5)]

theorem sum_range_id_mul_two (n : ℕ) : (∑ i ∈ Finset.range (n + 1), i) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem one_add_five_mul_le_six_pow (n : ℕ) : 1 + 5 * n ≤ 6 ^ n := one_add_mul_le_succ_pow 5 n

theorem three_dvd_cube_sub_self (n : ℤ) : 3 ∣ n ^ 3 - n := prime_dvd_int_pow_sub_self 3 (by decide) n

end Controlled
