import Mathlib

namespace Controlled

theorem sum_range_two_mul_add_one (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem prime_one_hundred_one : Nat.Prime 101 := by
  norm_num

theorem seven_dvd_eight_pow_sub_one (n : ℕ) : 7 ∣ 8 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 8^k := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]
    obtain ⟨m, hm⟩ := ih
    generalize 8^k = t at *
    omega

theorem sq_add_four_ge (x : ℝ) : 4 * x ≤ x ^ 2 + 4 := by
  nlinarith [sq_nonneg (x - 2)]

theorem one_add_two_mul_le_three_pow (n : ℕ) : 1 + 2 * n ≤ 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    omega

theorem even_mul_succ_self (n : ℕ) : Even (n * (n + 1)) := by
  rcases Nat.even_or_odd n with h | h
  · exact h.mul_right _
  · have h2 : Even (n + 1) := by
      rcases h with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
    exact h2.mul_left _

theorem sum_range_six_mul_add_three (n : ℕ) : ∑ i ∈ Finset.range n, (6 * i + 3) = 3 * n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem twelve_dvd_thirteen_pow_sub_one (n : ℕ) : 12 ∣ 13 ^ n - 1 := by
  have h : 13 ^ n % 12 = 1 := by
    rw [Nat.pow_mod]
    simp
  have pos : 0 < 13 ^ n := by positivity
  generalize 13 ^ n = m at h pos ⊢
  omega

theorem sq_add_nine_ge (x : ℝ) : 6 * x ≤ x ^ 2 + 9 := by
  nlinarith [sq_nonneg (x - 3)]

theorem gcd_twelve_eighteen : Nat.gcd 12 18 = 6 := by
  norm_num

theorem one_add_three_mul_le_four_pow (n : ℕ) : 1 + 3 * n ≤ 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    omega

theorem two_mul_le_sq_add_sq (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem sum_range_ten_mul_add_five (n : ℕ) : ∑ i ∈ Finset.range n, (10 * i + 5) = 5 * n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem four_dvd_five_pow_sub_one (n : ℕ) : 4 ∣ 5 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    have hpos : 1 ≤ 5 ^ k := Nat.one_le_pow _ _ (by norm_num)
    have h5 : 5 ^ k = 4 * c + 1 := by omega
    rw [pow_succ, h5]
    exact ⟨5 * c + 1, by omega⟩

theorem sq_add_twenty_five_ge (x : ℝ) : 10 * x ≤ x ^ 2 + 25 := by
  nlinarith [sq_nonneg (x - 5)]

theorem sum_range_id_mul_two (n : ℕ) : (∑ i ∈ Finset.range (n + 1), i) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    ring

theorem one_add_five_mul_le_six_pow (n : ℕ) : 1 + 5 * n ≤ 6 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    omega

theorem three_dvd_cube_sub_self (n : ℤ) : 3 ∣ n ^ 3 - n := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  apply Int.dvd_of_emod_eq_zero
  rcases h with h | h | h <;>
    simp [pow_succ, Int.sub_emod, Int.mul_emod, h]

theorem sq_add_sixteen_ge (x : ℝ) : 8 * x ≤ x ^ 2 + 16 := by
  nlinarith [sq_nonneg (x - 4)]

theorem ten_dvd_eleven_pow_sub_one (n : ℕ) : 10 ∣ 11 ^ n - 1 := by
  have h : 11 ^ n % 10 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  omega

theorem sum_range_twelve_mul_add_six (n : ℕ) : ∑ i ∈ Finset.range n, (12 * i + 6) = 6 * n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem five_dvd_six_pow_sub_one (n : ℕ) : 5 ∣ 6 ^ n - 1 := by
  have h : ∀ m : ℕ, 6 ^ m % 5 = 1 := by
    intro m
    induction m with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      omega
  have h1 := h n
  have h2 : 0 < 6 ^ n := by positivity
  omega

theorem sq_add_forty_nine_ge (x : ℝ) : 14 * x ≤ x ^ 2 + 49 := by
  nlinarith [sq_nonneg (x - 7)]

theorem one_add_six_mul_le_seven_pow (n : ℕ) : 1 + 6 * n ≤ 7 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

theorem one_add_seven_mul_le_eight_pow (n : ℕ) : 1 + 7 * n ≤ 8 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

theorem sum_range_four_mul_add_two (n : ℕ) : ∑ i ∈ Finset.range n, (4 * i + 2) = 2 * n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem nine_dvd_ten_pow_sub_one (n : ℕ) : 9 ∣ 10 ^ n - 1 := by
  have h : 10 ^ n % 9 = 1 := by
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      omega
  generalize 10 ^ n = m at h ⊢
  omega

theorem sq_add_thirty_six_ge (x : ℝ) : 12 * x ≤ x ^ 2 + 36 := by
  nlinarith [sq_nonneg (x - 6)]

theorem sum_range_eight_mul_add_four (n : ℕ) : ∑ i ∈ Finset.range n, (8 * i + 4) = 4 * n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem one_add_four_mul_le_five_pow (n : ℕ) : 1 + 4 * n ≤ 5 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

end Controlled
