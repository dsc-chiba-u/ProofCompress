import Mathlib

namespace Controlled

theorem sum_range_two_mul_add_one (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem prime_one_hundred_one : Nat.Prime 101 := by norm_num

theorem seven_dvd_eight_pow_sub_one (n : ℕ) : 7 ∣ 8 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have pos : 0 < 8 ^ n := by positivity
    rw [pow_succ]
    generalize 8 ^ n = m at *
    omega

theorem sq_add_four_ge (x : ℝ) : 4 * x ≤ x ^ 2 + 4 := by
  nlinarith [sq_nonneg (x - 2)]

theorem one_add_two_mul_le_three_pow (n : ℕ) : 1 + 2 * n ≤ 3 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

theorem even_mul_succ_self (n : ℕ) : Even (n * (n + 1)) := by
  rcases Nat.even_or_odd n with h | h
  · exact h.mul_right _
  · exact (Odd.add_one h).mul_left _

theorem sum_range_six_mul_add_three (n : ℕ) : ∑ i ∈ Finset.range n, (6 * i + 3) = 3 * n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem twelve_dvd_thirteen_pow_sub_one (n : ℕ) : 12 ∣ 13 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : 0 < 13 ^ n := by positivity
    rw [pow_succ]
    generalize 13 ^ n = x at *
    omega

theorem sq_add_nine_ge (x : ℝ) : 6 * x ≤ x ^ 2 + 9 := by
  nlinarith [sq_nonneg (x - 3)]

theorem gcd_twelve_eighteen : Nat.gcd 12 18 = 6 := by
  decide

theorem one_add_three_mul_le_four_pow (n : ℕ) : 1 + 3 * n ≤ 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 4 ^ (n+1) = 4 * 4 ^ n := by ring
    rw [h]
    nlinarith [ih, Nat.zero_le n]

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
  | succ n ih =>
    have hpos : 1 ≤ 5 ^ n := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]
    obtain ⟨k, hk⟩ := ih
    exact ⟨5 * k + 1, by omega⟩

theorem sq_add_twenty_five_ge (x : ℝ) : 10 * x ≤ x ^ 2 + 25 := by
  nlinarith [sq_nonneg (x - 5)]

theorem sum_range_id_mul_two (n : ℕ) : (∑ i ∈ Finset.range (n + 1), i) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem one_add_five_mul_le_six_pow (n : ℕ) : 1 + 5 * n ≤ 6 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    omega

theorem three_dvd_cube_sub_self (n : ℤ) : 3 ∣ n ^ 3 - n := by
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h
  · obtain ⟨k, hk⟩ : ∃ k, n = 3*k := ⟨n/3, by omega⟩
    subst hk
    exact ⟨9*k^3 - k, by ring⟩
  · obtain ⟨k, hk⟩ : ∃ k, n = 3*k+1 := ⟨n/3, by omega⟩
    subst hk
    exact ⟨9*k^3 + 9*k^2 + 2*k, by ring⟩
  · obtain ⟨k, hk⟩ : ∃ k, n = 3*k+2 := ⟨n/3, by omega⟩
    subst hk
    exact ⟨9*k^3 + 18*k^2 + 11*k + 2, by ring⟩

end Controlled
