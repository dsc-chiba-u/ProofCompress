import Mathlib

namespace Controlled

theorem sum_range_two_mul_add_one (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> ring

theorem prime_one_hundred_one : Nat.Prime 101 := by norm_num

theorem seven_dvd_eight_pow_sub_one (n : ℕ) : 7 ∣ 8 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n =>
    have : 0 < 8 ^ n := by positivity
    rw [pow_succ]
    omega

theorem sq_add_four_ge (x : ℝ) : 4 * x ≤ x ^ 2 + 4 := by
  nlinarith [sq_nonneg (x - 2)]

theorem one_add_two_mul_le_three_pow (n : ℕ) : 1 + 2 * n ≤ 3 ^ n := by
  induction n <;> simp [pow_succ] <;> omega

theorem even_mul_succ_self (n : ℕ) : Even (n * (n + 1)) := by
  cases Nat.even_or_odd n <;> solve_by_elim [Even.mul_right, Even.mul_left, Odd.add_one]

theorem sum_range_six_mul_add_three (n : ℕ) : ∑ i ∈ Finset.range n, (6 * i + 3) = 3 * n ^ 2 := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> ring

theorem twelve_dvd_thirteen_pow_sub_one (n : ℕ) : 12 ∣ 13 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    generalize 13 ^ n = x at *
    omega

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

theorem four_dvd_five_pow_sub_one (n : ℕ) : 4 ∣ 5 ^ n - 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨k, h⟩ := ih
    have : 0 < 5 ^ n := by positivity
    exact ⟨5 * k + 1, by rw [pow_succ]; omega⟩

theorem sq_add_twenty_five_ge (x : ℝ) : 10 * x ≤ x ^ 2 + 25 := by
  nlinarith [sq_nonneg (x - 5)]

theorem sum_range_id_mul_two (n : ℕ) : (∑ i ∈ Finset.range (n + 1), i) * 2 = n * (n + 1) := by
  induction n <;> rw [Finset.sum_range_succ] <;> first | nlinarith | simp

theorem one_add_five_mul_le_six_pow (n : ℕ) : 1 + 5 * n ≤ 6 ^ n := by induction n <;> simp [pow_succ] <;> omega

theorem three_dvd_cube_sub_self (n : ℤ) : 3 ∣ n ^ 3 - n := by
  obtain ⟨q,r,h,e⟩ : ∃ q r : ℤ, (r = -1 ∨ r = 0 ∨ r = 1) ∧ n = 3*q+r :=
    ⟨(n+1)/3, (n+1)%3-1, by omega, by omega⟩
  refine ⟨q*(n^2+n*r+r^2-1), ?_⟩
  rw [e]
  rcases h with rfl | rfl | rfl <;> ring

end Controlled
