import Mathlib

namespace Inequalities

theorem two_mul_mul_le_sq_add_sq' (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem add_mul_inv_add_inv_ge_four (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 ≤ (a + b) * (1 / a + 1 / b) := by
  rw [div_add_div _ _ ha.ne' hb.ne', mul_div_assoc', le_div_iff₀ (mul_pos ha hb)]
  nlinarith [two_mul_mul_le_sq_add_sq' a b]

theorem choose_le_two_pow_self (n k : ℕ) : n.choose k ≤ 2 ^ n := Nat.choose_le_two_pow n k

theorem sum_range_sq_le_cube_nat (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [Nat.zero_le n, Nat.zero_le (n^2)]

theorem min_le_avg_and_avg_le_max (a b : ℝ) : min a b ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ max a b := ⟨by linarith [min_le_left a b, min_le_right a b], by linarith [le_max_left a b, le_max_right a b]⟩

theorem add_div_one_add_le_sum_div (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) / (1 + a + b) ≤ a / (1 + a) + b / (1 + b) := by
  rw [add_div]
  exact add_le_add (div_le_div_of_nonneg_left ha (by linarith) (by linarith)) (div_le_div_of_nonneg_left hb (by linarith) (by linarith))

theorem three_mul_pairwise_le_sq_sum (a b c : ℝ) : 3 * (a * b + b * c + c * a) ≤ (a + b + c) ^ 2 := by
  nlinarith [two_mul_mul_le_sq_add_sq' a b, two_mul_mul_le_sq_add_sq' b c, two_mul_mul_le_sq_add_sq' c a]

theorem two_mul_sub_le_sq_div (a b : ℝ) (hb : 0 < b) : 2 * a - b ≤ a ^ 2 / b := by
  rw [le_div_iff₀ hb]
  nlinarith [two_mul_mul_le_sq_add_sq' a b]

theorem abs_chebyshev_three_le_one (x : ℝ) (hx : |x| ≤ 1) : |4 * x ^ 3 - 3 * x| ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  exact abs_le.mpr ⟨by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ x + 1) (sq_nonneg (2*x-1))], by nlinarith [mul_nonneg (sub_nonneg.2 h2) (sq_nonneg (2*x+1))]⟩

theorem two_mul_sum_range_le_sq_nat (n : ℕ) : 2 * ∑ i ∈ Finset.range n, i ≤ n ^ 2 := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> nlinarith

theorem abs_sub_le_max_of_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |a - b| ≤ max a b := by
  rw [abs_le]
  constructor <;> linarith [le_max_left a b, le_max_right a b]

theorem exp_mul_le_exp_add_sub_one (a x : ℝ) : Real.exp a * x ≤ Real.exp (a + x - 1) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x - 1)) (Real.exp_pos a).le
  rwa [sub_add_cancel, ← Real.exp_add, ← add_sub_assoc] at h

theorem exp_one_mul_le_exp (x : ℝ) : Real.exp 1 * x ≤ Real.exp x := by simpa using exp_mul_le_exp_add_sub_one 1 x

theorem two_mul_sum_le_sum_sq_add_three (a b c : ℝ) : 2 * (a + b + c) ≤ a ^ 2 + b ^ 2 + c ^ 2 + 3 := by
  nlinarith [two_mul_mul_le_sq_add_sq' a 1, two_mul_mul_le_sq_add_sq' b 1, two_mul_mul_le_sq_add_sq' c 1]

theorem sq_div_two_le_sum_range_succ (n : ℕ) : (n : ℝ) ^ 2 / 2 ≤ ∑ i ∈ Finset.range n, ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [ih]

theorem fib_lt_two_pow (n : ℕ) : Nat.fib n < 2 ^ n := by
  refine Nat.twoStepInduction (by simp) (by simp) (fun n h1 h2 => ?_) n
  rw [Nat.fib_add_two, pow_succ, pow_succ]
  rw [pow_succ] at h2
  omega

theorem sum_inv_succ_le_card (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ≤ (n : ℝ) := by
  simpa using Finset.sum_le_card_nsmul (Finset.range n) (fun i : ℕ => (1:ℝ)/((i:ℝ)+1)) 1 fun i _ => by
    rw [div_le_one (by positivity)]; simp

theorem two_pow_le_central_binom (n : ℕ) : 2 ^ n ≤ Nat.choose (2 * n) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [← Nat.centralBinom_eq_two_mul_choose] at *
    have h := Nat.succ_mul_centralBinom_succ n
    rw [pow_succ]
    nlinarith [Nat.zero_le n, ih]

theorem quarter_le_sin_pow_six_add_cos_pow_six (x : ℝ) : 1 / 4 ≤ Real.sin x ^ 6 + Real.cos x ^ 6 := by
  rw [show Real.cos x ^ 6 = (1 - Real.sin x ^ 2) ^ 3 by rw [← Real.sin_sq_add_cos_sq x]; ring]
  nlinarith [sq_nonneg (Real.sin x ^ 2 - 1 / 2)]

theorem pairwise_sum_le_third_of_sum_one (a b c : ℝ) (h : a + b + c = 1) : a * b + b * c + c * a ≤ 1 / 3 := by nlinarith [two_mul_mul_le_sq_add_sq' a b, two_mul_mul_le_sq_add_sq' b c, two_mul_mul_le_sq_add_sq' c a]

theorem abs_sqrt_sub_sqrt_le_sqrt_abs_sub (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  apply Real.abs_le_sqrt
  have := Real.sq_sqrt ha
  have := Real.sq_sqrt hb
  rcases le_total (Real.sqrt a) (Real.sqrt b) with h | h <;>
    nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, le_abs_self (a - b), neg_abs_le (a - b)]

theorem sum_range_succ_le_sq_nat (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) ≤ n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith

theorem two_mul_factorial_le_factorial_succ (n : ℕ) (hn : 1 ≤ n) : 2 * n.factorial ≤ (n + 1).factorial := Nat.mul_le_mul_right _ (by omega)

theorem succ_sq_le_two_mul_sq (n : ℕ) (hn : 3 ≤ n) : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith

theorem eight_le_prod_one_add_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 8 ≤ (1 + a / b) * (1 + b / c) * (1 + c / a) := by
  rw [show (1 + a / b) * (1 + b / c) * (1 + c / a) = (b+a)*(c+b)*(a+c)/(a*b*c) by field_simp <;> ring, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg ha.le (sq_nonneg (b-c)), mul_nonneg hb.le (sq_nonneg (c-a)), mul_nonneg hc.le (sq_nonneg (a-b))]

theorem abs_mul_sub_mul_le (x y a b : ℝ) : |x * y - a * b| ≤ |x| * |y - b| + |b| * |x - a| := by
  rw [← abs_mul, ← abs_mul, show x * y - a * b = x * (y - b) + b * (x - a) by ring]
  exact abs_add_le _ _

theorem exp_neg_le_inv_one_add (x : ℝ) (hx : -1 < x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp x])

theorem mul_div_sq_add_sq_le_half (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a * b / (a ^ 2 + b ^ 2) ≤ 1 / 2 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [two_mul_mul_le_sq_add_sq' a b]

theorem sum_range_pow_le_pow_succ_nat (n k : ℕ) : ∑ i ∈ Finset.range n, i ^ k ≤ n ^ (k + 1) := (Finset.sum_le_card_nsmul _ _ _ fun i hi => Nat.pow_le_pow_left (Finset.mem_range.mp hi).le k).trans_eq (by rw [Finset.card_range, smul_eq_mul, pow_succ, mul_comm])

theorem mul_exp_neg_le_exp_neg_one (x : ℝ) : x * Real.exp (-x) ≤ Real.exp (-1) := by simpa [mul_comm] using exp_mul_le_exp_add_sub_one (-x) x

theorem sqrt_six_bounds : 12 / 5 < Real.sqrt 6 ∧ Real.sqrt 6 < 5 / 2 := by
  constructor <;> nlinarith [Real.sqrt_nonneg 6, Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)]

end Inequalities
