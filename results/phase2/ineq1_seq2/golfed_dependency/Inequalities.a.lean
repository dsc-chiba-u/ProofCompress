import Mathlib

namespace Inequalities

theorem amgm2 (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := two_mul_le_add_sq x y

theorem two_mul_sub_le_sq_div (a b : ℝ) (hb : 0 < b) : 2 * a - b ≤ a ^ 2 / b := by
  rw [le_div_iff₀ hb]
  nlinarith [amgm2 a b]

theorem sum_inv_succ_le_card (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ≤ (n : ℝ) := by
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  rw [div_le_one (by positivity)]
  simp

theorem mul_div_sq_add_sq_le_half (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a * b / (a ^ 2 + b ^ 2) ≤ 1 / 2 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a - b)]

theorem sqrt_six_bounds : 12 / 5 < Real.sqrt 6 ∧ Real.sqrt 6 < 5 / 2 := by
  constructor <;> nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num), Real.sqrt_nonneg 6]

theorem two_mul_factorial_le_factorial_succ (n : ℕ) (hn : 1 ≤ n) : 2 * n.factorial ≤ (n + 1).factorial := Nat.mul_le_mul_right _ (by omega)

theorem sq_lt_two_pow_of_five_le (n : ℕ) (hn : 5 ≤ n) : n ^ 2 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith [Nat.mul_le_mul_right n hn, ih]

theorem sum_range_pow_le_pow_succ_nat (n k : ℕ) : ∑ i ∈ Finset.range n, i ^ k ≤ n ^ (k + 1) := by
  calc _ ≤ (Finset.range n).card • n ^ k := Finset.sum_le_card_nsmul _ _ _ fun i hi => Nat.pow_le_pow_left (Finset.mem_range.mp hi).le k
    _ = _ := by rw [Finset.card_range, smul_eq_mul, pow_succ']

theorem succ_sq_le_two_mul_sq (n : ℕ) (hn : 3 ≤ n) : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith

theorem mul_sin_add_mul_cos_le_sqrt (a b x : ℝ) : a * Real.sin x + b * Real.cos x ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (a * Real.cos x - b * Real.sin x), Real.sin_sq_add_cos_sq x, sq_nonneg a, sq_nonneg b]

theorem add_div_one_add_le_sum_div (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) / (1 + a + b) ≤ a / (1 + a) + b / (1 + b) := by
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg ha hb) ha, mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg ha hb]

theorem min_le_avg_and_avg_le_max (a b : ℝ) : min a b ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ max a b := by constructor <;> linarith [min_le_left a b, min_le_right a b, le_max_left a b, le_max_right a b]

theorem sum_range_sq_le_cube_nat (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := sum_range_pow_le_pow_succ_nat n 2

theorem two_mul_sum_le_sum_sq_add_three (a b c : ℝ) : 2 * (a + b + c) ≤ a ^ 2 + b ^ 2 + c ^ 2 + 3 := by
  nlinarith [amgm2 a 1, amgm2 b 1, amgm2 c 1]

theorem abs_sqrt_sub_sqrt_le_sqrt_abs_sub (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  have hs := Real.sq_sqrt ha
  have ht := Real.sq_sqrt hb
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  rcases le_total a b with h | h <;> have := Real.sqrt_le_sqrt h <;> obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := abs_cases (a - b) <;> nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]

theorem abs_mul_sub_mul_le (x y a b : ℝ) : |x * y - a * b| ≤ |x| * |y - b| + |b| * |x - a| := by
  rw [← abs_mul, ← abs_mul, show x * y - a * b = x * (y - b) + b * (x - a) by ring]
  exact abs_add_le _ _

theorem choose_le_two_pow_self (n k : ℕ) : n.choose k ≤ 2 ^ n := Nat.choose_le_two_pow n k

theorem eight_le_prod_one_add_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 8 ≤ (1 + a / b) * (1 + b / c) * (1 + c / a) := by
  rw [show (1 + a / b) * (1 + b / c) * (1 + c / a) = (a+b)*(b+c)*(c+a)/(a*b*c) by field_simp <;> ring, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg ha.le (sq_nonneg (b-c)), mul_nonneg hb.le (sq_nonneg (c-a)), mul_nonneg hc.le (sq_nonneg (a-b))]

theorem two_pow_pred_le_factorial (n : ℕ) (hn : 1 ≤ n) : 2 ^ (n - 1) ≤ n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have e : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
    rw [Nat.add_sub_cancel, e]
    exact (Nat.mul_le_mul_left 2 ih).trans (two_mul_factorial_le_factorial_succ n hn)

theorem mul_exp_neg_le_exp_neg_one (x : ℝ) : x * Real.exp (-x) ≤ Real.exp (-1) := by
  have := Real.add_one_le_exp (x - 1)
  rw [show Real.exp (-1) = Real.exp (x - 1) * Real.exp (-x) by rw [← Real.exp_add]; ring_nf]
  gcongr
  linarith

theorem exp_neg_le_inv_one_add (x : ℝ) (hx : -1 < x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])

theorem abs_chebyshev_three_le_one (x : ℝ) (hx : |x| ≤ 1) : |4 * x ^ 3 - 3 * x| ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (2 * x - 1)), mul_nonneg (sub_nonneg.2 h2) (sq_nonneg (2 * x + 1))]

theorem two_pow_le_central_binom (n : ℕ) : 2 ^ n ≤ Nat.choose (2 * n) n := by
  rw [← Nat.centralBinom_eq_two_mul_choose]
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    by_contra hlt
    push_neg at hlt
    have h1 := (Nat.mul_lt_mul_left (Nat.succ_pos n)).mpr hlt
    have h2 := Nat.mul_le_mul_left (2 * (2 * n + 1)) ih
    rw [pow_succ] at h1
    nlinarith [Nat.zero_le (n * 2 ^ n)]

theorem quarter_le_sin_pow_six_add_cos_pow_six (x : ℝ) : 1 / 4 ≤ Real.sin x ^ 6 + Real.cos x ^ 6 := by
  nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x ^ 2 - Real.cos x ^ 2), sq_nonneg (Real.sin x ^ 2 + Real.cos x ^ 2)]

theorem add_mul_inv_add_inv_ge_four (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 ≤ (a + b) * (1 / a + 1 / b) := by
  rw [div_add_div _ _ ha.ne' hb.ne', mul_div_assoc', le_div_iff₀ (by positivity)]
  nlinarith [amgm2 a b]

theorem abs_sub_le_max_of_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |a - b| ≤ max a b := by
  rw [abs_le]
  constructor <;> linarith [le_max_left a b, le_max_right a b]

theorem three_mul_pairwise_le_sq_sum (a b c : ℝ) : 3 * (a * b + b * c + c * a) ≤ (a + b + c) ^ 2 := by
  nlinarith [amgm2 a b, amgm2 b c, amgm2 c a]

theorem fib_lt_two_pow (n : ℕ) : Nat.fib n < 2 ^ n := by
  have key : ∀ n, Nat.fib n < 2 ^ n ∧ Nat.fib (n + 1) < 2 ^ (n + 1) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := @Nat.fib_le_fib_succ n
      exact ⟨ih.2, by rw [Nat.fib_add_two, pow_succ]; omega⟩
  exact (key n).1

theorem two_mul_sum_range_le_sq_nat (n : ℕ) : 2 * ∑ i ∈ Finset.range n, i ≤ n ^ 2 := by
  rw [mul_comm, Finset.sum_range_id_mul_two, sq]
  gcongr
  omega

theorem sq_div_two_le_sum_range_succ (n : ℕ) : (n : ℝ) ^ 2 / 2 ≤ ∑ i ∈ Finset.range n, ((i : ℝ) + 1) := by
  induction n <;> simp [Finset.sum_range_succ] <;> nlinarith

theorem pairwise_sum_le_third_of_sum_one (a b c : ℝ) (h : a + b + c = 1) : a * b + b * c + c * a ≤ 1 / 3 := by linarith [h ▸ three_mul_pairwise_le_sq_sum a b c]

theorem exp_one_mul_le_exp (x : ℝ) : Real.exp 1 * x ≤ Real.exp x := by
  have h := Real.add_one_le_exp (x - 1)
  have e : Real.exp x = Real.exp 1 * Real.exp (x - 1) := by rw [← Real.exp_add]; ring_nf
  nlinarith [Real.exp_pos 1]

theorem sum_range_succ_le_sq_nat (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) ≤ n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith

end Inequalities
