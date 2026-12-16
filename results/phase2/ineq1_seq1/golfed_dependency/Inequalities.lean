import Mathlib

namespace Inequalities

theorem choose_le_two_pow_self (n k : ℕ) : n.choose k ≤ 2 ^ n := Nat.choose_le_two_pow n k

theorem sq_lt_two_pow_of_five_le (n : ℕ) (hn : 5 ≤ n) : n ^ 2 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith

theorem fib_lt_two_pow (n : ℕ) : Nat.fib n < 2 ^ n := by
  have key : ∀ n : ℕ, Nat.fib n < 2 ^ n ∧ Nat.fib (n + 1) < 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [Nat.fib_add_two, pow_succ 2 (n + 1)]
      have := pow_succ 2 n
      omega
  exact (key n).1

theorem abs_sub_le_max_of_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |a - b| ≤ max a b := by
  rw [abs_le]
  constructor <;> linarith [le_max_left a b, le_max_right a b]

theorem succ_sq_le_two_mul_sq (n : ℕ) (hn : 3 ≤ n) : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith

theorem sum_range_pow_le_pow_succ_nat (n k : ℕ) : ∑ i ∈ Finset.range n, i ^ k ≤ n ^ (k + 1) := (Finset.sum_le_card_nsmul _ _ (n ^ k) fun i hi => Nat.pow_le_pow_left (Finset.mem_range.mp hi).le k).trans (by simp [pow_succ'])

theorem mul_exp_neg_le_exp_neg_one (x : ℝ) : x * Real.exp (-x) ≤ Real.exp (-1) := by
  calc x * Real.exp (-x) ≤ Real.exp (x - 1) * Real.exp (-x) := by
        gcongr; linarith [Real.add_one_le_exp (x - 1)]
    _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf

theorem mul_sin_add_mul_cos_le_sqrt (a b x : ℝ) : a * Real.sin x + b * Real.cos x ≤ Real.sqrt (a ^ 2 + b ^ 2) := (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (a * Real.cos x - b * Real.sin x), Real.sin_sq_add_cos_sq x, sq_nonneg a, sq_nonneg b]))

theorem sum_range_succ_le_sq_nat (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) ≤ n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith

theorem min_le_avg_and_avg_le_max (a b : ℝ) : min a b ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ max a b := ⟨by linarith [min_le_left a b, min_le_right a b], by linarith [le_max_left a b, le_max_right a b]⟩

theorem sqrt_six_bounds : 12 / 5 < Real.sqrt 6 ∧ Real.sqrt 6 < 5 / 2 := by rw [Real.lt_sqrt, Real.sqrt_lt'] <;> norm_num

theorem two_mul_le_sq_add_sq_gen (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

theorem mul_div_sq_add_sq_le_half (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a * b / (a ^ 2 + b ^ 2) ≤ 1 / 2 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [two_mul_le_sq_add_sq_gen a b]

theorem exp_neg_le_inv_one_add (x : ℝ) (hx : -1 < x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  rw [le_div_iff₀ (by linarith), Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos x)]
  linarith [Real.add_one_le_exp x]

theorem abs_sqrt_sub_sqrt_le_sqrt_abs_sub (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  apply Real.abs_le_sqrt
  rcases le_total (Real.sqrt a) (Real.sqrt b) with h | h <;> nlinarith [mul_nonneg (Real.sqrt_nonneg a) (sub_nonneg.2 h), mul_nonneg (Real.sqrt_nonneg b) (sub_nonneg.2 h), le_abs_self (a-b), neg_abs_le (a-b), Real.sq_sqrt ha, Real.sq_sqrt hb]

theorem quarter_le_sin_pow_six_add_cos_pow_six (x : ℝ) : 1 / 4 ≤ Real.sin x ^ 6 + Real.cos x ^ 6 := by
  have hb : Real.cos x ^ 6 = (1 - Real.sin x ^ 2) ^ 3 := by
    rw [← Real.sin_sq_add_cos_sq x]; ring
  rw [hb]
  nlinarith [sq_nonneg (Real.sin x ^ 2 - 1 / 2)]

theorem two_le_div_add_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 2 ≤ x / y + y / x := by
  rw [div_add_div _ _ hy.ne' hx.ne', le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x - y)]

theorem add_mul_inv_add_inv_ge_four (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 ≤ (a + b) * (1 / a + 1 / b) := by
  linarith [two_le_div_add_div ha hb, show (a + b) * (1 / a + 1 / b) = a / b + b / a + 2 by field_simp <;> ring]

theorem add_div_one_add_le_sum_div (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) / (1 + a + b) ≤ a / (1 + a) + b / (1 + b) := by
  rw [add_div]
  exact add_le_add (div_le_div_of_nonneg_left ha (by linarith) (by linarith)) (div_le_div_of_nonneg_left hb (by linarith) (by linarith))

theorem sum_inv_succ_le_card (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ≤ (n : ℝ) := (Finset.sum_le_sum fun i _ => div_le_one_of_le₀ (le_add_of_nonneg_left i.cast_nonneg) (by positivity)).trans (by simp)

theorem exp_one_mul_le_exp (x : ℝ) : Real.exp 1 * x ≤ Real.exp x := by
  rw [show x = 1 + (x - 1) by ring, Real.exp_add]
  nlinarith [Real.add_one_le_exp (x - 1), Real.exp_pos 1]

theorem sum_range_sq_le_cube_nat (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by simpa using sum_range_pow_le_pow_succ_nat n 2

theorem abs_chebyshev_three_le_one (x : ℝ) (hx : |x| ≤ 1) : |4 * x ^ 3 - 3 * x| ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg (neg_le_iff_add_nonneg.mp h1) (sq_nonneg (2 * x - 1)), mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg (2 * x + 1))]

theorem eight_le_prod_one_add_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 8 ≤ (1 + a / b) * (1 + b / c) * (1 + c / a) := by
  linarith [two_le_div_add_div ha hb, two_le_div_add_div hb hc, two_le_div_add_div hc ha, show (1 + a / b) * (1 + b / c) * (1 + c / a) = a / b + b / a + b / c + c / b + c / a + a / c + 2 by field_simp <;> ring]

theorem abs_mul_sub_mul_le (x y a b : ℝ) : |x * y - a * b| ≤ |x| * |y - b| + |b| * |x - a| := by
  rw [show x * y - a * b = x * (y - b) + b * (x - a) by ring, ← abs_mul, ← abs_mul]
  exact abs_add_le _ _

theorem two_pow_le_central_binom (n : ℕ) : 2 ^ n ≤ Nat.choose (2 * n) n := by
  rw [← Nat.centralBinom_eq_two_mul_choose]
  induction n with
  | zero => simp [Nat.centralBinom]
  | succ n ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    rw [pow_succ]
    nlinarith [Nat.zero_le n, Nat.zero_le (Nat.centralBinom n)]

theorem two_mul_sum_range_le_sq_nat (n : ℕ) : 2 * ∑ i ∈ Finset.range n, i ≤ n ^ 2 := by
  rw [mul_comm, Finset.sum_range_id_mul_two, sq]
  exact Nat.mul_le_mul le_rfl (Nat.sub_le _ _)

theorem sq_div_two_le_sum_range_succ (n : ℕ) : (n : ℝ) ^ 2 / 2 ≤ ∑ i ∈ Finset.range n, ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith

theorem two_mul_sub_le_sq_div (a b : ℝ) (hb : 0 < b) : 2 * a - b ≤ a ^ 2 / b := by
  rw [le_div_iff₀ hb]
  linarith [two_mul_le_sq_add_sq_gen a b]

theorem pairwise_sum_le_third_of_sum_one (a b c : ℝ) (h : a + b + c = 1) : a * b + b * c + c * a ≤ 1 / 3 := by
  nlinarith [two_mul_le_sq_add_sq_gen a b, two_mul_le_sq_add_sq_gen b c, two_mul_le_sq_add_sq_gen c a]

theorem two_mul_factorial_le_factorial_succ (n : ℕ) (hn : 1 ≤ n) : 2 * n.factorial ≤ (n + 1).factorial := Nat.mul_le_mul (by omega) le_rfl

theorem two_pow_pred_le_factorial (n : ℕ) (hn : 1 ≤ n) : 2 ^ (n - 1) ≤ n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h := two_mul_factorial_le_factorial_succ (m + 1) hn
    simp only [Nat.add_sub_cancel, pow_succ] at ih ⊢
    omega

theorem two_mul_sum_le_sum_sq_add_three (a b c : ℝ) : 2 * (a + b + c) ≤ a ^ 2 + b ^ 2 + c ^ 2 + 3 := by
  linarith [two_mul_le_sq_add_sq_gen a 1, two_mul_le_sq_add_sq_gen b 1, two_mul_le_sq_add_sq_gen c 1]

theorem three_mul_pairwise_le_sq_sum (a b c : ℝ) : 3 * (a * b + b * c + c * a) ≤ (a + b + c) ^ 2 := by
  linarith [two_mul_le_sq_add_sq_gen a b, two_mul_le_sq_add_sq_gen b c, two_mul_le_sq_add_sq_gen c a]

end Inequalities
