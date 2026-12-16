import Mathlib

namespace Inequalities

theorem two_mul_mul_le_sq_add_sq (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := two_mul_le_add_sq a b

theorem bernoulli_real (x : ℝ) (hx : -1 ≤ x) (n : ℕ) : 1 + (n : ℝ) * x ≤ (1 + x) ^ n := one_add_mul_le_pow (by linarith) n

theorem two_pow_pred_le_factorial (n : ℕ) : 2 ^ (n - 1) ≤ Nat.factorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | m
    · simp
    · simp only [Nat.add_sub_cancel] at *
      rw [Nat.factorial_succ (m+1), pow_succ]
      nlinarith [Nat.zero_le (m * Nat.factorial (m+1))]

theorem sq_sum_ge_cyclic_prod (a b c : ℝ) : a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem two_le_div_add_div (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 ≤ a / b + b / a := by
  rw [div_add_div _ _ hb.ne' ha.ne', le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a - b)]

theorem nesbitt_inequality (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 / 2 ≤ a / (b + c) + b / (c + a) + c / (a + b) := by
  have hbc : 0 < b + c := by positivity
  have hca : 0 < c + a := by positivity
  have hab : 0 < a + b := by positivity
  have key : a / (b + c) + b / (c + a) + c / (a + b) - 3 / 2
      = ((a+b)*(a-b)^2 + (b+c)*(b-c)^2 + (c+a)*(c-a)^2) / (2*((b+c)*(c+a)*(a+b))) := by
    field_simp
    ring
  have h : 0 ≤ ((a+b)*(a-b)^2 + (b+c)*(b-c)^2 + (c+a)*(c-a)^2) / (2*((b+c)*(c+a)*(a+b))) := by
    positivity
  linarith

theorem sum_range_cast_le_sq_div_two (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]; push_cast; nlinarith

theorem three_mul_sum_sq_le_cube (n : ℕ) : 3 * ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [Nat.zero_le k]

theorem sqrt_add_le_add_sqrt (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]⟩

theorem sq_mul_add_mul_sq_le_cube_add_cube (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b + a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by
  nlinarith [sq_nonneg (a - b)]

theorem convex_comb_sq_le (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t * a + (1 - t) * b) ^ 2 ≤ t * a ^ 2 + (1 - t) * b ^ 2 := by nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), sq_nonneg (a - b)]

theorem four_mul_mul_le_sq_add (a b : ℝ) : 4 * a * b ≤ (a + b) ^ 2 := four_mul_le_sq_add a b

theorem four_div_add_le_inv_add_inv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 / (a + b) ≤ 1 / a + 1 / b := by
  rw [div_add_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (a - b)]

theorem nat_sq_le_two_pow (n : ℕ) (h : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith [Nat.mul_le_mul_right n hn]

theorem abs_div_one_add_abs_subadditive (a b : ℝ) : |a + b| / (1 + |a + b|) ≤ |a| / (1 + |a|) + |b| / (1 + |b|) := by
  have h1 := abs_nonneg a
  have h2 := abs_nonneg b
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg h1 h2, mul_nonneg (mul_nonneg h1 h2) (abs_nonneg (a+b)), abs_add_le a b]

theorem exp_le_inv_one_sub (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (by linarith)]
  have h1 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le]

theorem young_with_epsilon (a b ε : ℝ) (hε : 0 < ε) : a * b ≤ ε * a ^ 2 / 2 + b ^ 2 / (2 * ε) := by
  rw [div_add_div _ _ two_ne_zero (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (ε*a-b)]

theorem telescoping_sum_lt_one (n : ℕ) : ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) < 1 := by
  have h : ∀ m, ∑ i ∈ Finset.range m, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = 1 - 1 / ((m : ℝ) + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp <;> ring
  rw [h]
  linarith [show 0 < 1 / ((n : ℝ) + 1) by positivity]

theorem exists_nat_inv_succ_lt (ε : ℝ) (hε : 0 < ε) : ∃ n : ℕ, 1 / ((n : ℝ) + 1) < ε := exists_nat_one_div_lt hε

theorem factorial_lt_pow_self (n : ℕ) (h : 2 ≤ n) : Nat.factorial n < n ^ n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ, pow_succ]
    have := Nat.pow_le_pow_left (Nat.le_succ n) n
    nlinarith [Nat.succ_pos n]

theorem am_gm_three_vars (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : a * b * c ≤ ((a + b + c) / 3) ^ 3 := by
  nlinarith [sq_nonneg (b - c), sq_nonneg (c - a), sq_nonneg (a - b), mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg ha hc]

theorem two_pow_le_choose_two_mul (n : ℕ) : 2 ^ n ≤ Nat.choose (2 * n) n := by
  rw [← Nat.centralBinom_eq_two_mul_choose]
  induction n with
  | zero => simp
  | succ k ih =>
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < k+1)
    rw [Nat.succ_mul_centralBinom_succ, pow_succ]
    nlinarith [Nat.mul_le_mul_left (4*k+2) ih]

theorem two_mul_sub_one_le_sq (x : ℝ) : 2 * x - 1 ≤ x ^ 2 := by
  nlinarith [sq_nonneg (x - 1)]

theorem abs_mul_le_half_sq_add_sq (a b : ℝ) : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a + b), sq_nonneg (a - b)]

theorem log_one_add_le_self (x : ℝ) (hx : -1 < x) : Real.log (1 + x) ≤ x := (Real.log_le_sub_one_of_pos (by linarith)).trans (by simp)

theorem div_one_add_le_log_one_add (x : ℝ) (hx : -1 < x) : x / (1 + x) ≤ Real.log (1 + x) := by
  have h : 0 < 1 + x := by linarith
  convert Real.one_sub_inv_le_log_of_pos h using 1
  field_simp [h.ne'] <;> ring

theorem four_mul_sum_cubes_le_pow_four (n : ℕ) : 4 * ∑ i ∈ Finset.range n, i ^ 3 ≤ n ^ 4 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    nlinarith [ih, Nat.zero_le (k ^ 2), Nat.zero_le k]

theorem min_le_avg_and_avg_le_max (a b : ℝ) : min a b ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ max a b := ⟨by linarith [min_le_left a b, min_le_right a b], by linarith [le_max_left a b, le_max_right a b]⟩

theorem two_le_sq_add_inv_sq (x : ℝ) (hx : x ≠ 0) : 2 ≤ x ^ 2 + 1 / x ^ 2 := by
  have hy : 0 < x ^ 2 := by positivity
  rw [add_div' _ _ _ hy.ne', le_div_iff₀ hy]
  nlinarith [sq_nonneg (x ^ 2 - 1)]

theorem sum_mul_sum_sq_le_three_mul_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) ≤ 3 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (a-c), ha, hb, hc]

theorem one_sub_le_inv_one_add (x : ℝ) (hx : 0 ≤ x) : 1 - x ≤ 1 / (1 + x) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith

theorem harmonic_le_arith_two (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 * a * b / (a + b) ≤ (a + b) / 2 := by
  rw [div_le_iff₀ (add_pos ha hb)]
  nlinarith [sq_nonneg (a - b)]

theorem pow_three_le_sq_le_self (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ^ 3 ≤ x ^ 2 ∧ x ^ 2 ≤ x := by
  constructor <;> nlinarith [mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1)]

theorem three_le_cyclic_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 ≤ a / b + b / c + c / a := by
  rw [div_add_div _ _ hb.ne' hc.ne', div_add_div _ _ (mul_pos hb hc).ne' ha.ne', le_div_iff₀ (by positivity)]
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;> rcases le_total a c with h3 | h3 <;>
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a), mul_pos ha hb, mul_pos hb hc, mul_pos ha hc]

theorem nat_choose_le_two_pow (n k : ℕ) : Nat.choose n k ≤ 2 ^ n := Nat.choose_le_two_pow ..

theorem factorial_mul_factorial_le_factorial_add (n m : ℕ) : Nat.factorial n * Nat.factorial m ≤ Nat.factorial (n + m) := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

theorem sum_two_pow_lt_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem abs_sub_le_abs_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  rw [abs_le]
  constructor <;> linarith [neg_abs_le a, le_abs_self a, neg_abs_le b, le_abs_self b]

theorem nat_two_mul_add_one_le_sq (n : ℕ) (h : 3 ≤ n) : 2 * n + 1 ≤ n ^ 2 := by nlinarith

theorem cube_le_three_mul_sum_succ_sq (n : ℕ) : n ^ 3 ≤ 3 * ∑ i ∈ Finset.range n, (i + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    generalize (∑ i ∈ Finset.range k, (i + 1) ^ 2) = S at ih ⊢
    nlinarith

theorem three_mul_prod_sum_le_sq_pairs (a b c : ℝ) : 3 * (a * b * c * (a + b + c)) ≤ (a * b + b * c + c * a) ^ 2 := by
  nlinarith [sq_nonneg (a*b - b*c), sq_nonneg (b*c - c*a), sq_nonneg (c*a - a*b)]

theorem sq_add_sq_le_sq_add_of_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by nlinarith

theorem nine_div_sum_le_sum_inv (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 9 / (a + b + c) ≤ 1 / a + 1 / b + 1 / c := by
  rw [div_add_div _ _ ha.ne' hb.ne', div_add_div _ _ (by positivity) hc.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg ha.le (sq_nonneg (b-c)), mul_nonneg hb.le (sq_nonneg (c-a)), mul_nonneg hc.le (sq_nonneg (a-b))]

theorem add_pow_four_le_eight_mul (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  nlinarith [sq_nonneg ((a-b)*(a+b)), sq_nonneg ((a-b)^2)]

theorem sq_mul_sq_le_half_fourth_add (a b : ℝ) : a ^ 2 * b ^ 2 ≤ (a ^ 4 + b ^ 4) / 2 := by
  nlinarith [sq_nonneg (a^2 - b^2)]

theorem four_mul_le_pow_four_add_three (x : ℝ) : 4 * x ≤ x ^ 4 + 3 := by
  nlinarith [sq_nonneg (x^2-1), sq_nonneg (x-1)]

theorem sum_sq_mul_sq_le_sum_fourth (a b c : ℝ) : a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2 ≤ a ^ 4 + b ^ 4 + c ^ 4 := by
  nlinarith [sq_nonneg (a^2 - b^2), sq_nonneg (b^2 - c^2), sq_nonneg (c^2 - a^2)]

theorem cauchy_schwarz_three_dim (a b c d e f : ℝ) : (a * d + b * e + c * f) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) * (d ^ 2 + e ^ 2 + f ^ 2) := by
  nlinarith [sq_nonneg (a * e - b * d), sq_nonneg (a * f - c * d), sq_nonneg (b * f - c * e)]

theorem add_le_sq_div_add_sq_div (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a + b ≤ a ^ 2 / b + b ^ 2 / a := by
  rw [div_add_div _ _ hb.ne' ha.ne', le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a-b)]

theorem mul_div_add_le_quarter_add (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a * b / (a + b) ≤ (a + b) / 4 := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg (a - b)]

theorem log_le_div_exp_one (x : ℝ) (hx : 0 < x) : Real.log x ≤ x / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx (Real.exp_pos 1))
  rw [Real.log_div, Real.log_exp] at h
  linarith
  all_goals positivity

theorem abs_le_sqrt_sq_add_sq (x y : ℝ) : |x| ≤ Real.sqrt (x ^ 2 + y ^ 2) := Real.abs_le_sqrt (by nlinarith)

theorem arith_mean_three_le_sqrt_quadratic (a b c : ℝ) : (a + b + c) / 3 ≤ Real.sqrt ((a ^ 2 + b ^ 2 + c ^ 2) / 3) := (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]))

theorem mediant_between_div (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) (h : a / b ≤ c / d) : a / b ≤ (a + c) / (b + d) ∧ (a + c) / (b + d) ≤ c / d := by
  constructor <;> rw [div_le_div_iff₀] <;> nlinarith [(div_le_div_iff₀ hb hd).mp h]

theorem one_sub_sum_le_prod_one_sub (n : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) : 1 - ∑ i ∈ Finset.range n, x i ≤ ∏ i ∈ Finset.range n, (1 - x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (sub_nonneg.2 (hx n).2), mul_nonneg (Finset.sum_nonneg (s := Finset.range n) fun i _ => (hx i).1) (hx n).1]

theorem exp_one_bounds : 2 < Real.exp 1 ∧ Real.exp 1 < 3 := by
  have := Real.exp_one_gt_d9
  have := Real.exp_one_lt_d9
  norm_num at *
  constructor <;> linarith

theorem nat_sq_lt_two_pow (n : ℕ) (h : 5 ≤ n) : n ^ 2 < 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2]
    nlinarith

theorem three_pow_le_factorial (n : ℕ) (h : 7 ≤ n) : 3 ^ n ≤ Nat.factorial n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ', Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

theorem choose_mul_factorial_le_pow (n k : ℕ) : Nat.choose n k * Nat.factorial k ≤ n ^ k := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow n k

theorem two_mul_sum_range_le_sq (n : ℕ) : 2 * ∑ i ∈ Finset.range n, i ≤ n ^ 2 := by
  rw [mul_comm, Finset.sum_range_id_mul_two, sq]
  exact Nat.mul_le_mul le_rfl (Nat.sub_le _ _)

theorem nat_sq_mul_add_mul_sq_le_cube_add_cube (a b : ℕ) : a ^ 2 * b + a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by
  nlinarith [mul_nonneg (by positivity : (0:ℤ) ≤ a + b) (sq_nonneg ((a:ℤ) - b))]

theorem choose_succ_two_le_sq (n : ℕ) : Nat.choose (n + 1) 2 ≤ n ^ 2 := by
  rw [Nat.choose_two_right]
  apply Nat.div_le_of_le_mul
  rcases n with _ | m <;> simp <;> nlinarith [Nat.zero_le (m*m)]

theorem inv_succ_sq_le_inv_sub_inv_succ (n : ℕ) (hn : 1 ≤ n) : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
  have hx : (0:ℝ) < n := Nat.cast_pos.2 hn
  rw [div_sub_div _ _ hx.ne' (by positivity), div_le_div_iff₀ (by positivity) (by nlinarith)]
  nlinarith

theorem one_add_inv_pow_le_exp_one (n : ℕ) : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := calc _ ≤ Real.exp (1/(n:ℝ)) ^ n := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1/(n:ℝ))]) n
    _ = Real.exp (n * (1/n)) := (Real.exp_nat_mul _ n).symm
    _ ≤ _ := Real.exp_le_exp.2 (by rw [mul_one_div]; exact div_self_le_one _)

theorem sum_sq_le_sq_sum_of_nonneg (n : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) : ∑ i ∈ Finset.range n, (x i) ^ 2 ≤ (∑ i ∈ Finset.range n, x i) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [Finset.sum_range_succ]
    nlinarith [mul_nonneg (Finset.sum_nonneg fun i (_ : i ∈ Finset.range k) => hx i) (hx k)]

theorem log_succ_le_sum_inv (n : ℕ) : Real.log ((n : ℝ) + 1) ≤ ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have := Real.log_le_sub_one_of_pos (x := ((k:ℝ)+1+1)/((k:ℝ)+1)) (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at this
    have e : ((k:ℝ)+1+1)/((k:ℝ)+1) - 1 = 1/((k:ℝ)+1) := by
      field_simp <;> ring
    push_cast
    linarith

theorem abs_sub_abs_le_abs_add_self (a b : ℝ) : |a| - |b| ≤ |a + b| := by simpa using abs_sub_abs_le_abs_sub a (-b)

theorem one_third_le_sum_sq_of_sum_eq_one (a b c : ℝ) (h : a + b + c = 1) : 1 / 3 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

theorem exp_le_one_add_two_mul_of_le_half (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp x ≤ 1 + 2 * x := by
  have := Real.abs_exp_sub_one_le (x := x) (by rw [abs_of_nonneg h0]; linarith)
  linarith [le_abs_self (Real.exp x - 1), abs_of_nonneg h0]

theorem two_le_exp_add_exp_neg (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]

theorem nat_succ_sq_le_two_mul_sq (n : ℕ) (h : 3 ≤ n) : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith

theorem prod_one_add_le_exp_sum (n : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) : ∏ i ∈ Finset.range n, (1 + x i) ≤ Real.exp (∑ i ∈ Finset.range n, x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
    have h1 : 1 + x n ≤ Real.exp (x n) := by
      have := Real.add_one_le_exp (x n)
      linarith
    have h2 : 0 ≤ 1 + x n := by
      have := hx n
      linarith
    exact mul_le_mul ih h1 h2 (Real.exp_pos _).le

theorem am_gm_four_vars (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) : a * b * c * d ≤ ((a + b + c + d) / 4) ^ 4 := by
  calc a * b * c * d = a * b * (c * d) := by ring
    _ ≤ ((a + b) / 2) ^ 2 * ((c + d) / 2) ^ 2 :=
      mul_le_mul (by nlinarith [sq_nonneg (a - b)]) (by nlinarith [sq_nonneg (c - d)]) (by positivity) (by positivity)
    _ = (((a + b) / 2) * ((c + d) / 2)) ^ 2 := by ring
    _ ≤ (((((a + b) / 2) + ((c + d) / 2)) / 2) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (a + b - c - d)]) 2
    _ = _ := by ring

theorem one_add_half_sub_eighth_sq_le_sqrt (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : 1 + x / 2 - x ^ 2 / 8 ≤ Real.sqrt (1 + x) := Real.le_sqrt_of_sq_le (by nlinarith [pow_nonneg h0 3])

theorem cyclic_div_add_lt_two (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a / (a + b) + b / (b + c) + c / (c + a) < 2 := by
  rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity), div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos (mul_pos ha ha) hc, mul_pos (mul_pos ha hb) hb, mul_pos (mul_pos hb hc) hc, mul_pos (mul_pos ha hb) hc]

theorem sq_add_sq_sq_le_add_mul_cube_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a ^ 2 + b ^ 2) ^ 2 ≤ (a + b) * (a ^ 3 + b ^ 3) := by
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (a - b))]

theorem sqrt_le_half_div_add (x t : ℝ) (hx : 0 ≤ x) (ht : 0 < t) : Real.sqrt x ≤ (x / t + t) / 2 := by
  have h : x / t * t = x := div_mul_cancel₀ x ht.ne'
  nlinarith [sq_nonneg (Real.sqrt x - t), Real.mul_self_sqrt hx]

theorem two_mul_sub_le_sq_div (a b : ℝ) (hb : 0 < b) : 2 * a - b ≤ a ^ 2 / b := by
  rw [le_div_iff₀ hb]
  nlinarith [sq_nonneg (a - b)]

theorem sqrt_add_three_le (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : Real.sqrt (a + b + c) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc, Real.sqrt_nonneg a, Real.sqrt_nonneg b, Real.sqrt_nonneg c]⟩

theorem three_mul_prod_div_le_third_sum (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 * (a * b * c) / (a * b + b * c + c * a) ≤ (a + b + c) / 3 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (c - a)), mul_nonneg hc.le (sq_nonneg (a - b))]

theorem two_mul_cross_le_sum_sq (x y z : ℝ) : 2 * (x * y + y * z - z * x) ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
  nlinarith [sq_nonneg (x - y + z)]

theorem nat_add_le_mul_add_one (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ a * b + 1 := by nlinarith

theorem sqrt_two_bounds : 7 / 5 < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 := ⟨(Real.lt_sqrt (by norm_num)).2 (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

theorem nat_mul_log_le_mul_sub_one (n : ℕ) (x : ℝ) (hx : 0 < x) : (n : ℝ) * Real.log x ≤ (n : ℝ) * (x - 1) := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) n.cast_nonneg

theorem fib_succ_mul_fib_succ_le_fib_add_succ (m n : ℕ) : Nat.fib (m + 1) * Nat.fib (n + 1) ≤ Nat.fib (m + n + 1) := Nat.fib_add m n ▸ Nat.le_add_left _ _

theorem nat_two_mul_le_sq (n : ℕ) (h : 2 ≤ n) : 2 * n ≤ n ^ 2 := by nlinarith

theorem two_mul_sq_le_fourth_add_one (x : ℝ) : 2 * x ^ 2 ≤ x ^ 4 + 1 := by
  linear_combination sq_nonneg (x ^ 2 - 1)

theorem eight_mul_mul_le_succ_mul_succ_mul_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 8 * a * b ≤ (a + 1) * (b + 1) * (a + b) := by
  nlinarith [mul_nonneg ha (sq_nonneg (b-1)), mul_nonneg hb (sq_nonneg (a-1)), sq_nonneg (a-b)]

theorem add_inv_le_neg_two (x : ℝ) (hx : x < 0) : x + 1 / x ≤ -2 := by
  rw [add_div' _ _ _ hx.ne, div_le_iff_of_neg hx]
  nlinarith [sq_nonneg (x + 1)]

theorem tangent_sq_div_bound (x y t : ℝ) (h : 0 < y) : 2*t*x - t*t*y ≤ x^2/y := by
  rw [le_div_iff₀ h]; nlinarith [sq_nonneg (x - t*y)]

theorem sum_le_cyclic_sq_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a + b + c ≤ a ^ 2 / b + b ^ 2 / c + c ^ 2 / a := by
  linarith [tangent_sq_div_bound a b 1 hb, tangent_sq_div_bound b c 1 hc, tangent_sq_div_bound c a 1 ha]

theorem six_le_sum_div_add (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 6 ≤ (a + b) / c + (b + c) / a + (c + a) / b := by
  rw [div_add_div _ _ hc.ne' ha.ne', div_add_div _ _ (by positivity) hb.ne', le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg ha.le (sq_nonneg (b-c)), mul_nonneg hb.le (sq_nonneg (c-a)), mul_nonneg hc.le (sq_nonneg (a-b))]

theorem prod_le_one_twenty_seventh_of_sum_eq_one (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) : a * b * c ≤ 1 / 27 := by
  obtain rfl : c = 1 - a - b := by linarith
  nlinarith [mul_nonneg ha (sq_nonneg (b - (1 - a - b))), mul_nonneg hb (sq_nonneg (a - (1 - a - b))), mul_nonneg hc (sq_nonneg (a - b)), sq_nonneg (a - b), sq_nonneg (a - (1 - a - b)), sq_nonneg (b - (1 - a - b))]

theorem three_quarter_sq_le_sq_add_mul_add_sq (x y : ℝ) : 3 / 4 * (x + y) ^ 2 ≤ x ^ 2 + x * y + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

theorem nine_mul_prod_le_sum_mul_sum_sq (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 9 * (a * b * c) ≤ (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem nat_sq_sum_three_le (a b c : ℕ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg ((a:ℤ) - b), sq_nonneg ((b:ℤ) - c), sq_nonneg ((c:ℤ) - a)]

theorem fib_succ_le_two_pow (n : ℕ) : Nat.fib (n + 1) ≤ 2 ^ n := by
  have h : ∀ n, Nat.fib (n + 1) ≤ 2 ^ n ∧ Nat.fib (n + 2) ≤ 2 ^ (n + 1) := fun n => by
    induction n with
    | zero => simp [Nat.fib_two]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have e : Nat.fib (k + 1 + 2) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      have := pow_succ 2 k
      have := pow_succ 2 (k + 1)
      omega
  exact (h n).1

theorem one_add_inv_pow_lt_three (n : ℕ) : (1 + 1 / (n : ℝ)) ^ n < 3 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · calc (1+1/(n:ℝ))^n ≤ (Real.exp (1/n))^n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1/(n:ℝ))]) n
      _ = Real.exp 1 := by
        rw [← Real.exp_nat_mul, mul_one_div_cancel (by exact_mod_cast hn.ne')]
      _ < 3 := by linarith [Real.exp_one_lt_d9]

theorem mul_exp_neg_le_exp_neg_one (x : ℝ) : x * Real.exp (-x) ≤ Real.exp (-1) := by
  rw [show (-1:ℝ) = x - 1 + -x by ring, Real.exp_add]
  gcongr
  linarith [Real.add_one_le_exp (x - 1)]

theorem two_mul_exp_half_add_le (x y : ℝ) : 2 * Real.exp ((x + y) / 2) ≤ Real.exp x + Real.exp y := by
  have := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ y) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at this
  rw [show (x + y) / 2 = 1/2 * x + 1/2 * y by ring]
  linarith

theorem mean_log_le_log_arith_mean (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : (Real.log a + Real.log b) / 2 ≤ Real.log ((a + b) / 2) := by
  have h2 := Real.log_le_log (mul_pos ha hb) (by nlinarith [sq_nonneg (a-b)] : a*b ≤ ((a+b)/2)^2)
  rw [Real.log_mul ha.ne' hb.ne', Real.log_pow] at h2
  push_cast at h2
  linarith

theorem sum_inv_succ_le_one_add_log (n : ℕ) (hn : 1 ≤ n) : ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_range_succ]
    have hpos : (0:ℝ) < n := Nat.cast_pos.mpr hn
    have h := Real.one_sub_inv_le_log_of_pos (x := ((n:ℝ)+1)/n) (by positivity)
    rw [Real.log_div (by positivity) hpos.ne', inv_div] at h
    have h2 : 1 - (n:ℝ)/(n+1) = 1/((n:ℝ)+1) := by
      field_simp <;> ring
    push_cast
    linarith

theorem sqrt_one_add_le_one_add_half (x : ℝ) (hx : -1 ≤ x) : Real.sqrt (1 + x) ≤ 1 + x / 2 := by
  rw [Real.sqrt_le_iff]
  constructor <;> nlinarith [sq_nonneg x]

theorem min_le_sqrt_mul_le_max (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : min a b ≤ Real.sqrt (a * b) ∧ Real.sqrt (a * b) ≤ max a b := by
  constructor
  · have := Real.sqrt_le_sqrt (mul_le_mul (min_le_left a b) (min_le_right a b) (le_min ha hb) ha)
    rwa [Real.sqrt_mul_self (le_min ha hb)] at this
  · have := Real.sqrt_le_sqrt (mul_le_mul (le_max_left a b) (le_max_right a b) hb (ha.trans (le_max_left a b)))
    rwa [Real.sqrt_mul_self (ha.trans (le_max_left a b))] at this

theorem four_le_add_four_div (x : ℝ) (hx : 0 < x) : 4 ≤ x + 4 / x := by
  rw [← sub_le_iff_le_add', le_div_iff₀ hx]
  nlinarith [sq_nonneg (x-2)]

theorem sq_le_abs_of_abs_le_one (x : ℝ) (h : |x| ≤ 1) : x ^ 2 ≤ |x| := by nlinarith [abs_nonneg x, sq_abs x]

theorem add_pow_succ_le_two_pow_mul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) : (x + y) ^ (n + 1) ≤ 2 ^ n * (x ^ (n + 1) + y ^ (n + 1)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have key : x * y ^ (n + 1) + y * x ^ (n + 1) ≤ x * x ^ (n + 1) + y * y ^ (n + 1) := by
      rcases le_total x y with h | h <;>
        nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (pow_le_pow_left₀ (by assumption) h (n + 1)))]
    have e1 : (x + y) ^ (n + 1 + 1) = (x + y) * (x + y) ^ (n + 1) := by ring
    have e2 : 2 ^ (n + 1) * (x ^ (n + 1 + 1) + y ^ (n + 1 + 1)) - (x + y) * (2 ^ n * (x ^ (n + 1) + y ^ (n + 1)))
        = 2 ^ n * (x * x ^ (n + 1) + y * y ^ (n + 1) - (x * y ^ (n + 1) + y * x ^ (n + 1))) := by
      ring
    linarith [mul_le_mul_of_nonneg_left ih (by positivity : (0:ℝ) ≤ x + y),
      mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) n) (sub_nonneg.2 key)]

theorem abs_pow_sub_pow_le_mul_abs_sub (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (n : ℕ) : |a ^ n - b ^ n| ≤ (n : ℝ) * |a - b| := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show a^(k+1) - b^(k+1) = a*(a^k - b^k) + b^k*(a-b) by ring]
    have h1 : |a*(a^k-b^k)| ≤ |a^k - b^k| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) ha
    have h2 : |b^k*(a-b)| ≤ |a-b| := by
      rw [abs_mul, abs_pow]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hb)
    push_cast
    linarith [abs_add_le (a*(a^k-b^k)) (b^k*(a-b))]

theorem schur_product_form (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b - c) * (b + c - a) * (c + a - b) ≤ a * b * c := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;> rcases le_total a c with h3 | h3 <;>
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3),
    mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3),
    sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

theorem sum_sqrt_le_card_mul_sqrt (n : ℕ) : ∑ i ∈ Finset.range n, Real.sqrt (i : ℝ) ≤ (n : ℝ) * Real.sqrt (n : ℝ) := by
  simpa using Finset.sum_le_card_nsmul (Finset.range n) (fun i : ℕ => Real.sqrt (i : ℝ)) (Real.sqrt n) fun i hi => Real.sqrt_le_sqrt (by exact_mod_cast (Finset.mem_range.mp hi).le)

theorem max_add_le_max_add_max (a b c d : ℝ) : max (a + c) (b + d) ≤ max a b + max c d := max_add_add_le_max_add_max

theorem abs_convex_comb_le (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : |t * a + (1 - t) * b| ≤ t * |a| + (1 - t) * |b| := (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 h1)])

theorem add_div_add_le_max_div (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) : (a + c) / (b + d) ≤ max (a / b) (c / d) := by
  rw [div_le_iff₀ (add_pos hb hd)]
  have h1 := (div_le_iff₀ hb).1 (le_max_left (a / b) (c / d))
  have h2 := (div_le_iff₀ hd).1 (le_max_right (a / b) (c / d))
  nlinarith

theorem abs_sq_sub_sq_le (a b : ℝ) : |a ^ 2 - b ^ 2| ≤ (|a| + |b|) * |a - b| := by
  rw [show a ^ 2 - b ^ 2 = (a + b) * (a - b) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le a b) (abs_nonneg _)

theorem two_mul_cube_le_fourth_add_sq (x : ℝ) : 2 * x ^ 3 ≤ x ^ 4 + x ^ 2 := by
  nlinarith [sq_nonneg (x^2 - x)]

theorem four_le_inv_add_inv_of_add_eq_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + b = 1) : 4 ≤ 1 / a + 1 / b := by
  rw [div_add_div _ _ ha.ne' hb.ne', le_div_iff₀ (mul_pos ha hb)]
  nlinarith [sq_nonneg (a - b)]

theorem neg_half_le_pairs_of_sq_sum_one (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) : -(1 / 2) ≤ a * b + b * c + c * a := by
  nlinarith [sq_nonneg (a + b + c)]

theorem prod_one_sub_le_exp_neg_sum (n : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) : ∏ i ∈ Finset.range n, (1 - x i) ≤ Real.exp (-∑ i ∈ Finset.range n, x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, neg_add, Real.exp_add]
    have h1 : 1 - x n ≤ Real.exp (-x n) := by
      have := Real.add_one_le_exp (-x n)
      linarith
    have h2 : 0 ≤ 1 - x n := by
      have := (hx n).2
      linarith
    exact mul_le_mul ih h1 h2 (Real.exp_pos _).le

theorem abs_sin_le_abs (x : ℝ) : |Real.sin x| ≤ |x| := Real.abs_sin_le_abs

theorem pow_five_add_pow_five_ge (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b ^ 3 + a ^ 3 * b ^ 2 ≤ a ^ 5 + b ^ 5 := by
  nlinarith [(by positivity : 0 ≤ (a-b)^2*((a+b)*(a^2+a*b+b^2)))]

theorem half_sum_le_cyclic_sq_div_add (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : (a + b + c) / 2 ≤ a ^ 2 / (a + b) + b ^ 2 / (b + c) + c ^ 2 / (c + a) := by
  linarith [tangent_sq_div_bound a (a+b) (1/2) (by positivity), tangent_sq_div_bound b (b+c) (1/2) (by positivity), tangent_sq_div_bound c (c+a) (1/2) (by positivity)]

theorem exists_two_pow_gt (x : ℝ) : ∃ n : ℕ, x < (2 : ℝ) ^ n := pow_unbounded_of_one_lt x one_lt_two

theorem sq_sum_sqrt_le_card_mul_sum (n : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) : (∑ i ∈ Finset.range n, Real.sqrt (x i)) ^ 2 ≤ (n : ℝ) * ∑ i ∈ Finset.range n, x i := by
  have e : ∑ i ∈ Finset.range n, (Real.sqrt (x i)) ^ 2 = ∑ i ∈ Finset.range n, x i :=
    Finset.sum_congr rfl (fun i _ => Real.sq_sqrt (hx i))
  first
  | (have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1:ℝ)) (fun i => Real.sqrt (x i))
     simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
     rw [e] at h
     exact h)
  | (have h := sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := fun i => Real.sqrt (x i))
     simp only [Finset.card_range] at h
     rw [e] at h
     exact h)

theorem sqrt_one_add_sq_le (x : ℝ) : Real.sqrt (1 + x ^ 2) ≤ 1 + |x| := by
  rw [Real.sqrt_le_iff]
  constructor <;> nlinarith [abs_nonneg x, sq_abs x]

theorem div_sq_add_add_one_le_third (x : ℝ) : x / (x ^ 2 + x + 1) ≤ 1 / 3 := by
  rw [div_le_iff₀ (by nlinarith [sq_nonneg (x + 1/2)])]
  nlinarith [sq_nonneg (x - 1)]

theorem three_le_sum_of_prod_eq_one (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a * b * c = 1) : 3 ≤ a + b + c := by
  have hs : 0 ≤ a + b + c := by linarith
  have key : (a + b + c) ^ 3 ≥ 27 * (a * b * c) := by
    nlinarith [mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (a - c)),
      mul_nonneg hc (sq_nonneg (a - b)), mul_nonneg hs (sq_nonneg (a - b)),
      mul_nonneg hs (sq_nonneg (b - c)), mul_nonneg hs (sq_nonneg (a - c))]
  nlinarith [key, sq_nonneg (a + b + c + 3/2)]

theorem three_halves_pow_le_fib (n : ℕ) : ((3 : ℝ) / 2) ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  have h : ∀ n : ℕ, ((3:ℝ)/2)^n ≤ Nat.fib (n+2) ∧ ((3:ℝ)/2)^(n+1) ≤ Nat.fib (n+3) := by
    intro n
    induction n with
    | zero => norm_num [show Nat.fib 2 = 1 by rfl, show Nat.fib 3 = 2 by rfl]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show Nat.fib (k+1+3) = Nat.fib (k+2) + Nat.fib (k+3) from Nat.fib_add_two,
        Nat.cast_add, pow_succ, pow_succ]
      rw [pow_succ] at ih
      nlinarith [ih.1, ih.2, pow_pos (by norm_num : (0:ℝ) < 3/2) k]
  exact (h n).1

theorem sq_add_sq_le_cube_div_add_cube_div (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a ^ 2 + b ^ 2 ≤ a ^ 3 / b + b ^ 3 / a := by
  rw [div_add_div _ _ hb.ne' ha.ne', le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a-b), mul_pos ha hb]

end Inequalities
