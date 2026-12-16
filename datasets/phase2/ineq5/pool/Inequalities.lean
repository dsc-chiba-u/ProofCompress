import Mathlib

namespace Inequalities

theorem two_mul_mul_le_sq_add_sq (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem sqrt_mul_le_arith_mean (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a * b) ≤ (a + b) / 2 := by
  rw [Real.sqrt_le_iff]
  constructor
  · linarith
  · nlinarith [sq_nonneg (a - b)]

theorem cauchy_schwarz_two_dim (a b c d : ℝ) : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a * d - b * c)]

theorem bernoulli_real (x : ℝ) (hx : -1 ≤ x) (n : ℕ) : 1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 0 ≤ 1 + x := by linarith
    have h2 := mul_le_mul_of_nonneg_right ih h1
    have h3 : 0 ≤ (n : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)
    rw [pow_succ]
    push_cast
    nlinarith [h2, h3]

theorem nat_lt_two_pow_self (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]
    omega

theorem two_pow_pred_le_factorial (n : ℕ) : 2 ^ (n - 1) ≤ Nat.factorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | m
    · simp
    · have h : m + 1 + 1 - 1 = m + 1 := by omega
      have h2 : m + 1 - 1 = m := by omega
      have ih' : 2 ^ m ≤ Nat.factorial (m + 1) := by
        rw [h2] at ih
        exact ih
      rw [h, Nat.factorial_succ (m+1), pow_succ]
      nlinarith [Nat.zero_le (m * Nat.factorial (m+1))]

theorem sq_sum_ge_cyclic_prod (a b c : ℝ) : a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem sq_add_three_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

theorem two_le_div_add_div (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 ≤ a / b + b / a := by
  rw [div_add_div _ _ hb.ne' ha.ne', le_div_iff₀ (mul_pos hb ha)]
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
    apply div_nonneg
    · positivity
    · positivity
  linarith

theorem sum_inv_sq_le_two_sub_inv (n : ℕ) (hn : 1 ≤ n) : ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Finset.sum_range_one]
  | succ n hn ih =>
    rw [Finset.sum_range_succ]
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    push_cast
    have key : 1/((n:ℝ)+1)^2 ≤ 1/(n:ℝ) - 1/((n:ℝ)+1) := by
      rw [div_sub_div _ _ hn'.ne' (by positivity)]
      have e : (1*((n:ℝ)+1) - (n:ℝ)*1) = 1 := by ring
      rw [e]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    linarith

theorem sum_range_cast_le_sq_div_two (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [ih]

theorem three_mul_sum_sq_le_cube (n : ℕ) : 3 * ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih, Nat.zero_le k]

theorem sqrt_add_le_add_sqrt (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · have h1 := Real.sq_sqrt hx
    have h2 := Real.sq_sqrt hy
    have h3 := mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)
    nlinarith

theorem sq_mul_add_mul_sq_le_cube_add_cube (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b + a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

theorem convex_comb_sq_le (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t * a + (1 - t) * b) ^ 2 ≤ t * a ^ 2 + (1 - t) * b ^ 2 := by
  have h := mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (a - b))
  nlinarith [h]

theorem abs_add_three_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  have h1 := abs_add_le (a + b) c
  have h2 := abs_add_le a b
  linarith

theorem mul_le_max_sq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a * b ≤ (max a b) ^ 2 := by
  have h1 : a ≤ max a b := le_max_left a b
  have h2 : b ≤ max a b := le_max_right a b
  have h0 : 0 ≤ max a b := le_trans ha h1
  calc a * b ≤ max a b * max a b := mul_le_mul h1 h2 hb h0
    _ = (max a b) ^ 2 := by ring

theorem div_one_add_sq_le_half (x : ℝ) : x / (1 + x ^ 2) ≤ 1 / 2 := by
  have h : (0:ℝ) < 1 + x ^ 2 := by positivity
  rw [div_le_iff₀ h]
  nlinarith [sq_nonneg (x - 1)]

theorem four_mul_mul_le_sq_add (a b : ℝ) : 4 * a * b ≤ (a + b) ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem four_div_add_le_inv_add_inv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 / (a + b) ≤ 1 / a + 1 / b := by
  have h : 1 / a + 1 / b - 4 / (a + b) = (a - b)^2 / (a * b * (a + b)) := by
    field_simp
    ring
  have h2 : 0 ≤ (a - b)^2 / (a * b * (a + b)) := by positivity
  linarith

theorem nine_le_sum_mul_sum_inv (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 9 ≤ (a + b + c) * (1 / a + 1 / b + 1 / c) := by
  have h : (a + b + c) * (1 / a + 1 / b + 1 / c) = (a + b + c) * (a*b + b*c + c*a) / (a*b*c) := by
    field_simp <;> ring
  rw [h, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (a - c)), mul_nonneg hc.le (sq_nonneg (a - b))]

theorem fourth_power_sum_ge_mul_sum (a b c : ℝ) : a * b * c * (a + b + c) ≤ a ^ 4 + b ^ 4 + c ^ 4 := by
  nlinarith [sq_nonneg (a^2-b^2), sq_nonneg (b^2-c^2), sq_nonneg (c^2-a^2), sq_nonneg (a*b-b*c), sq_nonneg (b*c-c*a), sq_nonneg (c*a-a*b)]

theorem nat_two_mul_mul_le_sq_add_sq (a b : ℕ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  have h : (2 * (a:ℤ) * (b:ℤ)) ≤ (a:ℤ) ^ 2 + (b:ℤ) ^ 2 := by
    nlinarith [sq_nonneg ((a:ℤ) - b)]
  exact_mod_cast h

theorem nat_sq_le_two_pow (n : ℕ) (h : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have e : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
    rw [e]
    have h1 : 4 * n ≤ n * n := Nat.mul_le_mul_right n hn
    nlinarith [ih, hn, h1]

theorem fib_le_two_pow (n : ℕ) : Nat.fib n ≤ 2 ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp
    | 1, _ => simp
    | n+2, ih =>
      have h1 := ih n (by omega)
      have h2 := ih (n+1) (by omega)
      rw [pow_succ] at h2
      rw [Nat.fib_add_two, pow_succ, pow_succ]
      omega

theorem one_sub_inv_le_log (x : ℝ) (hx : 0 < x) : 1 - 1 / x ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  rw [one_div]
  linarith

theorem central_binom_le_four_pow (n : ℕ) : Nat.choose (2 * n) n ≤ 4 ^ n := by
  have h : Nat.choose (2 * n) n ≤ 2 ^ (2 * n) := by
    first
    | exact Nat.choose_le_two_pow _ _
    | (rw [← Nat.sum_range_choose (2 * n)]
       exact Finset.single_le_sum (f := fun i => Nat.choose (2 * n) i) (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega)))
  calc Nat.choose (2 * n) n ≤ 2 ^ (2 * n) := h
    _ = 4 ^ n := by rw [pow_mul]; norm_num

theorem two_pow_le_factorial_succ (n : ℕ) : 2 ^ n ≤ Nat.factorial (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : Nat.factorial (n + 1 + 1) = (n + 1 + 1) * Nat.factorial (n + 1) :=
      Nat.factorial_succ (n + 1)
    rw [h, pow_succ]
    calc 2 ^ n * 2 ≤ Nat.factorial (n + 1) * 2 := Nat.mul_le_mul_right 2 ih
      _ ≤ Nat.factorial (n + 1) * (n + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (n + 1 + 1) * Nat.factorial (n + 1) := by rw [mul_comm]

theorem nat_bernoulli (k n : ℕ) : 1 + n * k ≤ (1 + k) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have h := Nat.mul_le_mul_right (1+k) ih
    nlinarith [Nat.zero_le (n*k*k), h]

theorem two_mul_add_one_le_two_pow (n : ℕ) (h : 3 ≤ n) : 2 * n + 1 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    omega

theorem div_one_add_strictMonoOn (x y : ℝ) (hx : 0 < x) (hxy : x < y) : x / (1 + x) < y / (1 + y) := by
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 + y := by linarith
  have h1' : 1 + x ≠ 0 := ne_of_gt h1
  have h2' : 1 + y ≠ 0 := ne_of_gt h2
  have h : y/(1+y) - x/(1+x) = (y-x)/((1+x)*(1+y)) := by
    field_simp <;> ring
  have h3 : 0 < (y-x)/((1+x)*(1+y)) := by
    apply div_pos
    · linarith
    · exact mul_pos h1 h2
  linarith

theorem abs_div_one_add_abs_subadditive (a b : ℝ) : |a + b| / (1 + |a + b|) ≤ |a| / (1 + |a|) + |b| / (1 + |b|) := by
  have key : ∀ x y s : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ s → s ≤ x + y →
      s / (1 + s) ≤ x / (1 + x) + y / (1 + y) := by
    intro x y s hx hy hs hsxy
    have h1 : (0:ℝ) < 1 + x := by linarith
    have h2 : (0:ℝ) < 1 + y := by linarith
    have h3 : (0:ℝ) < 1 + s := by linarith
    rw [div_add_div _ _ h1.ne' h2.ne', div_le_div_iff₀ h3 (mul_pos h1 h2)]
    nlinarith [mul_nonneg hx hy, mul_nonneg (mul_nonneg hx hy) hs]
  have hs : |a + b| ≤ |a| + |b| :=
    abs_le.mpr ⟨by linarith [neg_abs_le a, neg_abs_le b], by linarith [le_abs_self a, le_abs_self b]⟩
  exact key _ _ _ (abs_nonneg a) (abs_nonneg b) (abs_nonneg _) hs

theorem exp_le_inv_one_sub (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  rw [le_div_iff₀ hpos]
  have h := Real.add_one_le_exp (-x)
  have h1 : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add]; simp
  have h2 := mul_le_mul_of_nonneg_left h (Real.exp_pos x).le
  nlinarith [h1, h2]

theorem rearrangement_two (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : a * d + b * c ≤ a * c + b * d := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)]

theorem sq_sub_add_one_pos (x : ℝ) : 0 < x ^ 2 - x + 1 := by
  nlinarith [sq_nonneg (x - 1/2)]

theorem two_le_add_inv (x : ℝ) (hx : 0 < x) : 2 ≤ x + 1 / x := by
  have h : x + 1 / x - 2 = (x - 1) ^ 2 / x := by
    field_simp
    ring
  have h2 : 0 ≤ (x - 1) ^ 2 / x := by positivity
  linarith

theorem young_with_epsilon (a b ε : ℝ) (hε : 0 < ε) : a * b ≤ ε * a ^ 2 / 2 + b ^ 2 / (2 * ε) := by
  have hne : ε ≠ 0 := ne_of_gt hε
  have h : ε * a ^ 2 / 2 + b ^ 2 / (2 * ε) - a * b = (ε * a - b) ^ 2 / (2 * ε) := by
    field_simp
    ring
  have h2 : 0 ≤ (ε * a - b) ^ 2 / (2 * ε) := by positivity
  linarith

theorem sq_sum_le_card_mul_sum_sq (n : ℕ) (x : ℕ → ℝ) : (∑ i ∈ Finset.range n, x i) ^ 2 ≤ (n : ℝ) * ∑ i ∈ Finset.range n, (x i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1:ℝ)) x
  simpa using h

theorem geom_sum_le_inv_one_sub (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ 1 / (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  rw [le_div_iff₀ hpos]
  have h := geom_sum_mul_neg x n
  have hp : 0 ≤ x ^ n := pow_nonneg h0 n
  rw [h]
  linarith

theorem telescoping_sum_lt_one (n : ℕ) : ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) < 1 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = 1 - 1 / ((m : ℝ) + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp <;> ring
  rw [h n]
  have : 0 < 1 / ((n : ℝ) + 1) := by positivity
  linarith

theorem pow_three_le_pow_three (x y : ℝ) (h : x ≤ y) : x ^ 3 ≤ y ^ 3 := by
  nlinarith [mul_nonneg (sub_nonneg.2 h) (add_nonneg (add_nonneg (sq_nonneg (x+y)) (sq_nonneg x)) (sq_nonneg y))]

theorem exists_nat_inv_succ_lt (ε : ℝ) (hε : 0 < ε) : ∃ n : ℕ, 1 / ((n : ℝ) + 1) < ε := by
  exact exists_nat_one_div_lt hε

theorem sub_sq_le_quarter (x : ℝ) : x - x ^ 2 ≤ 1 / 4 := by
  nlinarith [sq_nonneg (x - 1/2)]

theorem arith_mean_le_quadratic_mean (a b : ℝ) : (a + b) / 2 ≤ Real.sqrt ((a ^ 2 + b ^ 2) / 2) := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (a - b)]

theorem choose_two_le_sq (n : ℕ) : Nat.choose n 2 ≤ n ^ 2 := by
  rw [Nat.choose_two_right]
  calc n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
    _ ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    _ = n ^ 2 := (sq n).symm

theorem lt_midpoint_lt (a b : ℝ) (h : a < b) : a < (a + b) / 2 ∧ (a + b) / 2 < b := by
  constructor <;> linarith

theorem sqrt_le_half_add_one (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ≤ (x + 1) / 2 := by
  nlinarith [sq_nonneg (Real.sqrt x - 1), Real.sq_sqrt hx]

theorem factorial_lt_pow_self (n : ℕ) (h : 2 ≤ n) : Nat.factorial n < n ^ n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hpos : 0 < n + 1 := Nat.succ_pos n
    have this : n ^ n ≤ (n + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ n) n
    have h1 : (n + 1) * Nat.factorial n < (n + 1) * n ^ n := by nlinarith
    have h2 : (n + 1) * n ^ n ≤ (n + 1) * (n + 1) ^ n := Nat.mul_le_mul_left (n + 1) this
    rw [Nat.factorial_succ, pow_succ]
    nlinarith [h1, h2]

theorem am_gm_three_vars (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : a * b * c ≤ ((a + b + c) / 3) ^ 3 := by
  nlinarith [mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (c - a)), mul_nonneg hc (sq_nonneg (a - b)), mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (add_nonneg (add_nonneg (sq_nonneg (a - b)) (sq_nonneg (b - c))) (sq_nonneg (c - a)))]

theorem sq_add_le_two_mul_sq_add_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

theorem three_mul_prod_le_cube_sum (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 3 * (a * b * c) ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  have h1 : 0 ≤ a + b + c := by linarith
  have h2 : 0 ≤ (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by positivity
  nlinarith [mul_nonneg h1 h2]

theorem add_add_mul_le_sq_add_sq_add_one (x y : ℝ) : x + y + x * y ≤ x ^ 2 + y ^ 2 + 1 := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x - 1), sq_nonneg (y - 1)]

theorem three_mul_pairs_le_sq_sum (a b c : ℝ) : 3 * (a * b + b * c + c * a) ≤ (a + b + c) ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem cross_fourth_le_fourth_add_fourth (a b : ℝ) : a ^ 3 * b + a * b ^ 3 ≤ a ^ 4 + b ^ 4 := by
  have h : 0 ≤ a^2 + a*b + b^2 := by
    nlinarith [sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
  nlinarith [mul_nonneg (sq_nonneg (a-b)) h]

theorem sqrt_le_sum_inv_sqrt (n : ℕ) : Real.sqrt (n : ℝ) ≤ ∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpos : 0 < Real.sqrt ((k:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
    have h1 : Real.sqrt (k:ℝ) ≤ Real.sqrt ((k:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
    have ha : 0 ≤ Real.sqrt (k:ℝ) := Real.sqrt_nonneg _
    have ha2 : Real.sqrt (k:ℝ) * Real.sqrt (k:ℝ) = (k:ℝ) := Real.mul_self_sqrt (by positivity)
    have hb2 : Real.sqrt ((k:ℝ)+1) * Real.sqrt ((k:ℝ)+1) = (k:ℝ) + 1 := Real.mul_self_sqrt (by positivity)
    have h2 : Real.sqrt ((k:ℝ)+1) - Real.sqrt (k:ℝ) ≤ 1 / Real.sqrt ((k:ℝ)+1) := by
      rw [le_div_iff₀ hpos]
      have := mul_nonneg ha (sub_nonneg.mpr h1)
      nlinarith
    push_cast
    linarith

theorem chebyshev_two_terms (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : (a + b) * (c + d) ≤ 2 * (a * c + b * d) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)]

theorem harmonic_le_geometric_two (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 * a * b / (a + b) ≤ Real.sqrt (a * b) := by
  have hs : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt (by positivity)
  have hs0 : 0 < Real.sqrt (a * b) := Real.sqrt_pos.2 (by positivity)
  have h : 2 * Real.sqrt (a * b) ≤ a + b := by
    nlinarith [sq_nonneg (a - b)]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h hs0.le]

theorem nat_choose_le_pow (n k : ℕ) : Nat.choose n k ≤ n ^ k := by
  have h1 := Nat.descFactorial_le_pow n k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  have h2 := Nat.factorial_pos k
  have h3 : Nat.choose n k ≤ Nat.factorial k * Nat.choose n k := by
    first
      | exact Nat.le_mul_of_pos_left _ h2
      | nlinarith [h2]
  exact le_trans h3 h1

theorem two_pow_le_choose_two_mul (n : ℕ) : 2 ^ n ≤ Nat.choose (2 * n) n := by
  have h : ∀ n, 2^n ≤ Nat.centralBinom n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have h1 : (k+1) * Nat.centralBinom (k+1) = 2*(2*k+1) * Nat.centralBinom k :=
        Nat.succ_mul_centralBinom_succ k
      have h2 : (k+1)*2^(k+1) ≤ 2*(2*k+1)*Nat.centralBinom k := by
        calc (k+1)*2^(k+1) ≤ 2*(2*k+1)*2^k := by
              rw [pow_succ]
              nlinarith [Nat.zero_le (2^k*k), pow_pos (two_pos : 0 < 2) k]
          _ ≤ 2*(2*k+1)*Nat.centralBinom k := Nat.mul_le_mul_left _ ih
      have h3 : (k+1)*2^(k+1) ≤ (k+1)*Nat.centralBinom (k+1) := by
        rw [h1]; exact h2
      exact Nat.le_of_mul_le_mul_left h3 (Nat.succ_pos k)
  have := h n
  rwa [Nat.centralBinom_eq_two_mul_choose] at this

theorem fib_succ_le_two_mul_fib (n : ℕ) (hn : 1 ≤ n) : Nat.fib (n + 1) ≤ 2 * Nat.fib n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
  have h2 : Nat.fib m ≤ Nat.fib (m + 1) := Nat.fib_mono (Nat.le_succ m)
  show Nat.fib (m + 2) ≤ 2 * Nat.fib (m + 1)
  omega

theorem two_mul_sub_one_le_sq (x : ℝ) : 2 * x - 1 ≤ x ^ 2 := by
  nlinarith [sq_nonneg (x - 1)]

theorem abs_mul_le_half_sq_add_sq (a b : ℝ) : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (a + b)]
  · nlinarith [sq_nonneg (a - b)]

theorem log_one_add_le_self (x : ℝ) (hx : -1 < x) : Real.log (1 + x) ≤ x := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + x by linarith)
  linarith

theorem div_one_add_le_log_one_add (x : ℝ) (hx : -1 < x) : x / (1 + x) ≤ Real.log (1 + x) := by
  have h : 0 < 1 + x := by linarith
  have h0 := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at h0
  have h1 : (1 + x) * (1 + x)⁻¹ = 1 := mul_inv_cancel₀ h.ne'
  have h2 : x / (1 + x) = 1 - (1 + x)⁻¹ := by
    rw [div_eq_mul_inv]
    nlinarith [h1]
  linarith

theorem le_sqrt_of_nonneg_of_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ≤ Real.sqrt x := by
  have h2 : x^2 ≤ x := by nlinarith
  calc x = Real.sqrt (x^2) := (Real.sqrt_sq h0).symm
    _ ≤ Real.sqrt x := Real.sqrt_le_sqrt h2

theorem sqrt_add_sqrt_le_sqrt_two_mul (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt a + Real.sqrt b ≤ Real.sqrt (2 * (a + b)) := by
  have hx := Real.sq_sqrt ha
  have hy := Real.sq_sqrt hb
  have h0 : 0 ≤ Real.sqrt a + Real.sqrt b := add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
  have h : (Real.sqrt a + Real.sqrt b)^2 ≤ 2*(a+b) := by
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]
  calc Real.sqrt a + Real.sqrt b = Real.sqrt ((Real.sqrt a + Real.sqrt b)^2) := (Real.sqrt_sq h0).symm
    _ ≤ Real.sqrt (2*(a+b)) := Real.sqrt_le_sqrt h

theorem nat_four_mul_mul_le_sq_add (a b : ℕ) : 4 * a * b ≤ (a + b) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((a:ℤ) - b)]

theorem bernoulli_second_order (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : 1 + (n : ℝ) * x + (n : ℝ) * ((n : ℝ) - 1) / 2 * x ^ 2 ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : (0:ℝ) ≤ (k:ℝ)*((k:ℝ)-1) := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp
      · have : (1:ℝ) ≤ k := by exact_mod_cast h
        nlinarith
    have h2 : 0 ≤ (k:ℝ)*((k:ℝ)-1)/2 * x^3 :=
      mul_nonneg (div_nonneg h1 (by norm_num)) (pow_nonneg hx 3)
    have key : (1+x)^(k+1) = (1+x)^k*(1+x) := pow_succ _ _
    have h3 := mul_le_mul_of_nonneg_right ih (by linarith : (0:ℝ) ≤ 1+x)
    rw [key]
    push_cast
    nlinarith [h3, h2]

theorem four_mul_sum_cubes_le_pow_four (n : ℕ) : 4 * ∑ i ∈ Finset.range n, i ^ 3 ≤ n ^ 4 := by
  have h : ∀ m : ℕ, 4 * ∑ i ∈ Finset.range (m+1), i^3 = m^2 * (m+1)^2 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  cases n with
  | zero => simp
  | succ m =>
    rw [h m]
    have h1 : m^2 ≤ (m+1)^2 := Nat.pow_le_pow_left (Nat.le_succ m) 2
    calc m^2 * (m+1)^2 ≤ (m+1)^2 * (m+1)^2 := Nat.mul_le_mul_right _ h1
      _ = (m+1)^4 := by ring

theorem div_le_add_div_add_of_le (a b c : ℝ) (ha : 0 < a) (hab : a ≤ b) (hc : 0 ≤ c) : a / b ≤ (a + c) / (b + c) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hbc : 0 < b + c := by linarith
  rw [div_le_div_iff₀ hb hbc]
  nlinarith [mul_le_mul_of_nonneg_left hab hc]

theorem min_le_avg_and_avg_le_max (a b : ℝ) : min a b ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ max a b := by
  constructor
  · have h1 : min a b ≤ a := min_le_left a b
    have h2 : min a b ≤ b := min_le_right a b
    linarith
  · have h1 : a ≤ max a b := le_max_left a b
    have h2 : b ≤ max a b := le_max_right a b
    linarith

theorem two_le_sq_add_inv_sq (x : ℝ) (hx : x ≠ 0) : 2 ≤ x ^ 2 + 1 / x ^ 2 := by
  have hy : 0 < x ^ 2 := by positivity
  generalize x ^ 2 = y at hy ⊢
  have h : y + 1 / y - 2 = (y - 1) ^ 2 / y := by
    field_simp
    ring
  have h2 : 0 ≤ (y - 1) ^ 2 / y := by positivity
  linarith

theorem sum_mul_sum_sq_le_three_mul_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) ≤ 3 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a-b)), mul_nonneg (add_nonneg hb hc) (sq_nonneg (b-c)), mul_nonneg (add_nonneg ha hc) (sq_nonneg (a-c))]

theorem two_pow_le_factorial_of_four_le (n : ℕ) (h : 4 ≤ n) : 2 ^ n ≤ Nat.factorial n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ, pow_succ]
    calc 2 ^ n * 2 = 2 * 2 ^ n := by ring
      _ ≤ (n + 1) * Nat.factorial n := Nat.mul_le_mul (by omega) ih

theorem sq_sum_four_le_four_mul_sum_sq (a b c d : ℝ) : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

theorem prod_four_le_quarter_sum_fourth (a b c d : ℝ) : a * b * c * d ≤ (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) / 4 := by
  nlinarith [sq_nonneg (a*b - c*d), sq_nonneg (a^2 - b^2), sq_nonneg (c^2 - d^2)]

theorem cube_add_le_four_mul_cube_add (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : (x + y) ^ 3 ≤ 4 * (x ^ 3 + y ^ 3) := by
  have h : 0 ≤ (x + y) * (x - y) ^ 2 := mul_nonneg (add_nonneg hx hy) (sq_nonneg _)
  nlinarith [h]

theorem one_sub_le_inv_one_add (x : ℝ) (hx : 0 ≤ x) : 1 - x ≤ 1 / (1 + x) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg x]

theorem one_add_pow_le_exp_mul (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : (1 + x) ^ n ≤ Real.exp ((n : ℝ) * x) := by
  have h1 : 1 + x ≤ Real.exp x := by
    have := Real.add_one_le_exp x
    linarith
  have h0 : 0 ≤ 1 + x := by linarith
  calc (1 + x) ^ n ≤ (Real.exp x) ^ n := pow_le_pow_left₀ h0 h1 n
    _ = Real.exp ((n : ℝ) * x) := by rw [Real.exp_nat_mul]

theorem sq_mul_one_sub_le_one_sixteenth (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : (x * (1 - x)) ^ 2 ≤ 1 / 16 := by
  have hy0 : 0 ≤ x * (1 - x) := mul_nonneg h0 (by linarith)
  have hy1 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1/2)]
  have hy : (x * (1 - x)) * (x * (1 - x)) ≤ (1/4) * (1/4) :=
    mul_le_mul hy1 hy1 hy0 (by norm_num)
  nlinarith [hy]

theorem div_add_one_lt_one (x : ℝ) (hx : 0 ≤ x) : x / (x + 1) < 1 := by
  have h : 0 < x + 1 := by linarith
  rw [div_lt_one h]
  linarith

theorem harmonic_le_arith_two (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 * a * b / (a + b) ≤ (a + b) / 2 := by
  have hab : 0 < a + b := by linarith
  rw [div_le_iff₀ hab]
  nlinarith [sq_nonneg (a - b)]

theorem pow_three_le_sq_le_self (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ^ 3 ≤ x ^ 2 ∧ x ^ 2 ≤ x := by
  constructor
  · have h : x ^ 2 * x ≤ x ^ 2 * 1 := by
      apply mul_le_mul_of_nonneg_left h1 (sq_nonneg x)
    calc x ^ 3 = x ^ 2 * x := by ring
      _ ≤ x ^ 2 * 1 := h
      _ = x ^ 2 := by ring
  · have h : x * x ≤ x * 1 := mul_le_mul_of_nonneg_left h1 h0
    calc x ^ 2 = x * x := by ring
      _ ≤ x * 1 := h
      _ = x := by ring

theorem three_le_cyclic_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 ≤ a / b + b / c + c / a := by
  rw [div_add_div _ _ hb.ne' hc.ne', div_add_div _ _ (mul_pos hb hc).ne' ha.ne', le_div_iff₀ (by positivity)]
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;> rcases le_total a c with h3 | h3 <;>
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a), mul_pos ha hb, mul_pos hb hc, mul_pos ha hc, ha, hb, hc]

theorem nat_choose_le_two_pow (n k : ℕ) : Nat.choose n k ≤ 2 ^ n := by
  by_cases hk : k ≤ n
  · have h : n.choose k ≤ ∑ i ∈ Finset.range (n+1), n.choose i :=
      Finset.single_le_sum (f := fun i => n.choose i) (s := Finset.range (n+1))
        (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : k < n + 1))
    exact le_trans h (le_of_eq (Nat.sum_range_choose n))
  · have : n < k := by omega
    rw [Nat.choose_eq_zero_of_lt this]
    exact Nat.zero_le _

theorem factorial_mul_factorial_le_factorial_add (n m : ℕ) : Nat.factorial n * Nat.factorial m ≤ Nat.factorial (n + m) := by
  exact Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add n m)

theorem nat_sq_add_le_two_mul_sq_add_sq (a b : ℕ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  have h : ((a:ℤ) + b) ^ 2 ≤ 2 * ((a:ℤ) ^ 2 + (b:ℤ) ^ 2) := by
    nlinarith [sq_nonneg ((a:ℤ) - (b:ℤ))]
  exact_mod_cast h

theorem sum_two_pow_lt_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have := h n
  omega

theorem abs_sub_le_abs_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  rw [abs_le]
  constructor
  · linarith [neg_abs_le a, le_abs_self a, neg_abs_le b, le_abs_self b]
  · linarith [neg_abs_le a, le_abs_self a, neg_abs_le b, le_abs_self b]

theorem two_abs_mul_le_sq_add_sq (x y : ℝ) : 2 * |x * y| ≤ x ^ 2 + y ^ 2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]

theorem four_le_sq_add_div_mul (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 ≤ (a + b) ^ 2 / (a * b) := by
  rw [le_div_iff₀ (mul_pos ha hb)]
  nlinarith [sq_nonneg (a - b)]

theorem sub_one_le_mul_log (x : ℝ) (hx : 0 < x) : x - 1 ≤ x * Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  have h2 := mul_le_mul_of_nonneg_left h hx.le
  have e : x * (x⁻¹ - 1) = 1 - x := by
    rw [mul_sub, mul_inv_cancel₀ hx.ne', mul_one]
  rw [e] at h2
  nlinarith

theorem nat_two_mul_add_one_le_sq (n : ℕ) (h : 3 ≤ n) : 2 * n + 1 ≤ n ^ 2 := by
  have h2 : 3 * n ≤ n * n := Nat.mul_le_mul_right n h
  nlinarith [h2, sq n]

theorem cube_le_three_mul_sum_succ_sq (n : ℕ) : n ^ 3 ≤ 3 * ∑ i ∈ Finset.range n, (i + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    generalize (∑ i ∈ Finset.range k, (i + 1) ^ 2) = S at ih ⊢
    nlinarith [ih, Nat.zero_le k, Nat.zero_le (k ^ 2)]

theorem three_mul_prod_sum_le_sq_pairs (a b c : ℝ) : 3 * (a * b * c * (a + b + c)) ≤ (a * b + b * c + c * a) ^ 2 := by
  nlinarith [sq_nonneg (a*b - b*c), sq_nonneg (b*c - c*a), sq_nonneg (c*a - a*b)]

theorem sq_add_sq_le_sq_add_of_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by
  nlinarith [mul_nonneg ha hb]

theorem nine_div_sum_le_sum_inv (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 9 / (a + b + c) ≤ 1 / a + 1 / b + 1 / c := by
  have h : 1/a+1/b+1/c - 9/(a+b+c) = (a*(b-c)^2 + b*(c-a)^2 + c*(a-b)^2)/(a*b*c*(a+b+c)) := by
    field_simp
    ring
  have h2 : 0 ≤ (a*(b-c)^2 + b*(c-a)^2 + c*(a-b)^2)/(a*b*c*(a+b+c)) := by positivity
  linarith

theorem abs_add_abs_le_sqrt_two_mul_sq_add_sq (a b : ℝ) : |a| + |b| ≤ Real.sqrt (2 * (a ^ 2 + b ^ 2)) := by
  have h : (|a| + |b|) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  have h2 : |(|a| + |b|)| ≤ Real.sqrt (2 * (a ^ 2 + b ^ 2)) := Real.abs_le_sqrt h
  have h3 : 0 ≤ |a| + |b| := by positivity
  rwa [abs_of_nonneg h3] at h2

theorem two_mul_sum_le_sq_add_sq_add_three (a b c : ℝ) : 2 * (a + b + c) ≤ a ^ 2 + b ^ 2 + c ^ 2 + 3 := by
  nlinarith [sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg (c - 1)]

theorem add_pow_four_le_eight_mul (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  nlinarith [sq_nonneg ((a-b)*(a+b)), sq_nonneg ((a-b)*a), sq_nonneg ((a-b)*b)]

theorem eight_mul_prod_le_prod_add (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 8 * (a * b * c) ≤ (a + b) * (b + c) * (c + a) := by
  nlinarith [mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (c - a)), mul_nonneg hc (sq_nonneg (a - b))]

theorem sq_mul_sq_le_half_fourth_add (a b : ℝ) : a ^ 2 * b ^ 2 ≤ (a ^ 4 + b ^ 4) / 2 := by
  nlinarith [sq_nonneg (a^2 - b^2)]

theorem four_mul_le_pow_four_add_three (x : ℝ) : 4 * x ≤ x ^ 4 + 3 := by
  nlinarith [mul_nonneg (sq_nonneg (x-1)) (add_nonneg (sq_nonneg (x+1)) (by norm_num : (0:ℝ) ≤ 2))]

theorem three_mul_le_cube_add_two (x : ℝ) (hx : 0 ≤ x) : 3 * x ≤ x ^ 3 + 2 := by
  nlinarith [mul_nonneg (sq_nonneg (x-1)) (by linarith : (0:ℝ) ≤ x+2)]

theorem one_sub_sq_le_one_div_one_add_sq (x : ℝ) : 1 - x ^ 2 ≤ 1 / (1 + x ^ 2) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x^2)]

theorem prod_mul_sum_le_sum_sq_mul_sq (a b c : ℝ) : a * b * c * (a + b + c) ≤ a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2 := by
  nlinarith [sq_nonneg (a*b - b*c), sq_nonneg (b*c - c*a), sq_nonneg (c*a - a*b)]

theorem sum_sq_mul_sq_le_sum_fourth (a b c : ℝ) : a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2 ≤ a ^ 4 + b ^ 4 + c ^ 4 := by
  nlinarith [sq_nonneg (a^2 - b^2), sq_nonneg (b^2 - c^2), sq_nonneg (c^2 - a^2)]

theorem cauchy_schwarz_three_dim (a b c d e f : ℝ) : (a * d + b * e + c * f) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) * (d ^ 2 + e ^ 2 + f ^ 2) := by
  nlinarith [sq_nonneg (a * e - b * d), sq_nonneg (a * f - c * d), sq_nonneg (b * f - c * e)]

theorem sq_mul_cyclic_le_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : a ^ 2 * b + b ^ 2 * c + c ^ 2 * a ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  nlinarith [mul_nonneg (sq_nonneg (a-b)) (by linarith : (0:ℝ) ≤ 2*a+b),
    mul_nonneg (sq_nonneg (b-c)) (by linarith : (0:ℝ) ≤ 2*b+c),
    mul_nonneg (sq_nonneg (c-a)) (by linarith : (0:ℝ) ≤ 2*c+a)]

theorem half_add_le_sq_add_sq_div_add (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : (a + b) / 2 ≤ (a ^ 2 + b ^ 2) / (a + b) := by
  have hab : 0 < a + b := by linarith
  rw [le_div_iff₀ hab]
  nlinarith [sq_nonneg (a - b)]

theorem add_le_sq_div_add_sq_div (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a + b ≤ a ^ 2 / b + b ^ 2 / a := by
  rw [div_add_div _ _ hb.ne' ha.ne', le_div_iff₀ (mul_pos hb ha)]
  nlinarith [mul_nonneg (add_pos ha hb).le (sq_nonneg (a-b))]

theorem mul_div_add_le_quarter_add (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a * b / (a + b) ≤ (a + b) / 4 := by
  have h : 0 < a + b := by linarith
  rw [div_le_iff₀ h]
  nlinarith [sq_nonneg (a - b)]

theorem mul_sq_le_cube_third_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a * b ^ 2 ≤ a ^ 3 / 3 + 2 * b ^ 3 / 3 := by
  have h : 0 ≤ (a - b) ^ 2 * (a + 2 * b) := mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith [h]

theorem exp_mul_one_sub_le_one (x : ℝ) : Real.exp x * (1 - x) ≤ 1 := by
  have h := Real.add_one_le_exp (-x)
  have hp : 0 ≤ Real.exp x := (Real.exp_pos x).le
  have h2 : Real.exp x * (-x + 1) ≤ Real.exp x * Real.exp (-x) :=
    mul_le_mul_of_nonneg_left h hp
  have h3 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]; simp
  have h4 : Real.exp x * (1 - x) = Real.exp x * (-x + 1) := by ring
  rw [h4]
  linarith

theorem log_le_div_exp_one (x : ℝ) (hx : 0 < x) : Real.log x ≤ x / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx (Real.exp_pos 1))
  rw [Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  linarith

theorem log_le_two_mul_sqrt_sub_one (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * (Real.sqrt x - 1) := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 := Real.log_sqrt hx.le
  have h2 := Real.log_le_sub_one_of_pos hs
  linarith

theorem cube_div_six_le_exp (x : ℝ) (hx : 0 ≤ x) : x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have h2 := pow_nonneg hx 2
  nlinarith [h, h2, hx, pow_nonneg hx 3]

theorem sqrt_succ_sub_sqrt_le (x : ℝ) (hx : 0 < x) : Real.sqrt (x + 1) - Real.sqrt x ≤ 1 / (2 * Real.sqrt x) := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have ht : Real.sqrt (x + 1) ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
  have hs2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt (x + 1) - Real.sqrt x)]

theorem abs_sqrt_sub_sqrt_le_sqrt_abs_sub (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  apply Real.abs_le_sqrt
  have hx := Real.sq_sqrt ha
  have hy := Real.sq_sqrt hb
  have sa := Real.sqrt_nonneg a
  have sb := Real.sqrt_nonneg b
  have h1 : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt a + Real.sqrt b :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : a - b = (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) := by
    calc a - b = Real.sqrt a ^ 2 - Real.sqrt b ^ 2 := by rw [hx, hy]
      _ = _ := by ring
  have h3 : |a - b| = |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) := by
    rw [h2, abs_mul, abs_of_nonneg (by linarith : 0 ≤ Real.sqrt a + Real.sqrt b)]
  rw [h3, ← sq_abs (Real.sqrt a - Real.sqrt b)]
  nlinarith [abs_nonneg (Real.sqrt a - Real.sqrt b)]

theorem sqrt_le_self_of_one_le (x : ℝ) (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  rw [Real.sqrt_le_iff]
  constructor
  · linarith
  · nlinarith

theorem sqrt_sq_add_sq_le_abs_add_abs (x y : ℝ) : Real.sqrt (x ^ 2 + y ^ 2) ≤ |x| + |y| := by
  rw [Real.sqrt_le_iff]
  constructor
  · exact add_nonneg (abs_nonneg x) (abs_nonneg y)
  · nlinarith [sq_abs x, sq_abs y, mul_nonneg (abs_nonneg x) (abs_nonneg y)]

theorem abs_le_sqrt_sq_add_sq (x y : ℝ) : |x| ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg y]

theorem arith_mean_three_le_sqrt_quadratic (a b c : ℝ) : (a + b + c) / 3 ≤ Real.sqrt ((a ^ 2 + b ^ 2 + c ^ 2) / 3) := by
  have h : ((a + b + c) / 3) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) / 3 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt h)

theorem one_sub_pow_mul_one_add_mul_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : (1 - x) ^ n * (1 + (n : ℝ) * x) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hp : 0 ≤ (1 - x) ^ k := pow_nonneg (by linarith) k
    have h2 : (1 - x) ^ (k + 1) * (1 + ((k + 1 : ℕ) : ℝ) * x)
        = (1 - x) ^ k * (1 + (k : ℝ) * x) - (1 - x) ^ k * (((k : ℝ) + 1) * x ^ 2) := by
      push_cast; ring
    rw [h2]
    have h3 : 0 ≤ (1 - x) ^ k * (((k : ℝ) + 1) * x ^ 2) :=
      mul_nonneg hp (by positivity)
    linarith

theorem mediant_between_div (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) (h : a / b ≤ c / d) : a / b ≤ (a + c) / (b + d) ∧ (a + c) / (b + d) ≤ c / d := by
  have h' : a * d ≤ c * b := (div_le_div_iff₀ hb hd).mp h
  have hbd : 0 < b + d := add_pos hb hd
  constructor
  · rw [div_le_div_iff₀ hb hbd]
    nlinarith
  · rw [div_le_div_iff₀ hbd hd]
    nlinarith

theorem one_add_sum_le_prod_one_add (n : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) : 1 + ∑ i ∈ Finset.range n, x i ≤ ∏ i ∈ Finset.range n, (1 + x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hS : 0 ≤ ∑ i ∈ Finset.range n, x i :=
      Finset.sum_nonneg (fun i _ => hx i)
    have hP1 : 1 ≤ ∏ i ∈ Finset.range n, (1 + x i) := by linarith
    nlinarith [ih, hx n, hS, mul_nonneg (hx n) (sub_nonneg.2 hP1)]

theorem one_sub_sum_le_prod_one_sub (n : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) : 1 - ∑ i ∈ Finset.range n, x i ≤ ∏ i ∈ Finset.range n, (1 - x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hS : 0 ≤ ∑ i ∈ Finset.range n, x i :=
      Finset.sum_nonneg (fun i _ => (hx i).1)
    have h1 := mul_le_mul_of_nonneg_right ih (sub_nonneg.2 (hx n).2)
    have h2 := mul_nonneg hS (hx n).1
    nlinarith

theorem sum_inv_succ_le_card (n : ℕ) : ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ≤ (n : ℝ) := by
  calc ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ≤ ∑ i ∈ Finset.range n, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have h : (0:ℝ) < (i:ℝ) + 1 := by positivity
        rw [div_le_one h]
        have := Nat.cast_nonneg (α := ℝ) i
        linarith
    _ = (n : ℝ) := by simp

theorem sum_half_pow_lt_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i < 2 := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h n]
  have : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  linarith

theorem log_two_bounds : 1 / 2 < Real.log 2 ∧ Real.log 2 < 1 := by
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem exp_one_bounds : 2 < Real.exp 1 ∧ Real.exp 1 < 3 := by
  constructor
  · have h := Real.exp_one_gt_d9
    norm_num at h
    linarith
  · have h := Real.exp_one_lt_d9
    norm_num at h
    linarith

theorem min_sq_le_mul (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (min a b) ^ 2 ≤ a * b := by
  rw [pow_two]
  exact mul_le_mul (min_le_left a b) (min_le_right a b) (le_min ha hb) ha

theorem nat_sq_lt_two_pow (n : ℕ) (h : 5 ≤ n) : n ^ 2 < 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : 2*n+1 ≤ n^2 := by nlinarith
    have h2 : (n+1)^2 = n^2 + 2*n + 1 := by ring
    have h3 : 2^(n+1) = 2^n * 2 := pow_succ 2 n
    rw [h2, h3]
    nlinarith

theorem three_pow_le_factorial (n : ℕ) (h : 7 ≤ n) : 3 ^ n ≤ Nat.factorial n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    calc 3 ^ (n+1) = 3 * 3 ^ n := pow_succ' 3 n
      _ ≤ (n+1) * Nat.factorial n := Nat.mul_le_mul (by omega) ih
      _ = Nat.factorial (n+1) := (Nat.factorial_succ n).symm

theorem two_mul_choose_two_le_sq (n : ℕ) : 2 * Nat.choose n 2 ≤ n ^ 2 := by
  rw [Nat.choose_two_right]
  have h1 : 2 * (n * (n - 1) / 2) ≤ n * (n - 1) := Nat.mul_div_le _ _
  have h2 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  calc 2 * (n * (n - 1) / 2) ≤ n * (n - 1) := h1
    _ ≤ n * n := h2
    _ = n ^ 2 := (pow_two n).symm

theorem nat_cube_lt_two_pow (n : ℕ) (h : 10 ≤ n) : n ^ 3 < 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have a1 : 10 * (n*n) ≤ n * (n*n) := Nat.mul_le_mul_right (n*n) hn
    have a2 : 10 * n ≤ n * n := Nat.mul_le_mul_right n hn
    have h1 : (n+1)^3 ≤ 2 * n^3 := by
      nlinarith [a1, a2]
    have h2 : (2:ℕ)^(n+1) = 2^n * 2 := pow_succ 2 n
    rw [h2]
    omega

theorem choose_le_choose_succ (n k : ℕ) : Nat.choose n k ≤ Nat.choose (n + 1) k := by
  cases k with
  | zero => simp
  | succ j =>
    have h := Nat.choose_succ_succ' n j
    omega

theorem le_fib_succ (n : ℕ) : n ≤ Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · first | decide | simp [Nat.fib_two] | norm_num [Nat.fib_add_two]
    · have h1 := Nat.fib_pos.mpr hk
      have h := Nat.fib_add_two (n := k)
      show k + 1 ≤ Nat.fib (k + 2)
      omega

theorem choose_mul_factorial_le_pow (n k : ℕ) : Nat.choose n k * Nat.factorial k ≤ n ^ k := by
  have h := Nat.descFactorial_le_pow n k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  rw [mul_comm]
  exact h

theorem two_mul_sum_range_le_sq (n : ℕ) : 2 * ∑ i ∈ Finset.range n, i ≤ n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem abs_sub_le_sum_three_abs_sub (a b c d : ℝ) : |a - d| ≤ |a - b| + |b - c| + |c - d| := by
  have h1 := abs_sub_le a c d
  have h2 := abs_sub_le a b c
  linarith

theorem nat_sq_mul_add_mul_sq_le_cube_add_cube (a b : ℕ) : a ^ 2 * b + a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by
  have h : (a:ℤ)^2*b + a*b^2 ≤ a^3 + b^3 := by
    nlinarith [mul_nonneg (by positivity : (0:ℤ) ≤ (a:ℤ) + b) (sq_nonneg ((a:ℤ) - b))]
  exact_mod_cast h

theorem choose_succ_two_le_sq (n : ℕ) : Nat.choose (n + 1) 2 ≤ n ^ 2 := by
  rw [Nat.choose_two_right]
  simp only [Nat.add_sub_cancel]
  apply Nat.div_le_of_le_mul
  rcases n with _ | m
  · simp
  · nlinarith [Nat.zero_le m, Nat.zero_le (m*m)]

theorem inv_succ_sq_le_inv_sub_inv_succ (n : ℕ) (hn : 1 ≤ n) : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
  have hx : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hx0 : (n:ℝ) ≠ 0 := by positivity
  have hx1 : (n:ℝ) + 1 ≠ 0 := by positivity
  have h : 1 / (n:ℝ) - 1 / ((n:ℝ) + 1) = 1 / ((n:ℝ) * ((n:ℝ) + 1)) := by
    field_simp <;> ring
  rw [h]
  apply one_div_le_one_div_of_le
  · positivity
  · nlinarith

theorem one_add_inv_pow_le_exp_one (n : ℕ) : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero]
    exact Real.one_le_exp (by norm_num)
  · have h := Real.add_one_le_exp (1/(n:ℝ))
    have h0 : (0:ℝ) ≤ 1 + 1/(n:ℝ) := by positivity
    have h1 : (1 + 1/(n:ℝ)) ^ n ≤ (Real.exp (1/(n:ℝ))) ^ n :=
      pow_le_pow_left₀ h0 (by linarith) n
    have h2 : (Real.exp (1/(n:ℝ))) ^ n = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      have : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      congr 1
      field_simp
    rw [h2] at h1
    exact h1

theorem one_lt_cyclic_div_add (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 1 < a / (a + b) + b / (b + c) + c / (c + a) := by
  have hs : 0 < a + b + c := by positivity
  have h1 : a / (a + b + c) < a / (a + b) := by
    rw [div_lt_div_iff₀ hs (by positivity)]
    nlinarith [mul_pos ha hc]
  have h2 : b / (a + b + c) < b / (b + c) := by
    rw [div_lt_div_iff₀ hs (by positivity)]
    nlinarith [mul_pos hb ha]
  have h3 : c / (a + b + c) < c / (c + a) := by
    rw [div_lt_div_iff₀ hs (by positivity)]
    nlinarith [mul_pos hc hb]
  have h4 : a / (a + b + c) + b / (a + b + c) + c / (a + b + c) = 1 := by
    field_simp
  linarith

theorem sum_cube_le_nine_mul_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b + c) ^ 3 ≤ 9 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b)),
    mul_nonneg (add_nonneg hb hc) (sq_nonneg (b - c)),
    mul_nonneg (add_nonneg ha hc) (sq_nonneg (a - c)),
    mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (a - b)),
    mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (b - c)),
    mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (a - c))]

theorem mul_add_add_le_sq_add_sq_add_one (a b : ℝ) : a * b + a + b ≤ a ^ 2 + b ^ 2 + 1 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - 1), sq_nonneg (b - 1)]

theorem ab_le_quarter_of_add_eq_one (a b : ℝ) (h : a + b = 1) : a * b ≤ 1 / 4 := by
  have hb : b = 1 - a := by linarith
  subst hb
  nlinarith [sq_nonneg (a - 1/2)]

theorem sqrt_lt_self_of_one_lt (x : ℝ) (hx : 1 < x) : Real.sqrt x < x := by
  have h0 : 0 < x := by linarith
  rw [Real.sqrt_lt' h0]
  nlinarith

theorem cubic_taylor_le_exp (x : ℝ) (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem sum_sq_le_sq_sum_of_nonneg (n : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) : ∑ i ∈ Finset.range n, (x i) ^ 2 ≤ (∑ i ∈ Finset.range n, x i) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hS : 0 ≤ ∑ i ∈ Finset.range k, x i := Finset.sum_nonneg (fun i _ => hx i)
    have := hx k
    nlinarith [mul_nonneg hS this]

theorem sum_inv_sqrt_le_two_sqrt (n : ℕ) : ∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 : 0 < Real.sqrt ((k:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
    have h2 : Real.sqrt (k:ℝ) ≤ Real.sqrt ((k:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
    have h3 : Real.sqrt ((k:ℝ)+1)^2 = (k:ℝ)+1 := Real.sq_sqrt (by positivity)
    have h4 : Real.sqrt (k:ℝ)^2 = k := Real.sq_sqrt (by positivity)
    push_cast
    have h5 : 1 / Real.sqrt ((k:ℝ)+1) ≤ 2 * Real.sqrt ((k:ℝ)+1) - 2 * Real.sqrt (k:ℝ) := by
      rw [div_le_iff₀ h1]
      nlinarith [sq_nonneg (Real.sqrt ((k:ℝ)+1) - Real.sqrt (k:ℝ))]
    linarith

theorem log_succ_le_sum_inv (n : ℕ) : Real.log ((n : ℝ) + 1) ≤ ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h : Real.log ((k:ℝ)+1+1) - Real.log ((k:ℝ)+1) ≤ 1/((k:ℝ)+1) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have := Real.log_le_sub_one_of_pos (x := ((k:ℝ)+1+1)/((k:ℝ)+1)) (by positivity)
      have e : ((k:ℝ)+1+1)/((k:ℝ)+1) - 1 = 1/((k:ℝ)+1) := by
        field_simp <;> ring
      linarith
    push_cast
    linarith

theorem abs_sub_abs_le_abs_add_self (a b : ℝ) : |a| - |b| ≤ |a + b| := by
  rcases abs_cases a with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
  rcases abs_cases b with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
  rcases abs_cases (a + b) with ⟨hab, _⟩ | ⟨hab, _⟩ <;>
  linarith

theorem abs_sub_le_max_of_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |a - b| ≤ max a b := by
  rw [abs_le]
  have h1 := le_max_left a b
  have h2 := le_max_right a b
  constructor <;> linarith

theorem min_add_min_le_min_add (a b c d : ℝ) : min a b + min c d ≤ min (a + c) (b + d) := by
  apply le_min
  · exact add_le_add (min_le_left _ _) (min_le_left _ _)
  · exact add_le_add (min_le_right _ _) (min_le_right _ _)

theorem titu_two_terms (a b x y : ℝ) (hx : 0 < x) (hy : 0 < y) : (a + b) ^ 2 / (x + y) ≤ a ^ 2 / x + b ^ 2 / y := by
  rw [div_add_div _ _ hx.ne' hy.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (a*y - b*x)]

theorem sq_add_sq_sq_le_two_mul_fourth (a b : ℝ) : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by
  nlinarith [sq_nonneg (a^2 - b^2)]

theorem sum_pairs_le_three_of_sum_eq_three (a b c : ℝ) (h : a + b + c = 3) : a * b + b * c + c * a ≤ 3 := by
  have h2 : (a+b+c)^2 = 9 := by rw [h]; norm_num
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a), h2]

theorem one_third_le_sum_sq_of_sum_eq_one (a b c : ℝ) (h : a + b + c = 1) : 1 / 3 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  have hc : c = 1 - a - b := by linarith
  subst hc
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - (1 - a - b)), sq_nonneg (b - (1 - a - b))]

theorem inv_two_mul_sqrt_succ_le_sqrt_succ_sub_sqrt (x : ℝ) (hx : 0 ≤ x) : 1 / (2 * Real.sqrt (x + 1)) ≤ Real.sqrt (x + 1) - Real.sqrt x := by
  have ha : 0 < Real.sqrt (x + 1) := Real.sqrt_pos.mpr (by linarith)
  have ha2 : Real.sqrt (x + 1) ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
  have hb2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt (x + 1) - Real.sqrt x)]

theorem exp_le_one_add_two_mul_of_le_half (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp x ≤ 1 + 2 * x := by
  have h := Real.abs_exp_sub_one_le (x := x) (by rw [abs_of_nonneg h0]; linarith)
  rw [abs_of_nonneg h0] at h
  have h2 := (abs_le.mp h).2
  linarith

theorem log_add_le_log_two_add_log_add_log (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) : Real.log (a + b) ≤ Real.log 2 + Real.log a + Real.log b := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have h : a + b ≤ 2 * a * b := by nlinarith
  calc Real.log (a + b) ≤ Real.log (2 * a * b) := Real.log_le_log (by positivity) h
    _ = Real.log 2 + Real.log a + Real.log b := by
      rw [Real.log_mul, Real.log_mul] <;> positivity

theorem two_le_exp_add_exp_neg (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by
  have h1 := Real.add_one_le_exp x
  have h2 := Real.add_one_le_exp (-x)
  linarith

theorem nat_succ_sq_le_two_mul_sq (n : ℕ) (h : 3 ≤ n) : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by
  have h1 : n * 3 ≤ n * n := Nat.mul_le_mul_left n h
  nlinarith [h1, h]

theorem three_mul_sum_mul_succ_le_cube (n : ℕ) : 3 * ∑ i ∈ Finset.range n, i * (i + 1) ≤ n ^ 3 := by
  have h : ∀ n : ℕ, 3 * ∑ i ∈ Finset.range n, i * (i + 1) + n = n ^ 3 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      nlinarith [ih]
  have := h n
  linarith

theorem four_pow_le_succ_two_mul_centralBinom (n : ℕ) : 4 ^ n ≤ (2 * n + 1) * Nat.choose (2 * n) n := by
  first
    | exact Nat.four_pow_le_two_mul_add_one_mul_central_binom n
    | simpa [Nat.centralBinom_eq_two_mul_choose] using Nat.four_pow_le_two_mul_add_one_mul_central_binom n

theorem pow_self_le_exp_mul_factorial (n : ℕ) : (n : ℝ) ^ n ≤ Real.exp (n : ℝ) * (Nat.factorial n : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (n:ℝ) (Nat.cast_nonneg n) n
  have hf : (0:ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hf] at h
  linarith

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
  have h1 : a * b ≤ ((a + b) / 2) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have h2 : c * d ≤ ((c + d) / 2) ^ 2 := by nlinarith [sq_nonneg (c - d)]
  have hx : 0 ≤ (a + b) / 2 := by positivity
  have hy : 0 ≤ (c + d) / 2 := by positivity
  have h3 : ((a + b) / 2) * ((c + d) / 2) ≤ ((((a + b) / 2) + ((c + d) / 2)) / 2) ^ 2 := by
    nlinarith [sq_nonneg ((a + b) / 2 - (c + d) / 2)]
  have h4 : a * b * (c * d) ≤ ((a + b) / 2) ^ 2 * ((c + d) / 2) ^ 2 :=
    mul_le_mul h1 h2 (mul_nonneg hc hd) (sq_nonneg _)
  have h5 : (((a + b) / 2) * ((c + d) / 2)) ^ 2 ≤ (((((a + b) / 2) + ((c + d) / 2)) / 2) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hx hy) h3 2
  have e1 : ((a + b) / 2) ^ 2 * ((c + d) / 2) ^ 2 = (((a + b) / 2) * ((c + d) / 2)) ^ 2 := by ring
  have e2 : (((((a + b) / 2) + ((c + d) / 2)) / 2) ^ 2) ^ 2 = ((a + b + c + d) / 4) ^ 4 := by ring
  have e3 : a * b * c * d = a * b * (c * d) := by ring
  rw [e3]
  calc a * b * (c * d) ≤ ((a + b) / 2) ^ 2 * ((c + d) / 2) ^ 2 := h4
    _ = (((a + b) / 2) * ((c + d) / 2)) ^ 2 := e1
    _ ≤ (((((a + b) / 2) + ((c + d) / 2)) / 2) ^ 2) ^ 2 := h5
    _ = ((a + b + c + d) / 4) ^ 4 := e2

theorem one_add_half_sub_eighth_sq_le_sqrt (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : 1 + x / 2 - x ^ 2 / 8 ≤ Real.sqrt (1 + x) := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [mul_nonneg (pow_nonneg h0 3) (by linarith : (0:ℝ) ≤ 8 - x)]

theorem cyclic_div_add_lt_two (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a / (a + b) + b / (b + c) + c / (c + a) < 2 := by
  have h1 : 0 < a + b := by linarith
  have h2 : 0 < b + c := by linarith
  have h3 : 0 < c + a := by linarith
  rw [div_add_div _ _ h1.ne' h2.ne', div_add_div _ _ (mul_pos h1 h2).ne' h3.ne', div_lt_iff₀ (mul_pos (mul_pos h1 h2) h3)]
  nlinarith [mul_pos (mul_pos ha ha) hc, mul_pos (mul_pos ha hb) hb, mul_pos (mul_pos hb hc) hc, mul_pos (mul_pos ha hb) hc]

theorem schur_degree_one (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ a * (a - b) * (a - c) + b * (b - a) * (b - c) + c * (c - a) * (c - b) := by
  have key : ∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x →
      0 ≤ x*(x-y)*(x-z)+y*(y-x)*(y-z)+z*(z-x)*(z-y) := by
    intro x y z hz hzy hyx
    have h1 : 0 ≤ (x-y)^2*(x+y-z) := mul_nonneg (sq_nonneg _) (by linarith)
    have h2 : 0 ≤ z*((x-z)*(y-z)) :=
      mul_nonneg hz (mul_nonneg (by linarith) (by linarith))
    nlinarith [h1, h2]
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3 <;>
    first
    | (have := key a b c (by linarith) (by linarith) (by linarith); nlinarith [this])
    | (have := key a c b (by linarith) (by linarith) (by linarith); nlinarith [this])
    | (have := key b a c (by linarith) (by linarith) (by linarith); nlinarith [this])
    | (have := key b c a (by linarith) (by linarith) (by linarith); nlinarith [this])
    | (have := key c a b (by linarith) (by linarith) (by linarith); nlinarith [this])
    | (have := key c b a (by linarith) (by linarith) (by linarith); nlinarith [this])

theorem sq_add_sq_sq_le_add_mul_cube_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a ^ 2 + b ^ 2) ^ 2 ≤ (a + b) * (a ^ 3 + b ^ 3) := by
  have h : 0 ≤ a * b * (a - b) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  nlinarith [h]

theorem eight_ninths_mul_le_prod_add (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 8 / 9 * ((a + b + c) * (a * b + b * c + c * a)) ≤ (a + b) * (b + c) * (c + a) := by
  nlinarith [mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (c - a)), mul_nonneg hc (sq_nonneg (a - b))]

theorem quad_pos_of_disc_neg (a b c x : ℝ) (ha : 0 < a) (h : b ^ 2 < 4 * a * c) : 0 < a * x ^ 2 + b * x + c := by
  by_contra hneg
  push_neg at hneg
  have h1 : a * (a * x ^ 2 + b * x + c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le hneg
  nlinarith [sq_nonneg (2 * a * x + b), h1]

theorem sqrt_le_half_div_add (x t : ℝ) (hx : 0 ≤ x) (ht : 0 < t) : Real.sqrt x ≤ (x / t + t) / 2 := by
  have hs : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx
  have h1 : x / t + t = (x + t * t) / t := by
    field_simp
  have h2 : 2 * Real.sqrt x ≤ x / t + t := by
    rw [h1, le_div_iff₀ ht]
    nlinarith [sq_nonneg (Real.sqrt x - t)]
  linarith

theorem floor_add_le_floor_add_floor_add_one (x y : ℝ) : Int.floor (x + y) ≤ Int.floor x + Int.floor y + 1 := by
  have h1 := Int.floor_le (x + y)
  have h2 := Int.lt_floor_add_one x
  have h3 := Int.lt_floor_add_one y
  have h4 : ((Int.floor (x + y) : ℤ) : ℝ) < ((Int.floor x + Int.floor y + 2 : ℤ) : ℝ) := by
    push_cast
    linarith
  have h5 : Int.floor (x + y) < Int.floor x + Int.floor y + 2 := by
    exact_mod_cast h4
  omega

theorem sum_pow_lt_pow_of_two_le (b n : ℕ) (hb : 2 ≤ b) : ∑ i ∈ Finset.range n, b ^ i < b ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h := Nat.mul_le_mul_left (b ^ k) hb
    nlinarith

theorem two_mul_sub_le_sq_div (a b : ℝ) (hb : 0 < b) : 2 * a - b ≤ a ^ 2 / b := by
  rw [le_div_iff₀ hb]
  nlinarith [sq_nonneg (a - b)]

theorem sqrt_add_three_le (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : Real.sqrt (a + b + c) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c := by
  rw [Real.sqrt_le_iff]
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  have h3 := Real.sq_sqrt hc
  have s1 := Real.sqrt_nonneg a
  have s2 := Real.sqrt_nonneg b
  have s3 := Real.sqrt_nonneg c
  constructor
  · positivity
  · nlinarith [mul_nonneg s1 s2, mul_nonneg s2 s3, mul_nonneg s1 s3]

theorem three_mul_prod_div_le_third_sum (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 * (a * b * c) / (a * b + b * c + c * a) ≤ (a + b + c) / 3 := by
  have hpos : 0 < a * b + b * c + c * a := by positivity
  rw [div_le_iff₀ hpos]
  nlinarith [mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (c - a)), mul_nonneg hc.le (sq_nonneg (a - b))]

theorem third_sum_le_sq_sum_div_sum (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : (a + b + c) / 3 ≤ (a ^ 2 + b ^ 2 + c ^ 2) / (a + b + c) := by
  have hs : 0 < a + b + c := by positivity
  rw [le_div_iff₀ hs]
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

theorem abs_add_le_two_mul_max_abs (a b : ℝ) : |a + b| ≤ 2 * max |a| |b| := by
  calc |a + b| ≤ |a| + |b| := abs_add_le a b
    _ ≤ max |a| |b| + max |a| |b| := add_le_add (le_max_left _ _) (le_max_right _ _)
    _ = 2 * max |a| |b| := by ring

theorem two_mul_cross_le_sum_sq (x y z : ℝ) : 2 * (x * y + y * z - z * x) ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
  nlinarith [sq_nonneg (x - y + z)]

theorem nat_add_le_mul_add_one (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ a * b + 1 := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hb
  nlinarith [Nat.zero_le (x*y)]

theorem max_sq_le_sq_add_sq (a b : ℝ) : (max a b) ^ 2 ≤ a ^ 2 + b ^ 2 := by
  rcases max_choice a b with h | h <;> rw [h] <;> nlinarith [sq_nonneg a, sq_nonneg b]

theorem sqrt_two_bounds : 7 / 5 < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 := by
  constructor
  · rw [show (7:ℝ)/5 = Real.sqrt ((7/5)^2) by
      rw [Real.sqrt_sq]; norm_num]
    apply Real.sqrt_lt_sqrt
    · norm_num
    · norm_num
  · rw [show (3:ℝ)/2 = Real.sqrt ((3/2)^2) by
      rw [Real.sqrt_sq]; norm_num]
    apply Real.sqrt_lt_sqrt
    · norm_num
    · norm_num

theorem pow_one_add_le_one_add_mul (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : (1 + x) ^ n ≤ 1 + ((2 : ℝ) ^ n - 1) * x := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h2 : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
    have h3 : 0 ≤ ((2:ℝ)^k - 1) * x * (1 - x) :=
      mul_nonneg (mul_nonneg (by linarith) h0) (by linarith)
    calc (1+x)^(k+1) = (1+x)^k * (1+x) := pow_succ _ _
      _ ≤ (1 + ((2:ℝ)^k-1)*x) * (1+x) := by
        apply mul_le_mul_of_nonneg_right ih; linarith
      _ ≤ _ := by rw [pow_succ]; nlinarith [h3]

theorem exp_neg_le_inv_one_add (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  have h : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hpos : 0 < 1 + x := by linarith
  have h2 : 1 / Real.exp x ≤ 1 / (1 + x) := one_div_le_one_div_of_le hpos h
  have h3 : Real.exp (-x) = 1 / Real.exp x := by
    rw [Real.exp_neg, one_div]
  rw [h3]
  exact h2

theorem nat_mul_log_le_mul_sub_one (n : ℕ) (x : ℝ) (hx : 0 < x) : (n : ℝ) * Real.log x ≤ (n : ℝ) * (x - 1) := by
  exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) (Nat.cast_nonneg n)

theorem fib_succ_mul_fib_succ_le_fib_add_succ (m n : ℕ) : Nat.fib (m + 1) * Nat.fib (n + 1) ≤ Nat.fib (m + n + 1) := by
  rw [Nat.fib_add]
  exact Nat.le_add_left _ _

theorem nat_two_mul_le_sq (n : ℕ) (h : 2 ≤ n) : 2 * n ≤ n ^ 2 := by
  nlinarith [h, Nat.zero_le n]

theorem add_le_one_add_mul_of_le_one (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ha1 : a ≤ 1) (hb1 : b ≤ 1) : a + b ≤ 1 + a * b := by
  nlinarith [mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hb1)]

theorem two_abs_le_one_add_sq (x : ℝ) : 2 * |x| ≤ 1 + x ^ 2 := by
  have h := sq_nonneg (|x| - 1)
  have h2 := sq_abs x
  nlinarith

theorem two_mul_sq_le_fourth_add_one (x : ℝ) : 2 * x ^ 2 ≤ x ^ 4 + 1 := by
  nlinarith [sq_nonneg (x ^ 2 - 1)]

theorem nat_succ_lt_two_pow_of_two_le (n : ℕ) (h : 2 ≤ n) : n + 1 < 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    omega

theorem harmonic_three_le_arith_three (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 / (1 / a + 1 / b + 1 / c) ≤ (a + b + c) / 3 := by
  have hab : 0 < a * b + b * c + c * a := by positivity
  have h : 3 / (1 / a + 1 / b + 1 / c) = 3 * a * b * c / (a * b + b * c + c * a) := by
    field_simp <;> ring
  rw [h, div_le_div_iff₀ hab (by norm_num : (0:ℝ) < 3)]
  nlinarith [mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (c - a)), mul_nonneg hc.le (sq_nonneg (a - b))]

theorem two_div_mul_le_inv_sq_add_inv_sq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 / (a * b) ≤ 1 / a ^ 2 + 1 / b ^ 2 := by
  have h : 1/a^2 + 1/b^2 - 2/(a*b) = (1/a - 1/b)^2 := by
    field_simp <;> ring
  nlinarith [sq_nonneg (1/a - 1/b)]

theorem two_mul_mul_le_sq_mul_sq_add_one (a b : ℝ) : 2 * a * b ≤ a ^ 2 * b ^ 2 + 1 := by
  nlinarith [sq_nonneg (a*b - 1)]

theorem lagrange_sub_sq_le (a b c d : ℝ) : (a * d - b * c) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a*c + b*d)]

theorem cyclic_four_le_sum_sq (a b c d : ℝ) : a * b + b * c + c * d + d * a ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - d), sq_nonneg (d - a)]

theorem eight_mul_mul_le_succ_mul_succ_mul_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 8 * a * b ≤ (a + 1) * (b + 1) * (a + b) := by
  nlinarith [mul_nonneg ha (sq_nonneg (b-1)), mul_nonneg hb (sq_nonneg (a-1)), sq_nonneg (a-b)]

theorem add_inv_le_neg_two (x : ℝ) (hx : x < 0) : x + 1 / x ≤ -2 := by
  have hne : x ≠ 0 := hx.ne
  have h : x + 1 / x + 2 = (x + 1) ^ 2 / x := by
    first
      | (field_simp; ring)
      | field_simp
  have h2 : (x + 1) ^ 2 / x ≤ 0 := div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hx.le
  linarith

theorem sum_le_cyclic_sq_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a + b + c ≤ a ^ 2 / b + b ^ 2 / c + c ^ 2 / a := by
  have h1 : 2*a - b ≤ a^2/b := by
    rw [le_div_iff₀ hb]; nlinarith [sq_nonneg (a-b)]
  have h2 : 2*b - c ≤ b^2/c := by
    rw [le_div_iff₀ hc]; nlinarith [sq_nonneg (b-c)]
  have h3 : 2*c - a ≤ c^2/a := by
    rw [le_div_iff₀ ha]; nlinarith [sq_nonneg (c-a)]
  linarith

theorem six_le_sum_div_add (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 6 ≤ (a + b) / c + (b + c) / a + (c + a) / b := by
  have key : (a+b)/c + (b+c)/a + (c+a)/b - 6 = (a*(b-c)^2 + b*(c-a)^2 + c*(a-b)^2)/(a*b*c) := by
    field_simp
    ring
  have h : 0 ≤ (a*(b-c)^2 + b*(c-a)^2 + c*(a-b)^2)/(a*b*c) := by positivity
  linarith

theorem sum_pairs_le_third_of_sum_eq_one (a b c : ℝ) (h : a + b + c = 1) : a * b + b * c + c * a ≤ 1 / 3 := by
  have hc : c = 1 - a - b := by linarith
  subst hc
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - (1 - a - b)), sq_nonneg ((1 - a - b) - a)]

theorem prod_le_one_twenty_seventh_of_sum_eq_one (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) : a * b * c ≤ 1 / 27 := by
  have hc' : c = 1 - a - b := by linarith
  subst hc'
  nlinarith [mul_nonneg ha (sq_nonneg (b - (1 - a - b))), mul_nonneg hb (sq_nonneg (a - (1 - a - b))), mul_nonneg hc (sq_nonneg (a - b)), sq_nonneg (a - b), sq_nonneg (a - (1 - a - b)), sq_nonneg (b - (1 - a - b))]

theorem half_le_sq_add_sq_of_add_eq_one (a b : ℝ) (h : a + b = 1) : 1 / 2 ≤ a ^ 2 + b ^ 2 := by
  have hb : b = 1 - a := by linarith
  subst hb
  nlinarith [sq_nonneg (a - 1/2)]

theorem three_quarter_sq_le_sq_add_mul_add_sq (x y : ℝ) : 3 / 4 * (x + y) ^ 2 ≤ x ^ 2 + x * y + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

theorem half_sq_add_sq_le_sq_sub_mul_add_sq (x y : ℝ) : (x ^ 2 + y ^ 2) / 2 ≤ x ^ 2 - x * y + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

theorem six_mul_prod_le_sum_sq_mul_add (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 6 * (a * b * c) ≤ a ^ 2 * (b + c) + b ^ 2 * (c + a) + c ^ 2 * (a + b) := by
  nlinarith [mul_nonneg ha (sq_nonneg (b-c)), mul_nonneg hb (sq_nonneg (c-a)), mul_nonneg hc (sq_nonneg (a-b))]

theorem nine_mul_prod_le_sum_mul_sum_sq (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 9 * (a * b * c) ≤ (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (a - b)),
    mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (b - c)),
    mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (c - a)),
    mul_nonneg ha (sq_nonneg (b - c)),
    mul_nonneg hb (sq_nonneg (a - c)),
    mul_nonneg hc (sq_nonneg (a - b))]

theorem mul_sum_le_sum_sq_four (a b c d : ℝ) : a * (b + c + d) ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  nlinarith [sq_nonneg (a - (b + c + d) / 2), sq_nonneg (b - c), sq_nonneg (c - d), sq_nonneg (b - d), sq_nonneg (b + c + d)]

theorem nat_sq_sum_three_le (a b c : ℕ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  have h : ((a:ℤ) + b + c) ^ 2 ≤ 3 * ((a:ℤ) ^ 2 + (b:ℤ) ^ 2 + (c:ℤ) ^ 2) := by
    nlinarith [sq_nonneg ((a:ℤ) - b), sq_nonneg ((b:ℤ) - c), sq_nonneg ((c:ℤ) - a)]
  exact_mod_cast h

theorem nat_two_mul_add_one_le_three_pow (n : ℕ) : 2 * n + 1 ≤ 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 0 < 3 ^ n := by positivity
    rw [pow_succ]
    omega

theorem fib_succ_le_two_pow (n : ℕ) : Nat.fib (n + 1) ≤ 2 ^ n := by
  have h : ∀ n : ℕ, Nat.fib (n + 1) ≤ 2 ^ n ∧ Nat.fib (n + 2) ≤ 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp [Nat.fib_two]
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨h2, ?_⟩
      have e : Nat.fib (k + 1 + 2) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      rw [e]
      have p1 : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
      have p2 : 2 ^ (k + 1 + 1) = 2 ^ k * 2 * 2 := by
        rw [pow_succ, pow_succ]
      omega
  exact (h n).1

theorem sum_factorial_le_factorial (n : ℕ) : ∑ i ∈ Finset.range n, Nat.factorial i ≤ Nat.factorial n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have h : k.factorial + k.factorial ≤ (k+1).factorial := by
        rw [Nat.factorial_succ]
        nlinarith [Nat.factorial_pos k]
      omega

theorem two_pow_mul_factorial_le_factorial_two_mul (n : ℕ) : 2 ^ n * Nat.factorial n ≤ Nat.factorial (2 * n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : 2*(k+1) = 2*k+1+1 := by ring
    rw [h, Nat.factorial_succ (2*k+1), Nat.factorial_succ (2*k), Nat.factorial_succ k, pow_succ]
    have h1 := Nat.mul_le_mul_left (2*(k+1)) ih
    have h2 : 2*(k+1)*(2*k).factorial ≤ (2*k+1+1)*(2*k+1)*(2*k).factorial :=
      Nat.mul_le_mul_right _ (by nlinarith)
    nlinarith [h1, h2]

theorem sum_inv_factorial_lt_three (n : ℕ) : ∑ i ∈ Finset.range n, 1 / (Nat.factorial i : ℝ) < 3 := by
  have key : ∀ k : ℕ, ∑ i ∈ Finset.range (k+1), 1 / (Nat.factorial i : ℝ) ≤ 3 - 2 / ((Nat.factorial (k+1) : ℕ) : ℝ) := by
    intro k
    induction k with
    | zero => norm_num [Finset.sum_range_succ]
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.factorial_succ (k+1)]
      have hpos : (0:ℝ) < ((Nat.factorial (k+1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.factorial_pos _
      push_cast
      have hk : (0:ℝ) ≤ (k:ℝ) * ((Nat.factorial (k+1) : ℕ) : ℝ) :=
        mul_nonneg (Nat.cast_nonneg k) hpos.le
      have h3 : 2 / (((k:ℝ)+1+1) * ((Nat.factorial (k+1) : ℕ) : ℝ)) ≤ 1 / ((Nat.factorial (k+1) : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hpos]
        nlinarith
      have h4 : 2 / ((Nat.factorial (k+1) : ℕ) : ℝ) = 2 * (1 / ((Nat.factorial (k+1) : ℕ) : ℝ)) := by
        ring
      linarith
  cases n with
  | zero => simp
  | succ m =>
    have h := key m
    have hpos : (0:ℝ) < 2 / ((Nat.factorial (m+1) : ℕ) : ℝ) := by
      have : (0:ℝ) < ((Nat.factorial (m+1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.factorial_pos _
      positivity
    linarith

theorem one_add_inv_pow_lt_three (n : ℕ) : (1 + 1 / (n : ℝ)) ^ n < 3 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have h1 : (1 + 1/(n:ℝ)) ≤ Real.exp (1/(n:ℝ)) := by
      linarith [Real.add_one_le_exp (1/(n:ℝ))]
    have h0 : 0 ≤ 1 + 1/(n:ℝ) := by positivity
    calc (1+1/(n:ℝ))^n ≤ (Real.exp (1/(n:ℝ)))^n := pow_le_pow_left₀ h0 h1 n
      _ = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp
      _ < 3 := by
        have := Real.exp_one_lt_d9
        linarith

theorem one_add_div_pow_le_exp (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : (1 + x / (n : ℝ)) ^ n ≤ Real.exp x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero]
    exact Real.one_le_exp hx
  · have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have h1 : 0 ≤ 1 + x / (n:ℝ) := by positivity
    have h2 : 1 + x / (n:ℝ) ≤ Real.exp (x / (n:ℝ)) := by
      have := Real.add_one_le_exp (x / (n:ℝ))
      linarith
    calc (1 + x / (n:ℝ)) ^ n ≤ (Real.exp (x / (n:ℝ))) ^ n := pow_le_pow_left₀ h1 h2 n
      _ = Real.exp x := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp

theorem one_sub_inv_pow_le_exp_neg_one (n : ℕ) (hn : 1 ≤ n) : (1 - 1 / (n : ℝ)) ^ n ≤ Real.exp (-1) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (n:ℝ) ≠ 0 := by
    have : (0:ℝ) < n := by linarith
    exact ne_of_gt this
  have h0 : 0 ≤ 1 - 1/(n:ℝ) := by
    have : 1/(n:ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hn1
    linarith
  have h1 : 1 - 1/(n:ℝ) ≤ Real.exp (-(1/(n:ℝ))) := by
    have := Real.add_one_le_exp (-(1/(n:ℝ)))
    linarith
  calc (1 - 1/(n:ℝ))^n ≤ (Real.exp (-(1/(n:ℝ))))^n := pow_le_pow_left₀ h0 h1 n
    _ = Real.exp (-1) := by
      rw [← Real.exp_nat_mul]
      congr 1
      rw [mul_neg, mul_one_div_cancel hn']

theorem mul_exp_neg_le_exp_neg_one (x : ℝ) : x * Real.exp (-x) ≤ Real.exp (-1) := by
  have h := Real.add_one_le_exp (x - 1)
  have h2 : Real.exp (-1) = Real.exp (x - 1) * Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

theorem two_mul_exp_half_add_le (x y : ℝ) : 2 * Real.exp ((x + y) / 2) ≤ Real.exp x + Real.exp y := by
  have h1 : Real.exp ((x + y) / 2) = Real.exp (x / 2) * Real.exp (y / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp y = Real.exp (y / 2) * Real.exp (y / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2, h3]
  nlinarith [sq_nonneg (Real.exp (x / 2) - Real.exp (y / 2))]

theorem mean_log_le_log_arith_mean (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : (Real.log a + Real.log b) / 2 ≤ Real.log ((a + b) / 2) := by
  have h1 : a*b ≤ ((a+b)/2)^2 := by nlinarith [sq_nonneg (a-b)]
  have h2 : Real.log (a*b) ≤ Real.log (((a+b)/2)^2) := Real.log_le_log (mul_pos ha hb) h1
  rw [Real.log_mul ha.ne' hb.ne', Real.log_pow] at h2
  push_cast at h2
  linarith

theorem log_succ_sub_log_bounds (x : ℝ) (hx : 0 < x) : 1 / (x + 1) ≤ Real.log (x + 1) - Real.log x ∧ Real.log (x + 1) - Real.log x ≤ 1 / x := by
  have hx1 : x + 1 ≠ 0 := by positivity
  have h1 := Real.log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
  rw [Real.log_div hx1 hx.ne'] at h1
  have h2 := Real.log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
  rw [Real.log_div hx.ne' hx1] at h2
  have e1 : (x+1)/x - 1 = 1/x := by
    field_simp <;> ring
  have e2 : x/(x+1) - 1 = -(1/(x+1)) := by
    field_simp <;> ring
  constructor <;> linarith

theorem sum_inv_succ_le_one_add_log (n : ℕ) (hn : 1 ≤ n) : ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_range_succ]
    have hpos : (0:ℝ) < n := Nat.cast_pos.mpr hn
    have h := Real.one_sub_inv_le_log_of_pos (x := (((n:ℝ)+1)/n)) (by positivity)
    have hl : Real.log (((n:ℝ)+1)/n) = Real.log ((n:ℝ)+1) - Real.log n :=
      Real.log_div (by positivity) (ne_of_gt hpos)
    have h2 : 1 - ((((n:ℝ)+1)/n))⁻¹ = 1/((n:ℝ)+1) := by
      rw [inv_div]
      field_simp <;> ring
    push_cast
    linarith

theorem sqrt_one_add_le_one_add_half (x : ℝ) (hx : -1 ≤ x) : Real.sqrt (1 + x) ≤ 1 + x / 2 := by
  rw [Real.sqrt_le_iff]
  constructor
  · linarith
  · nlinarith [sq_nonneg x]

theorem floor_two_mul_le_two_mul_floor_add_one (x : ℝ) : Int.floor (2 * x) ≤ 2 * Int.floor x + 1 := by
  have h := Int.lt_floor_add_one x
  have h2 : Int.floor (2 * x) < 2 * Int.floor x + 2 := by
    rw [Int.floor_lt]
    push_cast
    linarith
  omega

theorem min_le_sqrt_mul_le_max (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : min a b ≤ Real.sqrt (a * b) ∧ Real.sqrt (a * b) ≤ max a b := by
  have hm : 0 ≤ min a b := le_min ha hb
  have hM : 0 ≤ max a b := le_trans ha (le_max_left a b)
  constructor
  · have h1 : min a b * min a b ≤ a * b :=
      mul_le_mul (min_le_left a b) (min_le_right a b) hm ha
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul_self hm] at h2
    exact h2
  · have h1 : a * b ≤ max a b * max a b :=
      mul_le_mul (le_max_left a b) (le_max_right a b) hb hM
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul_self hM] at h2
    exact h2

theorem add_le_sqrt_two_of_sq_add_sq_eq_one (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : x + y ≤ Real.sqrt 2 := by
  have h2 : (x + y) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (x - y)]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt h2)

theorem mul_le_half_of_sq_add_sq_eq_one (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : x * y ≤ 1 / 2 := by
  nlinarith [sq_nonneg (x - y)]

theorem four_le_add_four_div (x : ℝ) (hx : 0 < x) : 4 ≤ x + 4 / x := by
  have h : 4 - x ≤ 4 / x := by
    rw [le_div_iff₀ hx]
    nlinarith [sq_nonneg (x-2)]
  linarith

theorem three_le_add_inv_sub_one (x : ℝ) (hx : 1 < x) : 3 ≤ x + 1 / (x - 1) := by
  have hy : 0 < x - 1 := by linarith
  have h : 3 - x ≤ 1 / (x - 1) := by
    rw [le_div_iff₀ hy]
    nlinarith [sq_nonneg (x - 2)]
  linarith

theorem sq_mul_one_sub_le_four_twentyseventh (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ^ 2 * (1 - x) ≤ 4 / 27 := by
  have h : 0 ≤ (x - 2/3)^2 * (x + 1/3) := by
    apply mul_nonneg (sq_nonneg _)
    linarith
  nlinarith [h]

theorem sq_le_self_iff_mem_Icc (x : ℝ) : x ^ 2 ≤ x ↔ 0 ≤ x ∧ x ≤ 1 := by
  constructor
  · intro h
    constructor
    · by_contra h1
      push_neg at h1
      nlinarith [sq_nonneg x]
    · by_contra h2
      push_neg at h2
      nlinarith [mul_pos (sub_pos.2 h2) (lt_trans zero_lt_one h2)]
  · intro h
    nlinarith [mul_nonneg h.1 (sub_nonneg.2 h.2)]

theorem trisection_points_strict_between (a b : ℝ) (h : a < b) : a < (2 * a + b) / 3 ∧ (2 * a + b) / 3 < (a + 2 * b) / 3 ∧ (a + 2 * b) / 3 < b := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem abs_add_abs_le_abs_add_add_abs_sub (a b : ℝ) : |a| + |b| ≤ |a + b| + |a - b| := by
  rcases abs_cases a with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
  rcases abs_cases b with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
  rcases abs_cases (a + b) with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
  rcases abs_cases (a - b) with ⟨h4, h4'⟩ | ⟨h4, h4'⟩ <;>
  linarith

theorem sq_le_abs_of_abs_le_one (x : ℝ) (h : |x| ≤ 1) : x ^ 2 ≤ |x| := by
  rw [← sq_abs x]
  nlinarith [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr h), abs_nonneg x]

theorem four_mul_mul_le_sq_of_root (a b c x : ℝ) (h : a * x ^ 2 + b * x + c = 0) : 4 * a * c ≤ b ^ 2 := by
  have h2 : b ^ 2 - 4 * a * c = (2 * a * x + b) ^ 2 := by
    linear_combination (-4 * a) * h
  nlinarith [sq_nonneg (2 * a * x + b)]

theorem sub_sq_div_le_quadratic (a b c x : ℝ) (ha : 0 < a) : c - b ^ 2 / (4 * a) ≤ a * x ^ 2 + b * x + c := by
  have h : -(a*x^2+b*x) ≤ b^2/(4*a) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2*a*x+b)]
  linarith

theorem sum_mul_le_half_sum_sq_add_sum_sq (n : ℕ) (x y : ℕ → ℝ) : ∑ i ∈ Finset.range n, x i * y i ≤ ((∑ i ∈ Finset.range n, (x i) ^ 2) + ∑ i ∈ Finset.range n, (y i) ^ 2) / 2 := by
  have h : ∀ i ∈ Finset.range n, x i * y i ≤ ((x i)^2 + (y i)^2)/2 := by
    intro i _
    nlinarith [sq_nonneg (x i - y i)]
  calc ∑ i ∈ Finset.range n, x i * y i ≤ ∑ i ∈ Finset.range n, ((x i)^2 + (y i)^2)/2 := Finset.sum_le_sum h
    _ = ((∑ i ∈ Finset.range n, (x i) ^ 2) + ∑ i ∈ Finset.range n, (y i) ^ 2) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]

theorem pow_add_pow_mul_add_le_two_mul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) : (x ^ n + y ^ n) * (x + y) ≤ 2 * (x ^ (n + 1) + y ^ (n + 1)) := by
  have h : 0 ≤ (x^n - y^n) * (x - y) := by
    rcases le_total x y with hxy | hxy
    · have : x^n ≤ y^n := pow_le_pow_left₀ hx hxy n
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have : y^n ≤ x^n := pow_le_pow_left₀ hy hxy n
      exact mul_nonneg (by linarith) (by linarith)
  rw [pow_succ, pow_succ]
  nlinarith [h]

theorem add_pow_succ_le_two_pow_mul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) : (x + y) ^ (n + 1) ≤ 2 ^ n * (x ^ (n + 1) + y ^ (n + 1)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have key : x * y ^ (n + 1) + y * x ^ (n + 1) ≤ x * x ^ (n + 1) + y * y ^ (n + 1) := by
      rcases le_total x y with h | h
      · have h2 := pow_le_pow_left₀ hx h (n + 1)
        nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h2)]
      · have h2 := pow_le_pow_left₀ hy h (n + 1)
        nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h2)]
    have h3 := mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) n) (sub_nonneg.2 key)
    have eq : 2 ^ (n + 1) * (x ^ (n + 1 + 1) + y ^ (n + 1 + 1)) - (x + y) * (2 ^ n * (x ^ (n + 1) + y ^ (n + 1)))
        = 2 ^ n * (x * x ^ (n + 1) + y * y ^ (n + 1) - (x * y ^ (n + 1) + y * x ^ (n + 1))) := by
      ring
    calc (x + y) ^ (n + 1 + 1) = (x + y) * (x + y) ^ (n + 1) := by ring
      _ ≤ (x + y) * (2 ^ n * (x ^ (n + 1) + y ^ (n + 1))) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ 2 ^ (n + 1) * (x ^ (n + 1 + 1) + y ^ (n + 1 + 1)) := by
          linarith [h3, eq]

theorem one_sub_pow_le_mul_one_sub (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : 1 - x ^ n ≤ (n : ℝ) * (1 - x) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk : x ^ k ≤ 1 := pow_le_one₀ h0 h1
    have h2 : x^k * (1 - x) ≤ 1 * (1 - x) := mul_le_mul_of_nonneg_right hk (by linarith)
    push_cast
    rw [pow_succ]
    nlinarith

theorem abs_pow_sub_pow_le_mul_abs_sub (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (n : ℕ) : |a ^ n - b ^ n| ≤ (n : ℝ) * |a - b| := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : a^(k+1) - b^(k+1) = a*(a^k - b^k) + b^k*(a-b) := by ring
    rw [h]
    have h1 : |a*(a^k-b^k)| ≤ |a^k - b^k| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) ha
    have h2 : |b^k*(a-b)| ≤ |a-b| := by
      rw [abs_mul, abs_pow]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hb)
    have e1 := le_abs_self (a*(a^k-b^k))
    have e2 := neg_abs_le (a*(a^k-b^k))
    have e3 := le_abs_self (b^k*(a-b))
    have e4 := neg_abs_le (b^k*(a-b))
    rw [abs_le]
    push_cast
    constructor <;> nlinarith

theorem cube_arith_mean_le_arith_mean_cube (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : ((a + b) / 2) ^ 3 ≤ (a ^ 3 + b ^ 3) / 2 := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

theorem titu_three_terms (a b c x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (a + b + c) ^ 2 / (x + y + z) ≤ a ^ 2 / x + b ^ 2 / y + c ^ 2 / z := by
  have key : ∀ u v p q : ℝ, 0 < p → 0 < q →
      (u + v) ^ 2 / (p + q) ≤ u ^ 2 / p + v ^ 2 / q := by
    intro u v p q hp hq
    have h : u ^ 2 / p + v ^ 2 / q - (u + v) ^ 2 / (p + q)
        = (u * q - v * p) ^ 2 / (p * q * (p + q)) := by
      field_simp
      ring
    have h2 : 0 ≤ (u * q - v * p) ^ 2 / (p * q * (p + q)) := by positivity
    linarith
  have h1 := key (a + b) c (x + y) z (by positivity) hz
  have h2 := key a b x y hx hy
  have e1 : a + b + c = (a + b) + c := rfl
  have e2 : x + y + z = (x + y) + z := rfl
  rw [e2]
  linarith

theorem schur_product_form (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b - c) * (b + c - a) * (c + a - b) ≤ a * b * c := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;> rcases le_total a c with h3 | h3 <;>
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3),
    mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3),
    sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c),
    mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg ha hc,
    sub_nonneg.2 h1, sub_nonneg.2 h2, sub_nonneg.2 h3]

theorem two_div_one_add_mul_le_inv_one_add_sq_add (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 1 ≤ x * y) : 2 / (1 + x * y) ≤ 1 / (1 + x ^ 2) + 1 / (1 + y ^ 2) := by
  have h1 : (1 + x ^ 2) ≠ 0 := by positivity
  have h2 : (1 + y ^ 2) ≠ 0 := by positivity
  have h3 : (1 + x * y) ≠ 0 := by
    have : 0 ≤ x * y := mul_nonneg hx hy
    linarith
  have key : 1 / (1 + x ^ 2) + 1 / (1 + y ^ 2) - 2 / (1 + x * y)
      = (x * y - 1) * (x - y) ^ 2 / ((1 + x ^ 2) * (1 + y ^ 2) * (1 + x * y)) := by
    field_simp
    ring
  have hpos : 0 ≤ (x * y - 1) * (x - y) ^ 2 / ((1 + x ^ 2) * (1 + y ^ 2) * (1 + x * y)) := by
    apply div_nonneg
    · exact mul_nonneg (sub_nonneg.2 hxy) (sq_nonneg _)
    · have : 0 ≤ x * y := mul_nonneg hx hy
      have a : 0 < 1 + x ^ 2 := by positivity
      have b : 0 < 1 + y ^ 2 := by positivity
      have c : 0 < 1 + x * y := by linarith
      exact (mul_pos (mul_pos a b) c).le
  linarith

theorem one_le_sq_sum_div_pairs (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 1 ≤ (a ^ 2 + b ^ 2 + c ^ 2) / (a * b + b * c + c * a) := by
  have h : 0 < a * b + b * c + c * a := by positivity
  rw [one_le_div h]
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem one_add_sqrt_mul_sq_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (1 + Real.sqrt (a * b)) ^ 2 ≤ (1 + a) * (1 + b) := by
  have hs : 0 ≤ Real.sqrt (a * b) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt (mul_nonneg ha hb)
  have key : 2 * Real.sqrt (a * b) ≤ a + b := by
    by_contra h
    push_neg at h
    have h1 : 0 < 2 * Real.sqrt (a * b) - (a + b) := by linarith
    have h2 : 0 < 2 * Real.sqrt (a * b) + (a + b) := by linarith
    have h3 := mul_pos h1 h2
    nlinarith [sq_nonneg (a - b)]
  nlinarith [key, hs2]

theorem nat_mul_succ_le_two_pow_succ (n : ℕ) : n * (n + 1) ≤ 2 ^ (n + 1) := by
  have h : ∀ m : ℕ, (m+2)*(m+3) ≤ 2^(m+3) := by
    intro m
    induction m with
    | zero => norm_num
    | succ k ih =>
      have e : 2^(k+1+3) = 2*2^(k+3) := by ring
      rw [e]
      nlinarith
  rcases n with _ | _ | m
  · norm_num
  · norm_num
  · exact h m

theorem sum_fib_lt_fib_succ (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib i < Nat.fib (n + 1) := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, Nat.fib i + 1 = Nat.fib (n+1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      show _ = Nat.fib (k+2)
      have h2 := Nat.fib_add_two (n := k)
      omega
  have := h n
  omega

theorem sum_sqrt_le_card_mul_sqrt (n : ℕ) : ∑ i ∈ Finset.range n, Real.sqrt (i : ℝ) ≤ (n : ℝ) * Real.sqrt (n : ℝ) := by
  have h : ∑ i ∈ Finset.range n, Real.sqrt (i : ℝ) ≤ (Finset.range n).card • Real.sqrt (n : ℝ) :=
    Finset.sum_le_card_nsmul _ _ _ (fun i hi => Real.sqrt_le_sqrt (by exact_mod_cast (Finset.mem_range.mp hi).le))
  rw [Finset.card_range, nsmul_eq_mul] at h
  exact h

theorem max_add_le_max_add_max (a b c d : ℝ) : max (a + c) (b + d) ≤ max a b + max c d := by
  apply max_le
  · exact add_le_add (le_max_left a b) (le_max_left c d)
  · exact add_le_add (le_max_right a b) (le_max_right c d)

theorem abs_convex_comb_le (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : |t * a + (1 - t) * b| ≤ t * |a| + (1 - t) * |b| := by
  have h2 : (0:ℝ) ≤ 1 - t := by linarith
  calc |t * a + (1 - t) * b| ≤ |t * a| + |(1 - t) * b| := by
        first
          | exact abs_add_le _ _
          | exact abs_add _ _
    _ = t * |a| + (1 - t) * |b| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h2]

theorem add_div_add_le_max_div (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) : (a + c) / (b + d) ≤ max (a / b) (c / d) := by
  have h1 : a / b ≤ max (a / b) (c / d) := le_max_left _ _
  have h2 : c / d ≤ max (a / b) (c / d) := le_max_right _ _
  rw [div_le_iff₀ hb] at h1
  rw [div_le_iff₀ hd] at h2
  rw [div_le_iff₀ (add_pos hb hd)]
  nlinarith

theorem sqrt_sq_add_le_add_div (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) : Real.sqrt (a ^ 2 + b) ≤ a + b / (2 * a) := by
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · have h : 2 * a * (b / (2 * a)) = b := by
      field_simp
    nlinarith [sq_nonneg (b / (2 * a))]

theorem mul_exp_one_le_exp (x : ℝ) : Real.exp 1 * x ≤ Real.exp x := by
  have h := Real.add_one_le_exp (x - 1)
  have hx : Real.exp x = Real.exp (x - 1) * Real.exp 1 := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp 1 * x ≤ Real.exp 1 * Real.exp (x - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 1).le
  rw [hx]
  linarith [mul_comm (Real.exp 1) (Real.exp (x - 1))]

theorem log_le_sqrt (x : ℝ) (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx.le
  have h2 : Real.log (Real.sqrt x / 2) ≤ Real.sqrt x / 2 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h3 : Real.log (Real.sqrt x / 2) = Real.log (Real.sqrt x) - Real.log 2 :=
    Real.log_div hs.ne' two_ne_zero
  have h4 := Real.log_two_lt_d9
  linarith

theorem abs_add_four_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  have h1 := abs_add_le (a + b + c) d
  have h2 := abs_add_le (a + b) c
  have h3 := abs_add_le a b
  linarith

theorem abs_sq_sub_sq_le (a b : ℝ) : |a ^ 2 - b ^ 2| ≤ (|a| + |b|) * |a - b| := by
  have h : a ^ 2 - b ^ 2 = (a + b) * (a - b) := by ring
  rw [h, abs_mul]
  have h2 : |a + b| ≤ |a| + |b| := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le a, neg_abs_le b]
    · linarith [le_abs_self a, le_abs_self b]
  exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)

theorem quartic_alternating_pos (x : ℝ) : 0 < x ^ 4 - x ^ 3 + x ^ 2 - x + 1 := by
  nlinarith [sq_nonneg (x^2 - x/2), sq_nonneg (x - 2/3)]

theorem two_mul_cube_le_fourth_add_sq (x : ℝ) : 2 * x ^ 3 ≤ x ^ 4 + x ^ 2 := by
  nlinarith [sq_nonneg (x * (x - 1))]

theorem sq_add_cube_le_pow_five_add_one (x : ℝ) (hx : 0 ≤ x) : x ^ 2 + x ^ 3 ≤ x ^ 5 + 1 := by
  nlinarith [mul_nonneg (sq_nonneg (x-1)) (mul_nonneg (by linarith : (0:ℝ) ≤ x+1) (by nlinarith [sq_nonneg x] : (0:ℝ) ≤ x^2+x+1))]

theorem two_le_add_of_mul_eq_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a * b = 1) : 2 ≤ a + b := by
  by_contra hc
  push_neg at hc
  nlinarith [sq_nonneg (a - b), ha, hb, h, mul_pos (add_pos ha hb) (add_pos ha hb)]

theorem four_le_inv_add_inv_of_add_eq_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + b = 1) : 4 ≤ 1 / a + 1 / b := by
  have hab : 0 < a * b := mul_pos ha hb
  have key : 1 / a + 1 / b = (a + b) / (a * b) := by
    rw [div_add_div _ _ ha.ne' hb.ne']
    ring
  rw [key, h, le_div_iff₀ hab]
  nlinarith [sq_nonneg (a - b)]

theorem pairs_nonpos_of_sum_zero (a b c : ℝ) (h : a + b + c = 0) : a * b + b * c + c * a ≤ 0 := by
  have h2 : (a + b + c)^2 = 0 := by rw [h]; norm_num
  nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, h2]

theorem neg_half_le_pairs_of_sq_sum_one (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) : -(1 / 2) ≤ a * b + b * c + c * a := by
  nlinarith [sq_nonneg (a + b + c)]

theorem chebyshev_three_terms (a b c x y z : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (hxy : x ≤ y) (hyz : y ≤ z) : (a + b + c) * (x + y + z) ≤ 3 * (a * x + b * y + c * z) := by
  have h1 := mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hxy)
  have h2 := mul_nonneg (sub_nonneg.2 (le_trans hab hbc)) (sub_nonneg.2 (le_trans hxy hyz))
  have h3 := mul_nonneg (sub_nonneg.2 hbc) (sub_nonneg.2 hyz)
  nlinarith [h1, h2, h3]

theorem nat_sq_le_factorial (n : ℕ) (h : 4 ≤ n) : n ^ 2 ≤ Nat.factorial n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ]
    have h1 : n + 1 ≤ n ^ 2 := by nlinarith
    have h2 : n + 1 ≤ Nat.factorial n := le_trans h1 ih
    calc (n+1)^2 = (n+1)*(n+1) := by ring
      _ ≤ (n+1) * Nat.factorial n := Nat.mul_le_mul_left _ h2

theorem nat_le_choose_two (n : ℕ) (h : 3 ≤ n) : n ≤ Nat.choose n 2 := by
  rw [Nat.choose_two_right]
  apply (Nat.le_div_iff_mul_le (by norm_num)).2
  apply Nat.mul_le_mul_left
  omega

theorem fib_sq_le_fib_two_mul_succ (n : ℕ) : Nat.fib n ^ 2 ≤ Nat.fib (2 * n + 1) := by
  rw [Nat.fib_two_mul_add_one]
  exact Nat.le_add_left _ _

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

theorem sum_succ_div_two_pow_lt_four (n : ℕ) : ∑ i ∈ Finset.range n, ((i : ℝ) + 1) / 2 ^ i < 4 := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, ((i:ℝ)+1)/2^i = 4 - (2*(n:ℝ)+4)/2^n := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      rw [pow_succ]
      field_simp
      ring
  rw [h n]
  have : (0:ℝ) < (2*(n:ℝ)+4)/2^n := by positivity
  linarith

theorem one_add_le_inv_one_sub (x : ℝ) (hx : x < 1) : 1 + x ≤ 1 / (1 - x) := by
  have h : 0 < 1 - x := by linarith
  rw [le_div_iff₀ h]
  nlinarith [sq_nonneg x]

theorem abs_sin_le_abs (x : ℝ) : |Real.sin x| ≤ |x| := by
  have h : ∀ y : ℝ, 0 ≤ y → |Real.sin y| ≤ |y| := by
    intro y hy
    rw [abs_of_nonneg hy, abs_le]
    constructor
    · by_cases hp : y ≤ Real.pi
      · have := Real.sin_nonneg_of_nonneg_of_le_pi hy hp
        linarith
      · push_neg at hp
        have := Real.neg_one_le_sin y
        have := Real.pi_gt_three
        linarith
    · exact Real.sin_le hy
  rcases le_total 0 x with hx | hx
  · exact h x hx
  · have := h (-x) (by linarith)
    rwa [Real.sin_neg, abs_neg, abs_neg] at this

theorem sq_arith_mean_le_arith_mean_sq (a b : ℝ) : ((a + b) / 2) ^ 2 ≤ (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem pow_five_add_pow_five_ge (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b ^ 3 + a ^ 3 * b ^ 2 ≤ a ^ 5 + b ^ 5 := by
  have h : a^5 + b^5 - (a^2*b^3 + a^3*b^2) = (a-b)^2*((a+b)*(a^2+a*b+b^2)) := by ring
  have h2 : 0 ≤ (a-b)^2*((a+b)*(a^2+a*b+b^2)) := by positivity
  linarith

theorem half_sum_le_cyclic_sq_div_add (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : (a + b + c) / 2 ≤ a ^ 2 / (a + b) + b ^ 2 / (b + c) + c ^ 2 / (c + a) := by
  have h1 : (3*a - b)/4 ≤ a^2/(a+b) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (a-b)]
  have h2 : (3*b - c)/4 ≤ b^2/(b+c) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (b-c)]
  have h3 : (3*c - a)/4 ≤ c^2/(c+a) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (c-a)]
  linarith

theorem nat_mul_floor_le_floor_nat_mul (n : ℕ) (x : ℝ) : (n : ℤ) * Int.floor x ≤ Int.floor ((n : ℝ) * x) := by
  rw [Int.le_floor]
  push_cast
  exact mul_le_mul_of_nonneg_left (Int.floor_le x) (Nat.cast_nonneg n)

theorem exists_two_pow_gt (x : ℝ) : ∃ n : ℕ, x < (2 : ℝ) ^ n := by
  exact pow_unbounded_of_one_lt x (by norm_num : (1 : ℝ) < 2)

theorem min_mul_min_le_min_mul (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) : min a b * min c d ≤ min (a * c) (b * d) := by
  apply le_min
  · exact mul_le_mul (min_le_left a b) (min_le_left c d) (le_min hc hd) ha
  · exact mul_le_mul (min_le_right a b) (min_le_right c d) (le_min hc hd) hb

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
  constructor
  · positivity
  · nlinarith [abs_nonneg x, sq_abs x]

theorem div_one_add_sq_le_quarter (x : ℝ) (hx : 0 ≤ x) : x / (1 + x) ^ 2 ≤ 1 / 4 := by
  have h : 0 < (1 + x) ^ 2 := pow_pos (by linarith) 2
  rw [div_le_iff₀ h]
  nlinarith [sq_nonneg (1 - x)]

theorem div_sq_add_add_one_le_third (x : ℝ) : x / (x ^ 2 + x + 1) ≤ 1 / 3 := by
  have h : 0 < x ^ 2 + x + 1 := by nlinarith [sq_nonneg (x + 1/2)]
  rw [div_le_iff₀ h]
  nlinarith [sq_nonneg (x - 1)]

theorem three_le_sum_of_prod_eq_one (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a * b * c = 1) : 3 ≤ a + b + c := by
  have hs : 0 ≤ a + b + c := by linarith
  have key : (a + b + c) ^ 3 ≥ 27 * (a * b * c) := by
    nlinarith [mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (a - c)),
      mul_nonneg hc (sq_nonneg (a - b)), mul_nonneg hs (sq_nonneg (a - b)),
      mul_nonneg hs (sq_nonneg (b - c)), mul_nonneg hs (sq_nonneg (a - c))]
  by_contra hlt
  push_neg at hlt
  have h3 : (a + b + c) ^ 3 < 3 ^ 3 := pow_lt_pow_left₀ hlt hs (by norm_num)
  rw [h] at key
  norm_num at h3 key
  linarith

theorem quarter_le_cube_add_cube_of_add_eq_one (x y : ℝ) (h : x + y = 1) : 1 / 4 ≤ x ^ 3 + y ^ 3 := by
  have hy : y = 1 - x := by linarith
  subst hy
  nlinarith [sq_nonneg (x - 1/2)]

theorem pow_succ_sub_pow_succ_le (n : ℕ) (x y : ℝ) (hy : 0 ≤ y) (hxy : y ≤ x) : x ^ (n + 1) - y ^ (n + 1) ≤ ((n : ℝ) + 1) * x ^ n * (x - y) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : y^(k+1) ≤ x^(k+1) := pow_le_pow_left₀ hy hxy (k+1)
    have hx : 0 ≤ x := le_trans hy hxy
    have h2 : 0 ≤ x - y := sub_nonneg.mpr hxy
    have h3 := mul_le_mul_of_nonneg_left ih hx
    have h4 := mul_le_mul_of_nonneg_right h1 h2
    push_cast
    have e : x^(k+1+1) - y^(k+1+1) = x*(x^(k+1)-y^(k+1)) + y^(k+1)*(x-y) := by ring
    have e2 : ((k:ℝ)+1+1) * x^(k+1)*(x-y) = x*(((k:ℝ)+1)*x^k*(x-y)) + x^(k+1)*(x-y) := by ring
    rw [e, e2]
    linarith

theorem sum_range_pow_le_pow_succ (n k : ℕ) : ∑ i ∈ Finset.range n, i ^ k ≤ n ^ (k + 1) := by
  have h := Finset.sum_le_card_nsmul (Finset.range n) (fun i => i ^ k) (n ^ k) (by
    intro i hi
    exact Nat.pow_le_pow_left (le_of_lt (Finset.mem_range.mp hi)) k)
  simp only [Finset.card_range, smul_eq_mul] at h
  calc _ ≤ n * n ^ k := h
    _ = n ^ (k + 1) := by rw [pow_succ, mul_comm]

theorem three_halves_pow_le_fib (n : ℕ) : ((3 : ℝ) / 2) ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  have f2 : Nat.fib 2 = 1 := by decide
  have f3 : Nat.fib 3 = 2 := by decide
  have h : ∀ n : ℕ, ((3:ℝ)/2)^n ≤ (Nat.fib (n+2) : ℝ) ∧ ((3:ℝ)/2)^(n+1) ≤ (Nat.fib (n+3) : ℝ) := by
    intro n
    induction n with
    | zero =>
      constructor
      · norm_num [f2]
      · norm_num [f3]
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨h2, ?_⟩
      have e : (Nat.fib (k+1+3) : ℝ) = Nat.fib (k+2) + Nat.fib (k+3) := by
        rw [show k+1+3 = (k+2)+2 by ring, Nat.fib_add_two]
        push_cast
        ring
      rw [e]
      have hp : ((3:ℝ)/2)^(k+1+1) = (3/2)^k*(9/4) := by ring
      have hpos : 0 < ((3:ℝ)/2)^k := by positivity
      have hq : ((3:ℝ)/2)^(k+1) = (3/2)^k*(3/2) := by ring
      rw [hq] at h2
      rw [hp]
      nlinarith
  exact (h n).1

theorem sq_add_sq_le_cube_div_add_cube_div (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a ^ 2 + b ^ 2 ≤ a ^ 3 / b + b ^ 3 / a := by
  rw [div_add_div _ _ hb.ne' ha.ne', le_div_iff₀ (by positivity)]
  have h1 : 0 ≤ (a - b)^2 * (a^2 + a*b + b^2) := by positivity
  nlinarith [h1]

end Inequalities
