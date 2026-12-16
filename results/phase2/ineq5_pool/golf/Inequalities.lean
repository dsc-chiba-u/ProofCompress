import Mathlib

namespace Inequalities

theorem two_mul_mul_le_sq_add_sq (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := two_mul_le_add_sq a b

theorem sqrt_mul_le_arith_mean (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a * b) ≤ (a + b) / 2 := by rw [Real.sqrt_le_iff]; constructor <;> nlinarith [sq_nonneg (a - b)]

theorem cauchy_schwarz_two_dim (a b c d : ℝ) : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a * d - b * c)]

theorem bernoulli_real (x : ℝ) (hx : -1 ≤ x) (n : ℕ) : 1 + (n : ℝ) * x ≤ (1 + x) ^ n := one_add_mul_le_pow (by linarith) n

theorem nat_lt_two_pow_self (n : ℕ) : n < 2 ^ n := by apply Nat.lt_two_pow_self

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

theorem sq_add_three_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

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

theorem sum_inv_sq_le_two_sub_inv (n : ℕ) (hn : 1 ≤ n) : ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.sum_range_succ]
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    push_cast
    have key : 1/((n:ℝ)+1)^2 ≤ 1/(n:ℝ) - 1/((n:ℝ)+1) := by
      rw [div_sub_div _ _ hn'.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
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

theorem abs_add_three_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := abs_add_three a b c

theorem mul_le_max_sq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a * b ≤ (max a b) ^ 2 := (mul_le_mul (le_max_left a b) (le_max_right a b) hb (ha.trans (le_max_left a b))).trans_eq (sq _).symm

theorem div_one_add_sq_le_half (x : ℝ) : x / (1 + x ^ 2) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (x - 1)]

theorem four_mul_mul_le_sq_add (a b : ℝ) : 4 * a * b ≤ (a + b) ^ 2 := four_mul_le_sq_add a b

theorem four_div_add_le_inv_add_inv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 / (a + b) ≤ 1 / a + 1 / b := by
  rw [div_add_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (a - b)]

theorem nine_le_sum_mul_sum_inv (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 9 ≤ (a + b + c) * (1 / a + 1 / b + 1 / c) := by
  rw [div_add_div _ _ ha.ne' hb.ne', div_add_div _ _ (by positivity) hc.ne', mul_div_assoc', le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (a - c)), mul_nonneg hc.le (sq_nonneg (a - b))]

theorem fourth_power_sum_ge_mul_sum (a b c : ℝ) : a * b * c * (a + b + c) ≤ a ^ 4 + b ^ 4 + c ^ 4 := by
  nlinarith [sq_nonneg (a^2-b^2), sq_nonneg (b^2-c^2), sq_nonneg (c^2-a^2), sq_nonneg (a*b-b*c), sq_nonneg (b*c-c*a), sq_nonneg (c*a-a*b)]

theorem nat_two_mul_mul_le_sq_add_sq (a b : ℕ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg ((a:ℤ) - b)]

theorem nat_sq_le_two_pow (n : ℕ) (h : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith [Nat.mul_le_mul_right n hn]

theorem fib_le_two_pow (n : ℕ) : Nat.fib n ≤ 2 ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ | 1, _ => simp
    | n+2, ih =>
      have := ih n (by omega)
      have := ih (n+1) (by omega)
      simp only [Nat.fib_add_two, pow_succ] at *
      omega

theorem one_sub_inv_le_log (x : ℝ) (hx : 0 < x) : 1 - 1 / x ≤ Real.log x := by rw [one_div]; exact Real.one_sub_inv_le_log_of_pos hx

theorem central_binom_le_four_pow (n : ℕ) : Nat.choose (2 * n) n ≤ 4 ^ n := (Nat.choose_le_two_pow _ _).trans (by rw [pow_mul]; norm_num)

theorem two_pow_le_factorial_succ (n : ℕ) : 2 ^ n ≤ Nat.factorial (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ, mul_comm]
    exact Nat.mul_le_mul (by omega) ih

theorem nat_bernoulli (k n : ℕ) : 1 + n * k ≤ (1 + k) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    nlinarith [Nat.zero_le (n*k*k), Nat.mul_le_mul_right (1+k) ih]

theorem two_mul_add_one_le_two_pow (n : ℕ) (h : 3 ≤ n) : 2 * n + 1 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction <;> simp [pow_succ] <;> omega

theorem div_one_add_strictMonoOn (x y : ℝ) (hx : 0 < x) (hxy : x < y) : x / (1 + x) < y / (1 + y) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem abs_div_one_add_abs_subadditive (a b : ℝ) : |a + b| / (1 + |a + b|) ≤ |a| / (1 + |a|) + |b| / (1 + |b|) := by
  have h1 := abs_nonneg a
  have h2 := abs_nonneg b
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg h1 h2, mul_nonneg (mul_nonneg h1 h2) (abs_nonneg (a+b)), abs_add_le a b]

theorem exp_le_inv_one_sub (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (by linarith)]
  have h1 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le]

theorem rearrangement_two (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : a * d + b * c ≤ a * c + b * d := by nlinarith

theorem sq_sub_add_one_pos (x : ℝ) : 0 < x ^ 2 - x + 1 := by nlinarith [sq_nonneg (x - 1)]

theorem two_le_add_inv (x : ℝ) (hx : 0 < x) : 2 ≤ x + 1 / x := by
  linarith [show x + 1 / x - 2 = (x - 1) ^ 2 / x by field_simp; ring, show 0 ≤ (x - 1) ^ 2 / x by positivity]

theorem young_with_epsilon (a b ε : ℝ) (hε : 0 < ε) : a * b ≤ ε * a ^ 2 / 2 + b ^ 2 / (2 * ε) := by
  rw [div_add_div _ _ two_ne_zero (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (ε*a-b)]

theorem sq_sum_le_card_mul_sum_sq (n : ℕ) (x : ℕ → ℝ) : (∑ i ∈ Finset.range n, x i) ^ 2 ≤ (n : ℝ) * ∑ i ∈ Finset.range n, (x i) ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1:ℝ)) x

theorem geom_sum_le_inv_one_sub (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
  linarith [pow_nonneg h0 n]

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

theorem pow_three_le_pow_three (x y : ℝ) (h : x ≤ y) : x ^ 3 ≤ y ^ 3 := (Odd.strictMono_pow ⟨1, rfl⟩).monotone h

theorem exists_nat_inv_succ_lt (ε : ℝ) (hε : 0 < ε) : ∃ n : ℕ, 1 / ((n : ℝ) + 1) < ε := exists_nat_one_div_lt hε

theorem sub_sq_le_quarter (x : ℝ) : x - x ^ 2 ≤ 1 / 4 := by
  nlinarith [sq_nonneg (x - 1/2)]

theorem arith_mean_le_quadratic_mean (a b : ℝ) : (a + b) / 2 ≤ Real.sqrt ((a ^ 2 + b ^ 2) / 2) := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (a - b)]

theorem choose_two_le_sq (n : ℕ) : Nat.choose n 2 ≤ n ^ 2 := by
  rw [Nat.choose_two_right, sq]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))

theorem lt_midpoint_lt (a b : ℝ) (h : a < b) : a < (a + b) / 2 ∧ (a + b) / 2 < b := by
  constructor <;> linarith

theorem sqrt_le_half_add_one (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ≤ (x + 1) / 2 := by
  nlinarith [sq_nonneg (Real.sqrt x - 1), Real.sq_sqrt hx]

theorem factorial_lt_pow_self (n : ℕ) (h : 2 ≤ n) : Nat.factorial n < n ^ n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ, pow_succ]
    have := Nat.pow_le_pow_left (Nat.le_succ n) n
    nlinarith [Nat.succ_pos n]

theorem am_gm_three_vars (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : a * b * c ≤ ((a + b + c) / 3) ^ 3 := by
  nlinarith [sq_nonneg (b - c), sq_nonneg (c - a), sq_nonneg (a - b), mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg ha hc]

theorem sq_add_le_two_mul_sq_add_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

theorem three_mul_prod_le_cube_sum (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 3 * (a * b * c) ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem add_add_mul_le_sq_add_sq_add_one (x y : ℝ) : x + y + x * y ≤ x ^ 2 + y ^ 2 + 1 := by
  nlinarith [sq_nonneg (x + y - 2), sq_nonneg (x - y)]

theorem three_mul_pairs_le_sq_sum (a b c : ℝ) : 3 * (a * b + b * c + c * a) ≤ (a + b + c) ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem cross_fourth_le_fourth_add_fourth (a b : ℝ) : a ^ 3 * b + a * b ^ 3 ≤ a ^ 4 + b ^ 4 := by
  nlinarith [mul_nonneg (sq_nonneg (a-b)) (sq_nonneg a), mul_nonneg (sq_nonneg (a-b)) (sq_nonneg b), sq_nonneg (a^2-b^2)]

theorem sqrt_le_sum_inv_sqrt (n : ℕ) : Real.sqrt (n : ℝ) ≤ ∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 : √(k:ℝ) ≤ √((k:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
    have h2 : √((k:ℝ)+1) - √(k:ℝ) ≤ 1 / √((k:ℝ)+1) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (Real.sqrt_nonneg (k:ℝ)) (sub_nonneg.mpr h1), Real.mul_self_sqrt (by positivity : (0:ℝ) ≤ k), Real.mul_self_sqrt (by positivity : (0:ℝ) ≤ k+1)]
    push_cast
    linarith

theorem chebyshev_two_terms (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : (a + b) * (c + d) ≤ 2 * (a * c + b * d) := by nlinarith

theorem harmonic_le_geometric_two (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 * a * b / (a + b) ≤ Real.sqrt (a * b) := by
  have hs := Real.sq_sqrt (mul_pos ha hb).le
  have hs0 := Real.sqrt_pos.2 (mul_pos ha hb)
  have h : 2 * Real.sqrt (a * b) ≤ a + b := by
    nlinarith [sq_nonneg (a - b)]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h hs0.le]

theorem nat_choose_le_pow (n k : ℕ) : Nat.choose n k ≤ n ^ k := (Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)).trans ((Nat.descFactorial_eq_factorial_mul_choose n k) ▸ Nat.descFactorial_le_pow n k)

theorem two_pow_le_choose_two_mul (n : ℕ) : 2 ^ n ≤ Nat.choose (2 * n) n := by
  rw [← Nat.centralBinom_eq_two_mul_choose]
  induction n with
  | zero => simp
  | succ k ih =>
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < k+1)
    rw [Nat.succ_mul_centralBinom_succ, pow_succ]
    nlinarith [Nat.mul_le_mul_left (4*k+2) ih]

theorem fib_succ_le_two_mul_fib (n : ℕ) (hn : 1 ≤ n) : Nat.fib (n + 1) ≤ 2 * Nat.fib n := by
  rcases n with _ | m
  · omega
  have : Nat.fib (m + 1 + 1) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
  have : Nat.fib m ≤ Nat.fib (m + 1) := Nat.fib_mono m.le_succ
  omega

theorem two_mul_sub_one_le_sq (x : ℝ) : 2 * x - 1 ≤ x ^ 2 := by
  nlinarith [sq_nonneg (x - 1)]

theorem abs_mul_le_half_sq_add_sq (a b : ℝ) : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a + b), sq_nonneg (a - b)]

theorem log_one_add_le_self (x : ℝ) (hx : -1 < x) : Real.log (1 + x) ≤ x := (Real.log_le_sub_one_of_pos (by linarith)).trans (by simp)

theorem div_one_add_le_log_one_add (x : ℝ) (hx : -1 < x) : x / (1 + x) ≤ Real.log (1 + x) := by
  have h : 0 < 1 + x := by linarith
  convert Real.one_sub_inv_le_log_of_pos h using 1
  field_simp [h.ne'] <;> ring

theorem le_sqrt_of_nonneg_of_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ≤ Real.sqrt x := (Real.le_sqrt h0 h0).2 (by nlinarith)

theorem sqrt_add_sqrt_le_sqrt_two_mul (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt a + Real.sqrt b ≤ Real.sqrt (2 * (a + b)) := (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b), Real.sq_sqrt ha, Real.sq_sqrt hb]))

theorem nat_four_mul_mul_le_sq_add (a b : ℕ) : 4 * a * b ≤ (a + b) ^ 2 := by
  nlinarith [sq_nonneg ((a:ℤ) - b)]

theorem bernoulli_second_order (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : 1 + (n : ℝ) * x + (n : ℝ) * ((n : ℝ) - 1) / 2 * x ^ 2 ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : (0:ℝ) ≤ k*(k-1) := by
      rcases k with _|k
      · simp
      · push_cast; nlinarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
    rw [pow_succ (1+x) k]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : (0:ℝ) ≤ 1+x), mul_nonneg h1 (pow_nonneg hx 3)]

theorem four_mul_sum_cubes_le_pow_four (n : ℕ) : 4 * ∑ i ∈ Finset.range n, i ^ 3 ≤ n ^ 4 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    nlinarith [ih, Nat.zero_le (k ^ 2), Nat.zero_le k]

theorem div_le_add_div_add_of_le (a b c : ℝ) (ha : 0 < a) (hab : a ≤ b) (hc : 0 ≤ c) : a / b ≤ (a + c) / (b + c) := by
  rw [div_le_div_iff₀ (by linarith : 0 < b) (by linarith : 0 < b + c)]
  nlinarith [mul_le_mul_of_nonneg_left hab hc]

theorem min_le_avg_and_avg_le_max (a b : ℝ) : min a b ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ max a b := ⟨by linarith [min_le_left a b, min_le_right a b], by linarith [le_max_left a b, le_max_right a b]⟩

theorem two_le_sq_add_inv_sq (x : ℝ) (hx : x ≠ 0) : 2 ≤ x ^ 2 + 1 / x ^ 2 := by
  have hy : 0 < x ^ 2 := by positivity
  rw [add_div' _ _ _ hy.ne', le_div_iff₀ hy]
  nlinarith [sq_nonneg (x ^ 2 - 1)]

theorem sum_mul_sum_sq_le_three_mul_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) ≤ 3 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (a-c), ha, hb, hc]

theorem two_pow_le_factorial_of_four_le (n : ℕ) (h : 4 ≤ n) : 2 ^ n ≤ Nat.factorial n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul (by omega) ih

theorem sq_sum_four_le_four_mul_sum_sq (a b c d : ℝ) : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a + b - c - d), sq_nonneg (a - b + c - d), sq_nonneg (a - b - c + d)]

theorem prod_four_le_quarter_sum_fourth (a b c d : ℝ) : a * b * c * d ≤ (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) / 4 := by
  nlinarith [sq_nonneg (a*b - c*d), sq_nonneg (a^2 - b^2), sq_nonneg (c^2 - d^2)]

theorem cube_add_le_four_mul_cube_add (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : (x + y) ^ 3 ≤ 4 * (x ^ 3 + y ^ 3) := by nlinarith [mul_nonneg (add_nonneg hx hy) (sq_nonneg (x - y))]

theorem one_sub_le_inv_one_add (x : ℝ) (hx : 0 ≤ x) : 1 - x ≤ 1 / (1 + x) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith

theorem one_add_pow_le_exp_mul (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : (1 + x) ^ n ≤ Real.exp ((n : ℝ) * x) := by rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) n

theorem sq_mul_one_sub_le_one_sixteenth (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : (x * (1 - x)) ^ 2 ≤ 1 / 16 := by
  nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (x - 1/2)), sq_nonneg (x - 1/2)]

theorem div_add_one_lt_one (x : ℝ) (hx : 0 ≤ x) : x / (x + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith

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

theorem nat_sq_add_le_two_mul_sq_add_sq (a b : ℕ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg ((a:ℤ) - b)]

theorem sum_two_pow_lt_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem abs_sub_le_abs_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  rw [abs_le]
  constructor <;> linarith [neg_abs_le a, le_abs_self a, neg_abs_le b, le_abs_self b]

theorem two_abs_mul_le_sq_add_sq (x y : ℝ) : 2 * |x * y| ≤ x ^ 2 + y ^ 2 := by simpa [abs_mul, mul_assoc] using two_mul_le_add_sq |x| |y|

theorem four_le_sq_add_div_mul (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 ≤ (a + b) ^ 2 / (a * b) := by
  rw [le_div_iff₀ (mul_pos ha hb)]
  nlinarith [sq_nonneg (a - b)]

theorem sub_one_le_mul_log (x : ℝ) (hx : 0 < x) : x - 1 ≤ x * Real.log x := by
  have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hx) hx.le
  rwa [mul_sub, mul_inv_cancel₀ hx.ne', mul_one] at h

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

theorem abs_add_abs_le_sqrt_two_mul_sq_add_sq (a b : ℝ) : |a| + |b| ≤ Real.sqrt (2 * (a ^ 2 + b ^ 2)) := (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]))

theorem two_mul_sum_le_sq_add_sq_add_three (a b c : ℝ) : 2 * (a + b + c) ≤ a ^ 2 + b ^ 2 + c ^ 2 + 3 := by
  nlinarith [sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg (c - 1)]

theorem add_pow_four_le_eight_mul (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  nlinarith [sq_nonneg ((a-b)*(a+b)), sq_nonneg ((a-b)^2)]

theorem eight_mul_prod_le_prod_add (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 8 * (a * b * c) ≤ (a + b) * (b + c) * (c + a) := by
  nlinarith [sq_nonneg (b - c), sq_nonneg (c - a), sq_nonneg (a - b)]

theorem sq_mul_sq_le_half_fourth_add (a b : ℝ) : a ^ 2 * b ^ 2 ≤ (a ^ 4 + b ^ 4) / 2 := by
  nlinarith [sq_nonneg (a^2 - b^2)]

theorem four_mul_le_pow_four_add_three (x : ℝ) : 4 * x ≤ x ^ 4 + 3 := by
  nlinarith [sq_nonneg (x^2-1), sq_nonneg (x-1)]

theorem three_mul_le_cube_add_two (x : ℝ) (hx : 0 ≤ x) : 3 * x ≤ x ^ 3 + 2 := by
  nlinarith [sq_nonneg (x-1)]

theorem one_sub_sq_le_one_div_one_add_sq (x : ℝ) : 1 - x ^ 2 ≤ 1 / (1 + x ^ 2) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg x]

theorem prod_mul_sum_le_sum_sq_mul_sq (a b c : ℝ) : a * b * c * (a + b + c) ≤ a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2 := by
  nlinarith [sq_nonneg (a*b - b*c), sq_nonneg (b*c - c*a), sq_nonneg (c*a - a*b)]

theorem sum_sq_mul_sq_le_sum_fourth (a b c : ℝ) : a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2 ≤ a ^ 4 + b ^ 4 + c ^ 4 := by
  nlinarith [sq_nonneg (a^2 - b^2), sq_nonneg (b^2 - c^2), sq_nonneg (c^2 - a^2)]

theorem cauchy_schwarz_three_dim (a b c d e f : ℝ) : (a * d + b * e + c * f) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) * (d ^ 2 + e ^ 2 + f ^ 2) := by
  nlinarith [sq_nonneg (a * e - b * d), sq_nonneg (a * f - c * d), sq_nonneg (b * f - c * e)]

theorem sq_mul_cyclic_le_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : a ^ 2 * b + b ^ 2 * c + c ^ 2 * a ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]

theorem half_add_le_sq_add_sq_div_add (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : (a + b) / 2 ≤ (a ^ 2 + b ^ 2) / (a + b) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg (a - b)]

theorem add_le_sq_div_add_sq_div (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a + b ≤ a ^ 2 / b + b ^ 2 / a := by
  rw [div_add_div _ _ hb.ne' ha.ne', le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a-b)]

theorem mul_div_add_le_quarter_add (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a * b / (a + b) ≤ (a + b) / 4 := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg (a - b)]

theorem mul_sq_le_cube_third_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a * b ^ 2 ≤ a ^ 3 / 3 + 2 * b ^ 3 / 3 := by nlinarith [mul_nonneg ha (sq_nonneg (a-b)), mul_nonneg hb (sq_nonneg (a-b))]

theorem exp_mul_one_sub_le_one (x : ℝ) : Real.exp x * (1 - x) ≤ 1 := by
  have h3 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith [Real.add_one_le_exp (-x), Real.exp_pos x]

theorem log_le_div_exp_one (x : ℝ) (hx : 0 < x) : Real.log x ≤ x / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx (Real.exp_pos 1))
  rw [Real.log_div, Real.log_exp] at h
  linarith
  all_goals positivity

theorem log_le_two_mul_sqrt_sub_one (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * (Real.sqrt x - 1) := by linarith [Real.log_sqrt hx.le, Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)]

theorem cube_div_six_le_exp (x : ℝ) (hx : 0 ≤ x) : x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  nlinarith [pow_nonneg hx 2]

theorem sqrt_succ_sub_sqrt_le (x : ℝ) (hx : 0 < x) : Real.sqrt (x + 1) - Real.sqrt x ≤ 1 / (2 * Real.sqrt x) := by
  rw [le_div_iff₀ (mul_pos two_pos (Real.sqrt_pos.2 hx))]
  nlinarith [sq_nonneg (Real.sqrt (x + 1) - Real.sqrt x), Real.sq_sqrt hx.le, Real.sq_sqrt (add_nonneg hx.le zero_le_one)]

theorem abs_sqrt_sub_sqrt_le_sqrt_abs_sub (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  apply Real.abs_le_sqrt
  rcases le_total a b with h | h <;> nlinarith [Real.sqrt_le_sqrt h, le_abs_self (a-b), neg_abs_le (a-b), Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

theorem sqrt_le_self_of_one_le (x : ℝ) (hx : 1 ≤ x) : Real.sqrt x ≤ x := by rw [Real.sqrt_le_iff]; constructor <;> nlinarith

theorem sqrt_sq_add_sq_le_abs_add_abs (x y : ℝ) : Real.sqrt (x ^ 2 + y ^ 2) ≤ |x| + |y| := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_abs x, sq_abs y, mul_nonneg (abs_nonneg x) (abs_nonneg y)]⟩

theorem abs_le_sqrt_sq_add_sq (x y : ℝ) : |x| ≤ Real.sqrt (x ^ 2 + y ^ 2) := Real.abs_le_sqrt (by nlinarith)

theorem arith_mean_three_le_sqrt_quadratic (a b c : ℝ) : (a + b + c) / 3 ≤ Real.sqrt ((a ^ 2 + b ^ 2 + c ^ 2) / 3) := (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]))

theorem one_sub_pow_mul_one_add_mul_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : (1 - x) ^ n * (1 + (n : ℝ) * x) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [pow_succ]
    nlinarith [mul_nonneg (pow_nonneg (by linarith : (0:ℝ) ≤ 1 - x) k) (by positivity : (0:ℝ) ≤ ((k:ℝ)+1)*x^2)]

theorem mediant_between_div (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) (h : a / b ≤ c / d) : a / b ≤ (a + c) / (b + d) ∧ (a + c) / (b + d) ≤ c / d := by
  constructor <;> rw [div_le_div_iff₀] <;> nlinarith [(div_le_div_iff₀ hb hd).mp h]

theorem one_add_sum_le_prod_one_add (n : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) : 1 + ∑ i ∈ Finset.range n, x i ≤ ∏ i ∈ Finset.range n, (1 + x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    nlinarith [ih, hx n, Finset.sum_nonneg (s := Finset.range n) fun i _ => hx i]

theorem one_sub_sum_le_prod_one_sub (n : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) : 1 - ∑ i ∈ Finset.range n, x i ≤ ∏ i ∈ Finset.range n, (1 - x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (sub_nonneg.2 (hx n).2), mul_nonneg (Finset.sum_nonneg (s := Finset.range n) fun i _ => (hx i).1) (hx n).1]

theorem sum_inv_succ_le_card (n : ℕ) : ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ≤ (n : ℝ) := by
  simpa using Finset.sum_le_card_nsmul (Finset.range n) (fun i : ℕ => 1 / ((i : ℝ) + 1)) 1
    fun i _ => by rw [div_le_one (by positivity)]; simp

theorem sum_half_pow_lt_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i < 2 := by
  rw [geom_sum_eq (by norm_num), div_lt_iff_of_neg (by norm_num)]
  linarith [pow_pos (by norm_num : (0:ℝ) < 1 / 2) n]

theorem log_two_bounds : 1 / 2 < Real.log 2 ∧ Real.log 2 < 1 := by
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem exp_one_bounds : 2 < Real.exp 1 ∧ Real.exp 1 < 3 := by
  have := Real.exp_one_gt_d9
  have := Real.exp_one_lt_d9
  norm_num at *
  constructor <;> linarith

theorem min_sq_le_mul (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (min a b) ^ 2 ≤ a * b := by nlinarith [min_le_left a b, min_le_right a b, le_min ha hb]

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

theorem two_mul_choose_two_le_sq (n : ℕ) : 2 * Nat.choose n 2 ≤ n ^ 2 := by
  rw [Nat.choose_two_right, sq]
  exact (Nat.mul_div_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

theorem nat_cube_lt_two_pow (n : ℕ) (h : 10 ≤ n) : n ^ 3 < 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : (n+1)^3 ≤ 2 * n^3 := by
      nlinarith [Nat.mul_le_mul_right (n*n) hn, Nat.mul_le_mul_right n hn]
    rw [pow_succ 2 n]
    omega

theorem choose_le_choose_succ (n k : ℕ) : Nat.choose n k ≤ Nat.choose (n + 1) k := Nat.choose_le_choose _ (by omega)

theorem le_fib_succ (n : ℕ) : n ≤ Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases k.eq_zero_or_pos with rfl | hk
    · first | decide | simp [Nat.fib_two]
    · have := Nat.fib_pos.mpr hk
      have := Nat.fib_add_two (n := k)
      show k + 1 ≤ Nat.fib (k + 2)
      omega

theorem choose_mul_factorial_le_pow (n k : ℕ) : Nat.choose n k * Nat.factorial k ≤ n ^ k := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow n k

theorem two_mul_sum_range_le_sq (n : ℕ) : 2 * ∑ i ∈ Finset.range n, i ≤ n ^ 2 := by
  rw [mul_comm, Finset.sum_range_id_mul_two, sq]
  exact Nat.mul_le_mul le_rfl (Nat.sub_le _ _)

theorem abs_sub_le_sum_three_abs_sub (a b c d : ℝ) : |a - d| ≤ |a - b| + |b - c| + |c - d| := by linarith [abs_sub_le a c d, abs_sub_le a b c]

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

theorem one_lt_cyclic_div_add (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 1 < a / (a + b) + b / (b + c) + c / (c + a) := by
  have h1 : a / (a + b + c) < a / (a + b) := div_lt_div_of_pos_left ha (by positivity) (by linarith)
  have h2 : b / (a + b + c) < b / (b + c) := div_lt_div_of_pos_left hb (by positivity) (by linarith)
  have h3 : c / (a + b + c) < c / (c + a) := div_lt_div_of_pos_left hc (by positivity) (by linarith)
  have h4 : a / (a + b + c) + b / (a + b + c) + c / (a + b + c) = 1 := by
    field_simp
  linarith

theorem sum_cube_le_nine_mul_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b + c) ^ 3 ≤ 9 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c), mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg ha hc]

theorem mul_add_add_le_sq_add_sq_add_one (a b : ℝ) : a * b + a + b ≤ a ^ 2 + b ^ 2 + 1 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b - 2)]

theorem ab_le_quarter_of_add_eq_one (a b : ℝ) (h : a + b = 1) : a * b ≤ 1 / 4 := by nlinarith [sq_nonneg (a - b)]

theorem sqrt_lt_self_of_one_lt (x : ℝ) (hx : 1 < x) : Real.sqrt x < x := by rw [Real.sqrt_lt'] <;> nlinarith

theorem cubic_taylor_le_exp (x : ℝ) (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  convert Real.sum_le_exp_of_nonneg hx 4 using 1
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem sum_sq_le_sq_sum_of_nonneg (n : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) : ∑ i ∈ Finset.range n, (x i) ^ 2 ≤ (∑ i ∈ Finset.range n, x i) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [Finset.sum_range_succ]
    nlinarith [mul_nonneg (Finset.sum_nonneg fun i (_ : i ∈ Finset.range k) => hx i) (hx k)]

theorem sum_inv_sqrt_le_two_sqrt (n : ℕ) : ∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have h1 : 0 < Real.sqrt ((k:ℝ)+1) := by positivity
    have h3 := Real.sq_sqrt (by positivity : (0:ℝ) ≤ k+1)
    have h4 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k)
    have h5 : 1 / Real.sqrt ((k:ℝ)+1) ≤ 2 * Real.sqrt ((k:ℝ)+1) - 2 * Real.sqrt (k:ℝ) := by
      rw [div_le_iff₀ h1]
      nlinarith [sq_nonneg (Real.sqrt ((k:ℝ)+1) - Real.sqrt (k:ℝ))]
    linarith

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

theorem abs_sub_le_max_of_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |a - b| ≤ max a b := by rw [abs_le]; constructor <;> linarith [le_max_left a b, le_max_right a b]

theorem min_add_min_le_min_add (a b c d : ℝ) : min a b + min c d ≤ min (a + c) (b + d) := by apply le_min <;> apply add_le_add <;> simp

theorem titu_two_terms (a b x y : ℝ) (hx : 0 < x) (hy : 0 < y) : (a + b) ^ 2 / (x + y) ≤ a ^ 2 / x + b ^ 2 / y := by
  rw [div_add_div _ _ hx.ne' hy.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (a*y - b*x)]

theorem sq_add_sq_sq_le_two_mul_fourth (a b : ℝ) : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by
  nlinarith [sq_nonneg (a^2 - b^2)]

theorem sum_pairs_le_three_of_sum_eq_three (a b c : ℝ) (h : a + b + c = 3) : a * b + b * c + c * a ≤ 3 := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]

theorem one_third_le_sum_sq_of_sum_eq_one (a b c : ℝ) (h : a + b + c = 1) : 1 / 3 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

theorem inv_two_mul_sqrt_succ_le_sqrt_succ_sub_sqrt (x : ℝ) (hx : 0 ≤ x) : 1 / (2 * Real.sqrt (x + 1)) ≤ Real.sqrt (x + 1) - Real.sqrt x := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt (x + 1) - Real.sqrt x), Real.sq_sqrt hx, Real.sq_sqrt (by linarith : 0 ≤ x + 1)]

theorem exp_le_one_add_two_mul_of_le_half (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp x ≤ 1 + 2 * x := by
  have := Real.abs_exp_sub_one_le (x := x) (by rw [abs_of_nonneg h0]; linarith)
  linarith [le_abs_self (Real.exp x - 1), abs_of_nonneg h0]

theorem log_add_le_log_two_add_log_add_log (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) : Real.log (a + b) ≤ Real.log 2 + Real.log a + Real.log b := by
  rw [← Real.log_mul, ← Real.log_mul] <;> try positivity
  exact Real.log_le_log (by positivity) (by nlinarith)

theorem two_le_exp_add_exp_neg (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]

theorem nat_succ_sq_le_two_mul_sq (n : ℕ) (h : 3 ≤ n) : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith

theorem three_mul_sum_mul_succ_le_cube (n : ℕ) : 3 * ∑ i ∈ Finset.range n, i * (i + 1) ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith

theorem four_pow_le_succ_two_mul_centralBinom (n : ℕ) : 4 ^ n ≤ (2 * n + 1) * Nat.choose (2 * n) n := Nat.four_pow_le_two_mul_add_one_mul_central_binom n

theorem pow_self_le_exp_mul_factorial (n : ℕ) : (n : ℝ) ^ n ≤ Real.exp (n : ℝ) * (Nat.factorial n : ℝ) := (div_le_iff₀ (by positivity)).1 (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg n) n)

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

theorem schur_degree_one (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ a * (a - b) * (a - c) + b * (b - a) * (b - c) + c * (c - a) * (c - b) := by
  rcases le_total a b with h | h <;> rcases le_total b c with h' | h' <;>
    rcases le_total a c with h'' | h'' <;>
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h'),
      mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 h''),
      mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h''),
      sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (a-c)]

theorem sq_add_sq_sq_le_add_mul_cube_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a ^ 2 + b ^ 2) ^ 2 ≤ (a + b) * (a ^ 3 + b ^ 3) := by
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (a - b))]

theorem eight_ninths_mul_le_prod_add (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 8 / 9 * ((a + b + c) * (a * b + b * c + c * a)) ≤ (a + b) * (b + c) * (c + a) := by
  nlinarith [sq_nonneg (b - c), sq_nonneg (c - a), sq_nonneg (a - b)]

theorem quad_pos_of_disc_neg (a b c x : ℝ) (ha : 0 < a) (h : b ^ 2 < 4 * a * c) : 0 < a * x ^ 2 + b * x + c := by nlinarith [sq_nonneg (2 * a * x + b)]

theorem sqrt_le_half_div_add (x t : ℝ) (hx : 0 ≤ x) (ht : 0 < t) : Real.sqrt x ≤ (x / t + t) / 2 := by
  have h : x / t * t = x := div_mul_cancel₀ x ht.ne'
  nlinarith [sq_nonneg (Real.sqrt x - t), Real.mul_self_sqrt hx]

theorem floor_add_le_floor_add_floor_add_one (x y : ℝ) : Int.floor (x + y) ≤ Int.floor x + Int.floor y + 1 := by linarith [Int.le_floor_add_floor x y]

theorem sum_pow_lt_pow_of_two_le (b n : ℕ) (hb : 2 ≤ b) : ∑ i ∈ Finset.range n, b ^ i < b ^ n := Nat.geomSum_lt hb (by simp)

theorem two_mul_sub_le_sq_div (a b : ℝ) (hb : 0 < b) : 2 * a - b ≤ a ^ 2 / b := by
  rw [le_div_iff₀ hb]
  nlinarith [sq_nonneg (a - b)]

theorem sqrt_add_three_le (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : Real.sqrt (a + b + c) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc, Real.sqrt_nonneg a, Real.sqrt_nonneg b, Real.sqrt_nonneg c]⟩

theorem three_mul_prod_div_le_third_sum (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 * (a * b * c) / (a * b + b * c + c * a) ≤ (a + b + c) / 3 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (c - a)), mul_nonneg hc.le (sq_nonneg (a - b))]

theorem third_sum_le_sq_sum_div_sum (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : (a + b + c) / 3 ≤ (a ^ 2 + b ^ 2 + c ^ 2) / (a + b + c) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

theorem abs_add_le_two_mul_max_abs (a b : ℝ) : |a + b| ≤ 2 * max |a| |b| := by linarith [abs_add_le a b, le_max_left |a| |b|, le_max_right |a| |b|]

theorem two_mul_cross_le_sum_sq (x y z : ℝ) : 2 * (x * y + y * z - z * x) ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
  nlinarith [sq_nonneg (x - y + z)]

theorem nat_add_le_mul_add_one (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ a * b + 1 := by nlinarith

theorem max_sq_le_sq_add_sq (a b : ℝ) : (max a b) ^ 2 ≤ a ^ 2 + b ^ 2 := by
  rcases max_choice a b with h | h <;> rw [h] <;> nlinarith

theorem sqrt_two_bounds : 7 / 5 < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 := ⟨(Real.lt_sqrt (by norm_num)).2 (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

theorem pow_one_add_le_one_add_mul (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : (1 + x) ^ n ≤ 1 + ((2 : ℝ) ^ n - 1) * x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) : (1:ℝ) ≤ 2^k)) h0) (sub_nonneg.2 h1), mul_le_mul_of_nonneg_right ih (by linarith : (0:ℝ) ≤ 1 + x)]

theorem exp_neg_le_inv_one_add (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp x])

theorem nat_mul_log_le_mul_sub_one (n : ℕ) (x : ℝ) (hx : 0 < x) : (n : ℝ) * Real.log x ≤ (n : ℝ) * (x - 1) := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) n.cast_nonneg

theorem fib_succ_mul_fib_succ_le_fib_add_succ (m n : ℕ) : Nat.fib (m + 1) * Nat.fib (n + 1) ≤ Nat.fib (m + n + 1) := Nat.fib_add m n ▸ Nat.le_add_left _ _

theorem nat_two_mul_le_sq (n : ℕ) (h : 2 ≤ n) : 2 * n ≤ n ^ 2 := by nlinarith

theorem add_le_one_add_mul_of_le_one (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ha1 : a ≤ 1) (hb1 : b ≤ 1) : a + b ≤ 1 + a * b := by nlinarith

theorem two_abs_le_one_add_sq (x : ℝ) : 2 * |x| ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]

theorem two_mul_sq_le_fourth_add_one (x : ℝ) : 2 * x ^ 2 ≤ x ^ 4 + 1 := by
  linear_combination sq_nonneg (x ^ 2 - 1)

theorem nat_succ_lt_two_pow_of_two_le (n : ℕ) (h : 2 ≤ n) : n + 1 < 2 ^ n := by
  induction n, h using Nat.le_induction <;> simp [pow_succ] <;> omega

theorem harmonic_three_le_arith_three (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 / (1 / a + 1 / b + 1 / c) ≤ (a + b + c) / 3 := by
  have h : 3 / (1 / a + 1 / b + 1 / c) = 3 * a * b * c / (a * b + b * c + c * a) := by
    field_simp <;> ring
  rw [h, div_le_div_iff₀ (by positivity) (by norm_num)]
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
  rw [add_div' _ _ _ hx.ne, div_le_iff_of_neg hx]
  nlinarith [sq_nonneg (x + 1)]

theorem sum_le_cyclic_sq_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a + b + c ≤ a ^ 2 / b + b ^ 2 / c + c ^ 2 / a := by
  have h : ∀ x y : ℝ, 0 < y → 2*x - y ≤ x^2/y := fun x y h => by
    rw [le_div_iff₀ h]; nlinarith [sq_nonneg (x-y)]
  linarith [h a b hb, h b c hc, h c a ha]

theorem six_le_sum_div_add (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 6 ≤ (a + b) / c + (b + c) / a + (c + a) / b := by
  rw [div_add_div _ _ hc.ne' ha.ne', div_add_div _ _ (by positivity) hb.ne', le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg ha.le (sq_nonneg (b-c)), mul_nonneg hb.le (sq_nonneg (c-a)), mul_nonneg hc.le (sq_nonneg (a-b))]

theorem sum_pairs_le_third_of_sum_eq_one (a b c : ℝ) (h : a + b + c = 1) : a * b + b * c + c * a ≤ 1 / 3 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem prod_le_one_twenty_seventh_of_sum_eq_one (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) : a * b * c ≤ 1 / 27 := by
  obtain rfl : c = 1 - a - b := by linarith
  nlinarith [mul_nonneg ha (sq_nonneg (b - (1 - a - b))), mul_nonneg hb (sq_nonneg (a - (1 - a - b))), mul_nonneg hc (sq_nonneg (a - b)), sq_nonneg (a - b), sq_nonneg (a - (1 - a - b)), sq_nonneg (b - (1 - a - b))]

theorem half_le_sq_add_sq_of_add_eq_one (a b : ℝ) (h : a + b = 1) : 1 / 2 ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - 1/2), sq_nonneg (b - 1/2)]

theorem three_quarter_sq_le_sq_add_mul_add_sq (x y : ℝ) : 3 / 4 * (x + y) ^ 2 ≤ x ^ 2 + x * y + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

theorem half_sq_add_sq_le_sq_sub_mul_add_sq (x y : ℝ) : (x ^ 2 + y ^ 2) / 2 ≤ x ^ 2 - x * y + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

theorem six_mul_prod_le_sum_sq_mul_add (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 6 * (a * b * c) ≤ a ^ 2 * (b + c) + b ^ 2 * (c + a) + c ^ 2 * (a + b) := by
  nlinarith [sq_nonneg (b-c), sq_nonneg (c-a), sq_nonneg (a-b)]

theorem nine_mul_prod_le_sum_mul_sum_sq (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 9 * (a * b * c) ≤ (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem mul_sum_le_sum_sq_four (a b c d : ℝ) : a * (b + c + d) ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  nlinarith [sq_nonneg (a - 2 * b), sq_nonneg (a - 2 * c), sq_nonneg (a - 2 * d), sq_nonneg a]

theorem nat_sq_sum_three_le (a b c : ℕ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg ((a:ℤ) - b), sq_nonneg ((b:ℤ) - c), sq_nonneg ((c:ℤ) - a)]

theorem nat_two_mul_add_one_le_three_pow (n : ℕ) : 2 * n + 1 ≤ 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    omega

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

theorem sum_factorial_le_factorial (n : ℕ) : ∑ i ∈ Finset.range n, Nat.factorial i ≤ Nat.factorial n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ]
    rcases k with _ | k
    · simp
    · nlinarith [Nat.factorial_pos (k+1)]

theorem two_pow_mul_factorial_le_factorial_two_mul (n : ℕ) : 2 ^ n * Nat.factorial n ≤ Nat.factorial (2 * n) := Nat.two_pow_mul_factorial_le_factorial_two_mul n

theorem sum_inv_factorial_lt_three (n : ℕ) : ∑ i ∈ Finset.range n, 1 / (Nat.factorial i : ℝ) < 3 := by
  have := Real.sum_le_exp_of_nonneg zero_le_one n
  have h := Real.exp_one_lt_d9
  norm_num at h
  simp only [one_pow] at this
  linarith

theorem one_add_inv_pow_lt_three (n : ℕ) : (1 + 1 / (n : ℝ)) ^ n < 3 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · calc (1+1/(n:ℝ))^n ≤ (Real.exp (1/n))^n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1/(n:ℝ))]) n
      _ = Real.exp 1 := by
        rw [← Real.exp_nat_mul, mul_one_div_cancel (by exact_mod_cast hn.ne')]
      _ < 3 := by linarith [Real.exp_one_lt_d9]

theorem one_add_div_pow_le_exp (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : (1 + x / (n : ℝ)) ^ n ≤ Real.exp x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using Real.one_le_exp hx
  · have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    calc (1 + x / (n:ℝ)) ^ n ≤ (Real.exp (x / (n:ℝ))) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (x / (n:ℝ))]) n
      _ = Real.exp x := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp

theorem one_sub_inv_pow_le_exp_neg_one (n : ℕ) (hn : 1 ≤ n) : (1 - 1 / (n : ℝ)) ^ n ≤ Real.exp (-1) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 - 1/(n:ℝ) ≤ Real.exp (-(1/(n:ℝ))) := by
    linarith [Real.add_one_le_exp (-(1/(n:ℝ)))]
  exact (pow_le_pow_left₀ (by rw [sub_nonneg, div_le_one (by linarith)]; exact hn1) h1 n).trans_eq
    (by rw [← Real.exp_nat_mul, mul_neg, mul_one_div_cancel (by norm_cast; omega)])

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

theorem log_succ_sub_log_bounds (x : ℝ) (hx : 0 < x) : 1 / (x + 1) ≤ Real.log (x + 1) - Real.log x ∧ Real.log (x + 1) - Real.log x ≤ 1 / x := by
  have hx1 : x + 1 ≠ 0 := by positivity
  have := Real.log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
  have := Real.log_div hx1 hx.ne'
  have := Real.log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
  have := Real.log_div hx.ne' hx1
  have : (x+1)/x - 1 = 1/x := by
    field_simp <;> ring
  have : x/(x+1) - 1 = -(1/(x+1)) := by
    field_simp <;> ring
  constructor <;> linarith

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

theorem floor_two_mul_le_two_mul_floor_add_one (x : ℝ) : Int.floor (2 * x) ≤ 2 * Int.floor x + 1 := Int.lt_add_one_iff.1 (Int.floor_lt.2 (by push_cast; linarith [Int.lt_floor_add_one x]))

theorem min_le_sqrt_mul_le_max (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : min a b ≤ Real.sqrt (a * b) ∧ Real.sqrt (a * b) ≤ max a b := by
  constructor
  · have := Real.sqrt_le_sqrt (mul_le_mul (min_le_left a b) (min_le_right a b) (le_min ha hb) ha)
    rwa [Real.sqrt_mul_self (le_min ha hb)] at this
  · have := Real.sqrt_le_sqrt (mul_le_mul (le_max_left a b) (le_max_right a b) hb (ha.trans (le_max_left a b)))
    rwa [Real.sqrt_mul_self (ha.trans (le_max_left a b))] at this

theorem add_le_sqrt_two_of_sq_add_sq_eq_one (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : x + y ≤ Real.sqrt 2 := (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (x - y)]))

theorem mul_le_half_of_sq_add_sq_eq_one (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : x * y ≤ 1 / 2 := by
  nlinarith [sq_nonneg (x - y)]

theorem four_le_add_four_div (x : ℝ) (hx : 0 < x) : 4 ≤ x + 4 / x := by
  rw [← sub_le_iff_le_add', le_div_iff₀ hx]
  nlinarith [sq_nonneg (x-2)]

theorem three_le_add_inv_sub_one (x : ℝ) (hx : 1 < x) : 3 ≤ x + 1 / (x - 1) := by
  have : 3 - x ≤ 1 / (x - 1) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (x - 2)]
  linarith

theorem sq_mul_one_sub_le_four_twentyseventh (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ^ 2 * (1 - x) ≤ 4 / 27 := by
  nlinarith [mul_nonneg (sq_nonneg (x-2/3)) h0, sq_nonneg (x-2/3)]

theorem sq_le_self_iff_mem_Icc (x : ℝ) : x ^ 2 ≤ x ↔ 0 ≤ x ∧ x ≤ 1 := by
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg x, sq_nonneg (x - 1)]
  · rintro ⟨a, b⟩
    nlinarith [mul_nonneg a (sub_nonneg.2 b)]

theorem trisection_points_strict_between (a b : ℝ) (h : a < b) : a < (2 * a + b) / 3 ∧ (2 * a + b) / 3 < (a + 2 * b) / 3 ∧ (a + 2 * b) / 3 < b := by and_intros <;> linarith

theorem abs_add_abs_le_abs_add_add_abs_sub (a b : ℝ) : |a| + |b| ≤ |a + b| + |a - b| := by
  rcases abs_cases a with ⟨h, -⟩ | ⟨h, -⟩ <;>
  rcases abs_cases b with ⟨g, -⟩ | ⟨g, -⟩ <;>
  linarith [le_abs_self (a + b), neg_abs_le (a + b), le_abs_self (a - b), neg_abs_le (a - b)]

theorem sq_le_abs_of_abs_le_one (x : ℝ) (h : |x| ≤ 1) : x ^ 2 ≤ |x| := by nlinarith [abs_nonneg x, sq_abs x]

theorem four_mul_mul_le_sq_of_root (a b c x : ℝ) (h : a * x ^ 2 + b * x + c = 0) : 4 * a * c ≤ b ^ 2 := by
  linear_combination 4 * a * h + sq_nonneg (2 * a * x + b)

theorem sub_sq_div_le_quadratic (a b c x : ℝ) (ha : 0 < a) : c - b ^ 2 / (4 * a) ≤ a * x ^ 2 + b * x + c := by
  nlinarith [sq_nonneg (2*a*x+b), div_mul_cancel₀ (b^2) (by positivity : (4*a) ≠ 0), ha]

theorem sum_mul_le_half_sum_sq_add_sum_sq (n : ℕ) (x y : ℕ → ℝ) : ∑ i ∈ Finset.range n, x i * y i ≤ ((∑ i ∈ Finset.range n, (x i) ^ 2) + ∑ i ∈ Finset.range n, (y i) ^ 2) / 2 := by
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i - y i)]

theorem pow_add_pow_mul_add_le_two_mul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) : (x ^ n + y ^ n) * (x + y) ≤ 2 * (x ^ (n + 1) + y ^ (n + 1)) := by
  rw [pow_succ, pow_succ]
  rcases le_total x y with h | h
  · nlinarith [pow_le_pow_left₀ hx h n]
  · nlinarith [pow_le_pow_left₀ hy h n]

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

theorem one_sub_pow_le_mul_one_sub (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : 1 - x ^ n ≤ (n : ℝ) * (1 - x) := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.2 (pow_le_one₀ h0 h1 (n := k))) (sub_nonneg.2 h1), pow_succ x k]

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

theorem cube_arith_mean_le_arith_mean_cube (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : ((a + b) / 2) ^ 3 ≤ (a ^ 3 + b ^ 3) / 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem titu_three_terms (a b c x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (a + b + c) ^ 2 / (x + y + z) ≤ a ^ 2 / x + b ^ 2 / y + c ^ 2 / z := by
  have key : ∀ u v p q : ℝ, 0 < p → 0 < q →
      (u + v) ^ 2 / (p + q) ≤ u ^ 2 / p + v ^ 2 / q := by
    intro u v p q hp hq
    have h : u ^ 2 / p + v ^ 2 / q - (u + v) ^ 2 / (p + q)
        = (u * q - v * p) ^ 2 / (p * q * (p + q)) := by
      field_simp
      ring
    linarith [show 0 ≤ (u * q - v * p) ^ 2 / (p * q * (p + q)) by positivity]
  linarith [key (a + b) c (x + y) z (by positivity) hz, key a b x y hx hy]

theorem schur_product_form (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b - c) * (b + c - a) * (c + a - b) ≤ a * b * c := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;> rcases le_total a c with h3 | h3 <;>
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3),
    mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3),
    sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

theorem two_div_one_add_mul_le_inv_one_add_sq_add (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 1 ≤ x * y) : 2 / (1 + x * y) ≤ 1 / (1 + x ^ 2) + 1 / (1 + y ^ 2) := by
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 hxy) (sq_nonneg (x - y))]

theorem one_le_sq_sum_div_pairs (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 1 ≤ (a ^ 2 + b ^ 2 + c ^ 2) / (a * b + b * c + c * a) := by
  rw [one_le_div (by positivity)]
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem one_add_sqrt_mul_sq_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (1 + Real.sqrt (a * b)) ^ 2 ≤ (1 + a) * (1 + b) := by
  nlinarith [Real.sq_sqrt (mul_nonneg ha hb), Real.sqrt_nonneg (a * b), sq_nonneg (a - b)]

theorem nat_mul_succ_le_two_pow_succ (n : ℕ) : n * (n + 1) ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rcases k with _ | _ | k
    · norm_num
    · norm_num
    · rw [pow_succ]; nlinarith

theorem sum_fib_lt_fib_succ (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib i < Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, show k + 1 + 1 = k + 2 from rfl, Nat.fib_add_two]
    omega

theorem sum_sqrt_le_card_mul_sqrt (n : ℕ) : ∑ i ∈ Finset.range n, Real.sqrt (i : ℝ) ≤ (n : ℝ) * Real.sqrt (n : ℝ) := by
  simpa using Finset.sum_le_card_nsmul (Finset.range n) (fun i : ℕ => Real.sqrt (i : ℝ)) (Real.sqrt n) fun i hi => Real.sqrt_le_sqrt (by exact_mod_cast (Finset.mem_range.mp hi).le)

theorem max_add_le_max_add_max (a b c d : ℝ) : max (a + c) (b + d) ≤ max a b + max c d := max_add_add_le_max_add_max

theorem abs_convex_comb_le (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : |t * a + (1 - t) * b| ≤ t * |a| + (1 - t) * |b| := (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 h1)])

theorem add_div_add_le_max_div (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) : (a + c) / (b + d) ≤ max (a / b) (c / d) := by
  rw [div_le_iff₀ (add_pos hb hd)]
  have h1 := (div_le_iff₀ hb).1 (le_max_left (a / b) (c / d))
  have h2 := (div_le_iff₀ hd).1 (le_max_right (a / b) (c / d))
  nlinarith

theorem sqrt_sq_add_le_add_div (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) : Real.sqrt (a ^ 2 + b) ≤ a + b / (2 * a) := Real.sqrt_le_iff.2 ⟨by positivity, by field_simp; nlinarith [sq_nonneg b]⟩

theorem mul_exp_one_le_exp (x : ℝ) : Real.exp 1 * x ≤ Real.exp x := by
  rw [show x = x - 1 + 1 by ring, Real.exp_add]
  nlinarith [Real.add_one_le_exp (x - 1), Real.exp_pos 1]

theorem log_le_sqrt (x : ℝ) (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  linarith [Real.log_sqrt hx.le, Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < Real.sqrt x / 2), Real.log_div (Real.sqrt_pos.mpr hx).ne' (two_ne_zero : (2:ℝ) ≠ 0), Real.log_two_lt_d9]

theorem abs_add_four_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by linarith [abs_add_le (a + b + c) d, abs_add_three a b c]

theorem abs_sq_sub_sq_le (a b : ℝ) : |a ^ 2 - b ^ 2| ≤ (|a| + |b|) * |a - b| := by
  rw [show a ^ 2 - b ^ 2 = (a + b) * (a - b) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le a b) (abs_nonneg _)

theorem quartic_alternating_pos (x : ℝ) : 0 < x ^ 4 - x ^ 3 + x ^ 2 - x + 1 := by
  nlinarith [sq_nonneg (x^2 - x/2), sq_nonneg (x - 2/3)]

theorem two_mul_cube_le_fourth_add_sq (x : ℝ) : 2 * x ^ 3 ≤ x ^ 4 + x ^ 2 := by
  nlinarith [sq_nonneg (x^2 - x)]

theorem sq_add_cube_le_pow_five_add_one (x : ℝ) (hx : 0 ≤ x) : x ^ 2 + x ^ 3 ≤ x ^ 5 + 1 := by
  nlinarith [sq_nonneg (x-1), mul_nonneg hx hx, pow_nonneg hx 3]

theorem two_le_add_of_mul_eq_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a * b = 1) : 2 ≤ a + b := by nlinarith [sq_nonneg (a - b)]

theorem four_le_inv_add_inv_of_add_eq_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + b = 1) : 4 ≤ 1 / a + 1 / b := by
  rw [div_add_div _ _ ha.ne' hb.ne', le_div_iff₀ (mul_pos ha hb)]
  nlinarith [sq_nonneg (a - b)]

theorem pairs_nonpos_of_sum_zero (a b c : ℝ) (h : a + b + c = 0) : a * b + b * c + c * a ≤ 0 := by
  nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, mul_self_eq_zero.2 h]

theorem neg_half_le_pairs_of_sq_sum_one (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) : -(1 / 2) ≤ a * b + b * c + c * a := by
  nlinarith [sq_nonneg (a + b + c)]

theorem chebyshev_three_terms (a b c x y z : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (hxy : x ≤ y) (hyz : y ≤ z) : (a + b + c) * (x + y + z) ≤ 3 * (a * x + b * y + c * z) := by nlinarith

theorem nat_sq_le_factorial (n : ℕ) (h : 4 ≤ n) : n ^ 2 ≤ Nat.factorial n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ, sq]
    exact Nat.mul_le_mul_left _ (le_trans (by nlinarith) ih)

theorem nat_le_choose_two (n : ℕ) (h : 3 ≤ n) : n ≤ Nat.choose n 2 := by
  rw [Nat.choose_two_right]
  apply (Nat.le_div_iff_mul_le two_pos).2
  apply Nat.mul_le_mul_left
  omega

theorem fib_sq_le_fib_two_mul_succ (n : ℕ) : Nat.fib n ^ 2 ≤ Nat.fib (2 * n + 1) := by simp [Nat.fib_two_mul_add_one]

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
      rw [Finset.sum_range_succ, ih, pow_succ]
      push_cast
      field_simp
      ring
  rw [h]
  linarith [show (0:ℝ) < (2*(n:ℝ)+4)/2^n by positivity]

theorem one_add_le_inv_one_sub (x : ℝ) (hx : x < 1) : 1 + x ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg x]

theorem abs_sin_le_abs (x : ℝ) : |Real.sin x| ≤ |x| := Real.abs_sin_le_abs

theorem sq_arith_mean_le_arith_mean_sq (a b : ℝ) : ((a + b) / 2) ^ 2 ≤ (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem pow_five_add_pow_five_ge (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b ^ 3 + a ^ 3 * b ^ 2 ≤ a ^ 5 + b ^ 5 := by
  nlinarith [(by positivity : 0 ≤ (a-b)^2*((a+b)*(a^2+a*b+b^2)))]

theorem half_sum_le_cyclic_sq_div_add (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : (a + b + c) / 2 ≤ a ^ 2 / (a + b) + b ^ 2 / (b + c) + c ^ 2 / (c + a) := by
  have h : ∀ x y : ℝ, 0 < x → 0 < y → (3*x-y)/4 ≤ x^2/(x+y) := fun x y hx hy => by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (x-y)]
  linarith [h a b ha hb, h b c hb hc, h c a hc ha]

theorem nat_mul_floor_le_floor_nat_mul (n : ℕ) (x : ℝ) : (n : ℤ) * Int.floor x ≤ Int.floor ((n : ℝ) * x) := Int.le_floor.2 (by push_cast; gcongr; apply Int.floor_le)

theorem exists_two_pow_gt (x : ℝ) : ∃ n : ℕ, x < (2 : ℝ) ^ n := pow_unbounded_of_one_lt x one_lt_two

theorem min_mul_min_le_min_mul (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) : min a b * min c d ≤ min (a * c) (b * d) := by apply le_min <;> gcongr <;> simp [*]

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

theorem div_one_add_sq_le_quarter (x : ℝ) (hx : 0 ≤ x) : x / (1 + x) ^ 2 ≤ 1 / 4 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (1 - x)]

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

theorem quarter_le_cube_add_cube_of_add_eq_one (x y : ℝ) (h : x + y = 1) : 1 / 4 ≤ x ^ 3 + y ^ 3 := by
  obtain rfl : y = 1 - x := by linarith
  nlinarith [sq_nonneg (x - 1/2)]

theorem pow_succ_sub_pow_succ_le (n : ℕ) (x y : ℝ) (hy : 0 ≤ y) (hxy : y ≤ x) : x ^ (n + 1) - y ^ (n + 1) ≤ ((n : ℝ) + 1) * x ^ n * (x - y) := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    linear_combination mul_le_mul_of_nonneg_left ih (hy.trans hxy) + mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hxy (k+1)) (sub_nonneg.mpr hxy)

theorem sum_range_pow_le_pow_succ (n k : ℕ) : ∑ i ∈ Finset.range n, i ^ k ≤ n ^ (k + 1) := by
  have := Finset.sum_le_card_nsmul (Finset.range n) (fun i => i ^ k) (n ^ k) fun i hi => Nat.pow_le_pow_left (Finset.mem_range.mp hi).le k
  simpa [pow_succ'] using this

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
