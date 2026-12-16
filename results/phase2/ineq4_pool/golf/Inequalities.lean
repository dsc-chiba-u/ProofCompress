import Mathlib

namespace Inequalities

theorem sqrt_mul_le_arith_mean (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a * b) ≤ (a + b) / 2 := by
  nlinarith [Real.sq_sqrt (mul_nonneg ha hb), Real.sqrt_nonneg (a * b), sq_nonneg (a - b)]

theorem mul_le_half_sum_sq (a b : ℝ) : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by linarith [two_mul_le_add_sq a b]

theorem sq_add_le_two_mul_sum_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

theorem cauchy_schwarz_two_dim (a b c d : ℝ) : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a * d - b * c)]

theorem nat_four_mul_le_sq_add (a b : ℕ) : 4 * (a * b) ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg ((a:ℤ) - b)]

theorem sq_le_two_pow_of_four_le (n : ℕ) (h : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith [Nat.mul_le_mul_right n hn]

theorem sum_inv_sq_le_two_sub_inv (n : ℕ) (h : 1 ≤ n) : ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) ^ 2) ≤ 2 - 1 / (n : ℝ) := by
  induction n, h using Nat.le_induction with
  | base =>
    norm_num
  | succ n hn ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have h1 : 1/(n:ℝ) - 1/((n:ℝ)+1) = 1/((n:ℝ)*((n:ℝ)+1)) := by
      field_simp
      ring
    have h2 : 1/(((n:ℝ)+1)^2) ≤ 1/((n:ℝ)*((n:ℝ)+1)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    linarith

theorem two_pow_le_two_mul_factorial (n : ℕ) : 2 ^ n ≤ 2 * n.factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simp
    · rw [pow_succ, Nat.factorial_succ]
      nlinarith [Nat.factorial_pos (k + 1)]

theorem nesbitt_inequality (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 / 2 ≤ a / (b + c) + b / (c + a) + c / (a + b) := by
  rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]

theorem mul_add_le_sum_sq_three (a b c : ℝ) : a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem three_mul_pairwise_le_sq_sum (a b c : ℝ) : 3 * (a * b + b * c + c * a) ≤ (a + b + c) ^ 2 := by nlinarith [sq_nonneg (a - b), sq_nonneg (a + b - 2 * c)]

theorem two_le_add_inv (x : ℝ) (hx : 0 < x) : 2 ≤ x + 1 / x := by
  rw [← sub_nonneg, show x + 1 / x - 2 = (x - 1) ^ 2 / x by field_simp; ring]
  positivity

theorem div_one_add_sq_le_half (x : ℝ) : x / (1 + x ^ 2) ≤ 1 / 2 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x - 1)]

theorem cube_sum_ge_mixed (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b + a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by
  nlinarith [sq_nonneg (a - b)]

theorem sqrt_add_le_sqrt_add_sqrt (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]⟩

theorem factorial_le_pow_self (n : ℕ) : n.factorial ≤ n ^ n := Nat.factorial_le_pow n

theorem two_pow_le_factorial_succ (n : ℕ) : 2 ^ n ≤ (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.factorial_succ]
    nlinarith [Nat.zero_le (n * (n+1).factorial)]

theorem two_mul_add_one_lt_two_pow (n : ℕ) (h : 3 ≤ n) : 2 * n + 1 < 2 ^ n := by
  induction n, h using Nat.le_induction <;> simp_all [pow_succ] <;> omega

theorem convex_combination_le_max (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : t * a + (1 - t) * b ≤ max a b := by
  nlinarith [mul_nonneg h0 (sub_nonneg.2 (le_max_left a b)), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (le_max_right a b))]

theorem arith_mean_le_sqrt_mean_sq (a b : ℝ) : (a + b) / 2 ≤ Real.sqrt ((a ^ 2 + b ^ 2) / 2) := (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (a - b)]))

theorem harmonic_mean_le_geometric_mean (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 * a * b / (a + b) ≤ Real.sqrt (a * b) := by
  have hab : 0 < a + b := by linarith
  rw [div_le_iff₀ hab]
  have hs := Real.mul_self_sqrt (mul_pos ha hb).le
  have hs0 := Real.sqrt_nonneg (a * b)
  have h2 : 2 * Real.sqrt (a * b) ≤ a + b := by
    nlinarith [sq_nonneg (a - b)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) hs0]

theorem twenty_seven_mul_le_cube_sum (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a), mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg hc ha]

theorem three_mul_prod_le_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 3 * (a * b * c) ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (add_nonneg (add_nonneg (sq_nonneg (a-b)) (sq_nonneg (b-c))) (sq_nonneg (c-a)))]

theorem sum_range_sq_le_cube (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i ^ 2 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [sq_nonneg k]

theorem sum_inv_mul_succ_lt_one (n : ℕ) : ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) < 1 := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = 1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  rw [h]
  linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]

theorem two_mul_sq_le_fourth_pow_add_one (x : ℝ) : 2 * x ^ 2 ≤ x ^ 4 + 1 := by
  nlinarith [sq_nonneg (x ^ 2 - 1)]

theorem four_mul_one_sub_le_one (x : ℝ) : 4 * (x * (1 - x)) ≤ 1 := by
  nlinarith [sq_nonneg (2*x - 1)]

theorem div_one_add_mono (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : a / (1 + a) ≤ b / (1 + b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem sin_mul_cos_le_half (x : ℝ) : Real.sin x * Real.cos x ≤ 1 / 2 := by
  nlinarith [sq_nonneg (Real.sin x - Real.cos x), Real.sin_sq_add_cos_sq x]

theorem nat_mul_le_sq_add_div_four (a b : ℕ) : a * b ≤ (a + b) ^ 2 / 4 := by
  rw [Nat.le_div_iff_mul_le four_pos]
  nlinarith [sq_nonneg ((a:ℤ) - b)]

theorem one_add_mul_add_choose_two_le_pow (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : 1 + (n : ℝ) * x + ((n : ℝ) * ((n : ℝ) - 1) / 2) * x ^ 2 ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : (0:ℝ) ≤ (k:ℝ)*((k:ℝ)-1) := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp
      · have : (1:ℝ) ≤ k := by exact_mod_cast h
        nlinarith
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : (0:ℝ) ≤ 1+x), pow_succ (1+x) k, mul_nonneg h1 (pow_nonneg hx 3)]

theorem fib_le_two_pow (n : ℕ) : Nat.fib n ≤ 2 ^ n := by
  induction n using Nat.twoStepInduction <;> simp_all [Nat.fib_add_two, pow_add] <;> omega

theorem two_mul_sum_range_le_sq (n : ℕ) : 2 * ∑ i ∈ Finset.range n, i ≤ n ^ 2 := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> nlinarith

theorem cube_le_sq_of_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ^ 3 ≤ x ^ 2 := pow_le_pow_of_le_one h0 h1 (by norm_num)

theorem two_mul_abs_mul_le_sum_sq (a b : ℝ) : 2 * |a * b| ≤ a ^ 2 + b ^ 2 := by simpa [abs_mul, mul_assoc] using two_mul_le_add_sq |a| |b|

theorem mul_div_add_le_quarter_add (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a * b / (a + b) ≤ (a + b) / 4 := by
  rw [div_le_iff₀ (add_pos ha hb)]
  nlinarith [sq_nonneg (a - b)]

theorem add_add_mul_le_sq_sum_add_one (a b : ℝ) : a + b + a * b ≤ a ^ 2 + b ^ 2 + 1 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b - 2)]

theorem cube_mul_add_mul_cube_le_fourth_sum (a b : ℝ) : a ^ 3 * b + a * b ^ 3 ≤ a ^ 4 + b ^ 4 := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a+b)]

theorem sq_avg_le_avg_sq (a b : ℝ) : ((a + b) / 2) ^ 2 ≤ (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem mul_le_quarter_of_add_eq_one (a b : ℝ) (h : a + b = 1) : a * b ≤ 1 / 4 := by nlinarith [sq_nonneg (a - b)]

theorem four_le_inv_add_inv_of_add_eq_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + b = 1) : 4 ≤ 1 / a + 1 / b := by
  obtain rfl : b = 1 - a := by linarith
  rw [div_add_div _ _ ha.ne' hb.ne', le_div_iff₀ (mul_pos ha hb)]
  nlinarith [sq_nonneg (2*a-1)]

theorem eight_mul_le_prod_add (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 8 * (a * b * c) ≤ (a + b) * (b + c) * (c + a) := by
  nlinarith [sq_nonneg (b - c), sq_nonneg (c - a), sq_nonneg (a - b)]

theorem four_le_add_mul_inv_add_inv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 ≤ (a + b) * (1 / a + 1 / b) := by
  rw [div_add_div _ _ ha.ne' hb.ne', mul_div_assoc', le_div_iff₀ (mul_pos ha hb)]
  nlinarith [sq_nonneg (a-b)]

theorem nat_le_sq_of_one_le (n : ℕ) (h : 1 ≤ n) : n ≤ n ^ 2 := by nlinarith

theorem one_add_two_mul_le_three_pow (n : ℕ) : 1 + 2 * n ≤ 3 ^ n := by
  induction n <;> simp [pow_succ] at * <;> omega

theorem two_mul_sub_one_le_sq (x : ℝ) : 2 * x - 1 ≤ x ^ 2 := by
  nlinarith [sq_nonneg (x - 1)]

theorem sin_add_cos_sq_le_two (x : ℝ) : (Real.sin x + Real.cos x) ^ 2 ≤ 2 := by
  nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x - Real.cos x)]

theorem div_one_add_lt_one (x : ℝ) (hx : 0 ≤ x) : x / (1 + x) < 1 := by rw [div_lt_one] <;> linarith

theorem two_le_exp_add_exp_neg (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]

theorem sqrt_le_half_add_one (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ≤ (x + 1) / 2 := by nlinarith [sq_nonneg (Real.sqrt x - 1), Real.sq_sqrt hx]

theorem three_sq_sum_le_three_mul_sum_sq (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

theorem nine_le_sum_mul_sum_inv (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 9 ≤ (a + b + c) * (1 / a + 1 / b + 1 / c) := by
  rw [show (a + b + c) * (1 / a + 1 / b + 1 / c) = (a + b + c) * (b * c + a * c + a * b) / (a * b * c) by field_simp, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (a - c)), mul_nonneg hc.le (sq_nonneg (a - b))]

theorem two_mul_cross_le_sum_sq_three (x y z : ℝ) : 2 * x * y + 2 * y * z - 2 * z * x ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
  nlinarith [sq_nonneg (x - y + z)]

theorem abs_add_div_one_add_abs_le (a b : ℝ) : |a + b| / (1 + |a + b|) ≤ |a| / (1 + |a|) + |b| / (1 + |b|) := by
  have hx := abs_nonneg a
  have hy := abs_nonneg b
  have hs0 := abs_nonneg (a + b)
  have hs := abs_add_le a b
  generalize |a| = x at *
  generalize |b| = y at *
  generalize |a + b| = s at *
  have h1 : s / (1 + s) ≤ (x + y) / (1 + (x + y)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hx hy, mul_nonneg (mul_nonneg hx hy) hx, mul_nonneg (mul_nonneg hx hy) hy]
  exact h1.trans h2

theorem log_le_div_exp_one (x : ℝ) (hx : 0 < x) : Real.log x ≤ x / Real.exp 1 := by
  have := Real.add_one_le_exp (Real.log x - 1)
  rw [Real.exp_sub, Real.exp_log hx] at this
  linarith

theorem one_sub_inv_le_log (x : ℝ) (hx : 0 < x) : 1 - 1 / x ≤ Real.log x := by rw [one_div]; exact Real.one_sub_inv_le_log_of_pos hx

theorem sin_add_cos_le_sqrt_two (x : ℝ) : Real.sin x + Real.cos x ≤ Real.sqrt 2 := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x - Real.cos x)]

theorem central_choose_le_four_pow (n : ℕ) : Nat.choose (2 * n) n ≤ 4 ^ n := (Nat.choose_le_two_pow _ _).trans (by rw [pow_mul]; norm_num)

theorem three_mul_sum_range_sq_le_cube (n : ℕ) : 3 * ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [Nat.zero_le k, Nat.zero_le (k^2)]

theorem rearrangement_two_terms (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : a * d + b * c ≤ a * c + b * d := by nlinarith

theorem titu_two_terms (a b x y : ℝ) (hx : 0 < x) (hy : 0 < y) : (a + b) ^ 2 / (x + y) ≤ a ^ 2 / x + b ^ 2 / y := by
  rw [div_add_div _ _ hx.ne' hy.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (a*y-b*x), mul_pos hx hy]

theorem four_div_add_le_inv_add_inv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 / (a + b) ≤ 1 / a + 1 / b := by
  rw [div_add_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (a - b)]

theorem two_le_div_add_div (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 ≤ a / b + b / a := by
  rw [div_add_div _ _ hb.ne' ha.ne', le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a - b)]

theorem third_le_sum_sq_of_add_eq_one (a b c : ℝ) (h : a + b + c = 1) : 1 / 3 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b - 2 * c)]

theorem pairwise_sum_le_third_of_add_eq_one (a b c : ℝ) (h : a + b + c = 1) : a * b + b * c + c * a ≤ 1 / 3 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem cube_avg_le_avg_cube (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : ((a + b) / 2) ^ 3 ≤ (a ^ 3 + b ^ 3) / 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem sqrt_add_sqrt_le_sqrt_two_mul_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt a + Real.sqrt b ≤ Real.sqrt (2 * (a + b)) := by
  rw [Real.le_sqrt (by positivity) (by linarith)]
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b), Real.sq_sqrt ha, Real.sq_sqrt hb]

theorem sqrt_sub_sqrt_le_sqrt_sub (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) : Real.sqrt a - Real.sqrt b ≤ Real.sqrt (a - b) := by
  rw [sub_le_iff_le_add, Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [Real.sq_sqrt (sub_nonneg.2 hab), Real.sq_sqrt hb, mul_nonneg (Real.sqrt_nonneg (a - b)) (Real.sqrt_nonneg b)]⟩

theorem sqrt_le_self_of_one_le (x : ℝ) (hx : 1 ≤ x) : Real.sqrt x ≤ x := by rw [Real.sqrt_le_iff]; constructor <;> nlinarith

theorem sqrt_sq_add_sq_le_abs_add_abs (x y : ℝ) : Real.sqrt (x ^ 2 + y ^ 2) ≤ |x| + |y| := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_abs x, sq_abs y, mul_nonneg (abs_nonneg x) (abs_nonneg y)]⟩

theorem cube_le_two_pow_of_ten_le (n : ℕ) (h : 10 ≤ n) : n ^ 3 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith [Nat.mul_le_mul_right n hn, Nat.mul_le_mul_right (n*n) hn]

theorem nat_two_mul_le_sq_add_sq (a b : ℕ) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg ((a : ℤ) - b)]

theorem factorial_mul_factorial_le_factorial_add (n m : ℕ) : n.factorial * m.factorial ≤ (n + m).factorial := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add n m)

theorem two_mul_choose_two_le_sq (n : ℕ) : 2 * n.choose 2 ≤ n ^ 2 := by
  rw [Nat.choose_two_right, sq]
  have := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  omega

theorem fib_add_two_le_two_mul_fib_succ (n : ℕ) : Nat.fib (n + 2) ≤ 2 * Nat.fib (n + 1) := by
  rw [Nat.fib_add_two]
  have := Nat.fib_mono (n.le_add_right 1)
  omega

theorem sum_range_half_pow_lt_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i < 2 := by
  rw [geom_sum_eq (by norm_num), div_lt_iff_of_neg (by norm_num)]
  linarith [pow_pos (by norm_num : (0:ℝ) < 1/2) n]

theorem sqrt_le_sum_inv_sqrt (n : ℕ) : Real.sqrt (n : ℝ) ≤ ∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hb : 0 < Real.sqrt ((n:ℝ)+1) := by positivity
    have ha2 := Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    have hb2 := Real.sq_sqrt (by positivity : (0:ℝ) ≤ (n:ℝ)+1)
    have key : Real.sqrt ((n:ℝ)+1) - Real.sqrt n ≤ 1 / Real.sqrt ((n:ℝ)+1) := by
      rw [le_div_iff₀ hb]
      nlinarith [mul_nonneg (Real.sqrt_nonneg (n:ℝ)) (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith : (n:ℝ) ≤ n+1)))]
    push_cast
    linarith

theorem min_le_avg_and_avg_le_max (a b : ℝ) : min a b ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ max a b := by
  constructor <;> linarith [min_le_left a b, min_le_right a b, le_max_left a b, le_max_right a b]

theorem abs_add_three_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := abs_add_three a b c

theorem cauchy_schwarz_three_dim (a b c d e f : ℝ) : (a * d + b * e + c * f) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) * (d ^ 2 + e ^ 2 + f ^ 2) := by
  nlinarith [sq_nonneg (a * e - b * d), sq_nonneg (a * f - c * d), sq_nonneg (b * f - c * e)]

theorem mul_sum_le_sum_fourth_pow (a b c : ℝ) : a * b * c * (a + b + c) ≤ a ^ 4 + b ^ 4 + c ^ 4 := by
  nlinarith [sq_nonneg (a^2 - b^2), sq_nonneg (b^2 - c^2), sq_nonneg (c^2 - a^2), sq_nonneg (a*b - b*c), sq_nonneg (b*c - c*a), sq_nonneg (c*a - a*b)]

theorem add_pow_four_le_eight_mul (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  nlinarith [sq_nonneg (a^2-b^2), sq_nonneg ((a-b)^2)]

theorem one_sub_le_inv_one_add (x : ℝ) (hx : 0 ≤ x) : 1 - x ≤ 1 / (1 + x) := by rw [le_div_iff₀ (by linarith)]; nlinarith

theorem sqrt_one_add_le_one_add_half (x : ℝ) (hx : -1 ≤ x) : Real.sqrt (1 + x) ≤ 1 + x / 2 := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · linarith
  · nlinarith [sq_nonneg x]

theorem two_le_one_add_inv_pow (n : ℕ) (h : 1 ≤ n) : 2 ≤ (1 + 1 / (n : ℝ)) ^ n := by
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have := one_add_mul_le_pow (a := 1/(n:ℝ)) (by linarith [show (0:ℝ) ≤ 1/n by positivity]) n
  rw [mul_one_div_cancel hn] at this
  linarith

theorem nat_add_le_mul_add_one (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ a * b + 1 := by nlinarith

theorem two_pow_le_factorial_of_four_le (n : ℕ) (h : 4 ≤ n) : 2 ^ n ≤ n.factorial := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul (by omega) ih

theorem succ_sq_le_two_mul_sq_of_three_le (n : ℕ) (h : 3 ≤ n) : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith [h]

theorem three_mul_sub_two_le_cube (x : ℝ) (hx : 0 ≤ x) : 3 * x - 2 ≤ x ^ 3 := by
  nlinarith [mul_nonneg (sq_nonneg (x - 1)) hx, sq_nonneg (x - 1)]

theorem two_le_sq_add_inv_sq (x : ℝ) (hx : x ≠ 0) : 2 ≤ x ^ 2 + 1 / x ^ 2 := by
  rw [one_div, ← inv_pow]
  nlinarith [sq_nonneg (x - x⁻¹), mul_inv_cancel₀ hx]

theorem two_le_abs_add_inv (x : ℝ) (hx : x ≠ 0) : 2 ≤ |x + 1 / x| := by
  have h : x * (1 / x) = 1 := by field_simp
  have := sq_le_sq.1 (show (2:ℝ)^2 ≤ (x + 1 / x)^2 by nlinarith [sq_nonneg (x - 1 / x)])
  rwa [abs_two] at this

theorem div_lt_add_div_add_of_lt (a b c : ℝ) (hb : 0 < b) (hab : a < b) (hc : 0 < c) : a / b < (a + c) / (b + c) := by
  rw [div_lt_div_iff₀ hb (by linarith)]
  nlinarith [mul_pos hc (sub_pos.2 hab)]

theorem div_le_add_div_add_of_div_le (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) (h : a / b ≤ c / d) : a / b ≤ (a + c) / (b + d) := by
  rw [div_le_div_iff₀ hb hd] at h
  rw [div_le_div_iff₀ hb (add_pos hb hd)]
  nlinarith

theorem exp_le_inv_one_sub (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le, show Real.exp x * Real.exp (-x) = 1 by rw [← Real.exp_add]; simp]

theorem two_mul_exp_avg_le_exp_add_exp (a b : ℝ) : 2 * Real.exp ((a + b) / 2) ≤ Real.exp a + Real.exp b := by
  have h1 := Real.exp_add (a/2) (b/2)
  have h2 := Real.exp_add (a/2) (a/2)
  have h3 := Real.exp_add (b/2) (b/2)
  rw [add_halves] at h2 h3
  rw [← add_div] at h1
  nlinarith [sq_nonneg (Real.exp (a/2) - Real.exp (b/2))]

theorem div_one_add_le_log_one_add (x : ℝ) (hx : 0 ≤ x) : x / (1 + x) ≤ Real.log (1 + x) := by
  have hpos : (0:ℝ) < 1 + x := by linarith
  have hne : (1 + x) ≠ 0 := hpos.ne'
  have h := Real.one_sub_inv_le_log_of_pos hpos
  rwa [show 1 - (1 + x)⁻¹ = x / (1 + x) by field_simp <;> ring] at h

theorem add_cube_le_four_mul_sum_cubes (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  nlinarith [sq_nonneg (a - b)]

theorem sum_range_two_pow_lt (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := by
  induction n <;> simp_all [Finset.sum_range_succ, pow_succ] <;> omega

theorem add_div_one_add_le_sum_div_one_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) / (1 + a + b) ≤ a / (1 + a) + b / (1 + b) := by
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) ha, mul_nonneg (mul_nonneg ha hb) hb]

theorem sub_sq_le_two_mul_sum_sq (a b : ℝ) : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a + b)]

theorem four_mul_le_sq_add_real (a b : ℝ) : 4 * (a * b) ≤ (a + b) ^ 2 := by linarith [four_mul_le_sq_add a b]

theorem two_le_sq_add_sq_of_add_eq_two (a b : ℝ) (h : a + b = 2) : 2 ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]

theorem mul_le_avg_cube_three (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : a * b * c ≤ ((a + b + c) / 3) ^ 3 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c), ha, hb, hc]

theorem two_fifty_six_mul_le_pow_four_sum (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) : 256 * (a * b * c * d) ≤ (a + b + c + d) ^ 4 := by
  have h1 : 4*(a*b) ≤ (a+b)^2 := by nlinarith [sq_nonneg (a-b)]
  have h2 : 4*(c*d) ≤ (c+d)^2 := by nlinarith [sq_nonneg (c-d)]
  have h3 : 4*((a+b)*(c+d)) ≤ (a+b+c+d)^2 := by nlinarith [sq_nonneg (a+b-c-d)]
  nlinarith [pow_le_pow_left₀ (by positivity) h3 2, mul_le_mul h1 h2 (by positivity) (by positivity)]

theorem sq_sum_four_le_four_mul_sum_sq (a b c d : ℝ) : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b + c - d), sq_nonneg (a + b - c - d), sq_nonneg (a - b - c + d)]

theorem four_mul_le_pow_four_add_three (x : ℝ) : 4 * x ≤ x ^ 4 + 3 := by nlinarith [sq_nonneg (x^2-1), sq_nonneg (x-1)]

theorem four_mul_prod_le_sum_pow_four (a b c d : ℝ) : 4 * (a * b * c * d) ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 := by
  nlinarith [sq_nonneg (a^2 - b^2), sq_nonneg (c^2 - d^2), sq_nonneg (a*b - c*d)]

theorem schur_inequality_degree_one (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ a * (a - b) * (a - c) + b * (b - a) * (b - c) + c * (c - a) * (c - b) := by
  have key : ∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x →
      0 ≤ x*(x-y)*(x-z)+y*(y-x)*(y-z)+z*(z-x)*(z-y) := fun x y z hz h h' => by
    nlinarith [mul_nonneg (sq_nonneg (x-y)) (by linarith : (0:ℝ) ≤ x+y-z),
      mul_nonneg hz (mul_nonneg (sub_nonneg.2 (h.trans h')) (sub_nonneg.2 h))]
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3 <;>
  first
  | nlinarith [key a b c hc ‹_› ‹_›]
  | nlinarith [key a c b hb ‹_› ‹_›]
  | nlinarith [key b a c hc ‹_› ‹_›]
  | nlinarith [key b c a ha ‹_› ‹_›]
  | nlinarith [key c a b hb ‹_› ‹_›]
  | nlinarith [key c b a ha ‹_› ‹_›]

theorem triangle_product_le_mul (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b - c) * (b + c - a) * (c + a - b) ≤ a * b * c := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;> rcases le_total a c with h3 | h3 <;>
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
    mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3),
    sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]

theorem cyclic_sq_mul_le_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : a ^ 2 * b + b ^ 2 * c + c ^ 2 * a ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  nlinarith [mul_nonneg ha (sq_nonneg (a-b)), mul_nonneg hb (sq_nonneg (a-b)), mul_nonneg hb (sq_nonneg (b-c)), mul_nonneg hc (sq_nonneg (b-c)), mul_nonneg hc (sq_nonneg (c-a)), mul_nonneg ha (sq_nonneg (c-a))]

theorem three_mul_prod_sum_le_sq_pairwise (a b c : ℝ) : 3 * (a * b * c * (a + b + c)) ≤ (a * b + b * c + c * a) ^ 2 := by
  nlinarith [sq_nonneg (a*b - b*c), sq_nonneg (b*c - c*a), sq_nonneg (c*a - a*b)]

theorem two_mul_sum_le_sum_sq_add_three (a b c : ℝ) : 2 * (a + b + c) ≤ a ^ 2 + b ^ 2 + c ^ 2 + 3 := by
  nlinarith [sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg (c - 1)]

theorem mixed_fifth_pow_le_sum_fifth_pow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 ≤ a ^ 5 + b ^ 5 := by
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (a-b)) (add_nonneg ha hb)) (add_nonneg (add_nonneg (sq_nonneg a) (mul_nonneg ha hb)) (sq_nonneg b))]

theorem mul_le_young_with_eps (a b ε : ℝ) (hε : 0 < ε) : a * b ≤ ε * a ^ 2 / 2 + b ^ 2 / (2 * ε) := by
  nlinarith [sq_nonneg (ε*a-b), div_mul_cancel₀ (b^2) (by positivity : (2*ε) ≠ 0)]

theorem cyclic_div_sum_between_one_and_two (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 1 < a / (a + b) + b / (b + c) + c / (c + a) ∧ a / (a + b) + b / (b + c) + c / (c + a) < 2 := by
  have h1 : a + b ≠ 0 := by positivity
  have h2 : b + c ≠ 0 := by positivity
  have h3 : c + a ≠ 0 := by positivity
  have h4 : (a + b) * (b + c) ≠ 0 := by positivity
  have h5 : (0:ℝ) < (a + b) * (b + c) * (c + a) := by positivity
  rw [div_add_div _ _ h1 h2, div_add_div _ _ h4 h3, lt_div_iff₀ h5, div_lt_iff₀ h5]
  constructor <;> nlinarith [mul_pos (mul_pos ha ha) hb, mul_pos (mul_pos ha ha) hc, mul_pos (mul_pos hb hb) ha, mul_pos (mul_pos hb hb) hc, mul_pos (mul_pos hc hc) ha, mul_pos (mul_pos hc hc) hb, mul_pos (mul_pos ha hb) hc]

theorem eight_mul_sum_mul_pairwise_le_nine_mul_prod_add (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 8 * ((a + b + c) * (a * b + b * c + c * a)) ≤ 9 * ((a + b) * (b + c) * (c + a)) := by
  nlinarith [sq_nonneg (b - c), sq_nonneg (c - a), sq_nonneg (a - b)]

theorem one_sub_sq_le_inv_one_add_sq (x : ℝ) : 1 - x ^ 2 ≤ 1 / (1 + x ^ 2) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x ^ 2)]

theorem sq_le_abs_of_abs_le_one (x : ℝ) (h : |x| ≤ 1) : x ^ 2 ≤ |x| := by nlinarith [abs_nonneg x, sq_abs x]

theorem min_le_sqrt_mul_and_sqrt_mul_le_max (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : min a b ≤ Real.sqrt (a * b) ∧ Real.sqrt (a * b) ≤ max a b := by
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨?_, ?_⟩⟩ <;>
    nlinarith [min_le_left a b, min_le_right a b, le_max_left a b, le_max_right a b, lt_min ha hb,
      mul_le_mul (min_le_left a b) (min_le_right a b) (lt_min ha hb).le ha.le,
      mul_le_mul (le_max_left a b) (le_max_right a b) hb.le (ha.le.trans (le_max_left a b))]

theorem sqrt_lt_self_of_one_lt (x : ℝ) (hx : 1 < x) : Real.sqrt x < x := by
  rw [Real.sqrt_lt' (by linarith)]
  nlinarith

theorem self_le_sqrt_of_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ≤ Real.sqrt x := (Real.le_sqrt h0 h0).2 (by nlinarith)

theorem sqrt_succ_sub_sqrt_le_inv (x : ℝ) (hx : 0 < x) : Real.sqrt (x + 1) - Real.sqrt x ≤ 1 / (2 * Real.sqrt x) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt (x + 1) - Real.sqrt x), Real.sq_sqrt hx.le, Real.sq_sqrt (by linarith : (0:ℝ) ≤ x + 1)]

theorem sum_inv_sqrt_le_two_sqrt (n : ℕ) : ∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have ha2 := Real.sq_sqrt (by positivity : (0:ℝ) ≤ k+1)
    have hb2 := Real.sq_sqrt (by positivity : (0:ℝ) ≤ k)
    have : 1 / Real.sqrt ((k:ℝ)+1) ≤ 2*Real.sqrt ((k:ℝ)+1) - 2*Real.sqrt (k:ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (Real.sqrt ((k:ℝ)+1) - Real.sqrt (k:ℝ))]
    push_cast
    linarith

theorem log_le_two_mul_sqrt_sub_one (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * (Real.sqrt x - 1) := by
  linarith [Real.log_sqrt hx.le, Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)]

theorem exp_neg_le_inv_one_add (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp x])

theorem sub_one_le_mul_log (x : ℝ) (hx : 0 < x) : x - 1 ≤ x * Real.log x := by
  have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hx) hx.le
  rwa [mul_sub, mul_one, mul_inv_cancel₀ hx.ne'] at h

theorem prod_one_add_le_exp_sum (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) : ∏ i ∈ Finset.range n, (1 + f i) ≤ Real.exp (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
    apply mul_le_mul ih
    · have := Real.add_one_le_exp (f n)
      linarith
    · have := hf n
      linarith
    · exact (Real.exp_pos _).le

theorem one_add_sum_le_prod_one_add (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) : 1 + ∑ i ∈ Finset.range n, f i ≤ ∏ i ∈ Finset.range n, (1 + f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    nlinarith [hf n, Finset.sum_nonneg fun i (_ : i ∈ Finset.range n) => hf i]

theorem one_sub_pow_le_inv_one_add_mul (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : (1 - x) ^ n ≤ 1 / (1 + (n : ℝ) * x) := by
  have hb := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ x) n
  have h2 : (1-x)^n*(1+x)^n ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
  rw [le_div_iff₀ (by nlinarith [mul_nonneg n.cast_nonneg h0])]
  nlinarith [pow_nonneg (by linarith : 0 ≤ 1 - x) n]

theorem four_mul_sum_range_cube_le_pow_four (n : ℕ) : 4 * ∑ i ∈ Finset.range n, i ^ 3 ≤ n ^ 4 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [Nat.zero_le (k ^ 2), Nat.zero_le k]

theorem three_pow_le_factorial_of_seven_le (n : ℕ) (h : 7 ≤ n) : 3 ^ n ≤ n.factorial := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ, Nat.factorial_succ, mul_comm]
    exact Nat.mul_le_mul (by omega) ih

theorem nat_le_fib_succ (n : ℕ) : n ≤ Nat.fib (n + 1) := by
  have key : ∀ n : ℕ, n ≤ Nat.fib (n + 1) ∧ n + 1 ≤ Nat.fib (n + 2) := by
    intro n
    induction n with
    | zero => simp [Nat.fib_two]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hp : 0 < Nat.fib (k + 1) := Nat.fib_pos.2 (by omega)
      have h2' : k + 1 ≤ Nat.fib (k + 1 + 1) := ih.2
      rw [Nat.fib_add_two]
      omega
  exact (key n).1

theorem three_halves_pow_le_fib_add_two (n : ℕ) : ((3 : ℝ) / 2) ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  have h : ∀ n : ℕ, (3/2:ℝ)^n ≤ Nat.fib (n+2) ∧ (3/2:ℝ)^(n+1) ≤ Nat.fib (n+3) := by
    intro n
    induction n with
    | zero => norm_num [show Nat.fib 2 = 1 by decide, show Nat.fib 3 = 2 by decide]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show Nat.fib (k+1+3) = Nat.fib (k+2) + Nat.fib (k+3) from Nat.fib_add_two]
      push_cast
      have hp : (0:ℝ) < (3/2)^k := by positivity
      have e1 : (3/2:ℝ)^(k+1) = (3/2)^k * (3/2) := by ring
      have e2 : (3/2:ℝ)^(k+1+1) = (3/2)^k * (9/4) := by ring
      linarith [ih.1, ih.2]
  exact (h n).1

theorem pow_four_le_two_pow_of_sixteen_le (n : ℕ) (h : 16 ≤ n) : n ^ 4 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    nlinarith [pow_succ 2 n, Nat.mul_le_mul_right (n^3) hn, Nat.mul_le_mul_right (n^2) hn, Nat.mul_le_mul_right n hn]

theorem two_pow_le_central_choose (n : ℕ) : 2 ^ n ≤ Nat.choose (2 * n) n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [← Nat.centralBinom_eq_two_mul_choose] at ih ⊢
    have h2 : (k+1) * 2^(k+1) ≤ (k+1) * (k+1).centralBinom := by
      rw [Nat.succ_mul_centralBinom_succ, pow_succ]
      nlinarith [Nat.zero_le (k * k.centralBinom)]
    exact Nat.le_of_mul_le_mul_left h2 (Nat.succ_pos k)

theorem nat_add_sq_le_two_mul_sq_add (a b : ℕ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg ((a:ℤ) - b)]

theorem abs_sin_mul_cos_le_half (x : ℝ) : |Real.sin x * Real.cos x| ≤ 1 / 2 := by
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (Real.sin x - Real.cos x), sq_nonneg (Real.sin x + Real.cos x), Real.sin_sq_add_cos_sq x]

theorem abs_div_one_add_sq_le_half (x : ℝ) : |x| / (1 + x ^ 2) ≤ 1 / 2 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

theorem self_le_exp_sub_one (x : ℝ) : x ≤ Real.exp (x - 1) := by simpa using Real.add_one_le_exp (x - 1)

theorem log_add_log_le_two_mul_log_avg (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : Real.log a + Real.log b ≤ 2 * Real.log ((a + b) / 2) := by
  rw [← Real.log_mul ha.ne' hb.ne', show 2 * Real.log ((a+b)/2) = Real.log (((a+b)/2)^2) by rw [Real.log_pow]; norm_num]
  exact Real.log_le_log (mul_pos ha hb) (by nlinarith [sq_nonneg (a-b)])

theorem titu_three_terms (a b c x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (a + b + c) ^ 2 / (x + y + z) ≤ a ^ 2 / x + b ^ 2 / y + c ^ 2 / z := by
  obtain ⟨p, rfl⟩ : ∃ p, a = p * x := ⟨a / x, by field_simp⟩
  obtain ⟨q, rfl⟩ : ∃ q, b = q * y := ⟨b / y, by field_simp⟩
  obtain ⟨r, rfl⟩ : ∃ r, c = r * z := ⟨c / z, by field_simp⟩
  have h : ∀ t u : ℝ, 0 < u → (t * u) ^ 2 / u = t ^ 2 * u := fun t u h => by
    rw [div_eq_iff h.ne']; ring
  rw [h p x hx, h q y hy, h r z hz, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (mul_pos hx hy).le (sq_nonneg (p - q)),
    mul_nonneg (mul_pos hx hz).le (sq_nonneg (p - r)),
    mul_nonneg (mul_pos hy hz).le (sq_nonneg (q - r))]

theorem abs_sub_le_max_of_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |a - b| ≤ max a b := by
  rw [abs_le]
  constructor <;> linarith [le_max_left a b, le_max_right a b]

theorem abs_add_abs_le_sqrt_two_mul_sum_sq (x y : ℝ) : |x| + |y| ≤ Real.sqrt (2 * (x ^ 2 + y ^ 2)) := (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]))

theorem cube_sum_le_nine_mul_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b + c) ^ 3 ≤ 9 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a-b)), mul_nonneg (add_nonneg hb hc) (sq_nonneg (b-c)), mul_nonneg (add_nonneg ha hc) (sq_nonneg (a-c)), mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (a-b)), mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (b-c)), mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (a-c))]

theorem sum_inv_sq_lt_two (n : ℕ) : ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) ^ 2) < 2 := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) ^ 2) ≤ 2 - 2 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hk : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
      have : 1 / (((k:ℝ) + 1) ^ 2) ≤ 2 / ((k:ℝ) + 1) - 2 / (((k + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg hk hk]
      linarith
  have h1 := h n
  have h2 : 0 < 2 / ((n : ℝ) + 1) := by positivity
  linarith

theorem log_succ_le_sum_inv (n : ℕ) : Real.log ((n : ℝ) + 1) ≤ ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have := Real.log_le_sub_one_of_pos (x := ((k:ℝ)+1+1)/((k:ℝ)+1)) (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at this
    have e : ((k:ℝ)+1+1)/((k:ℝ)+1) - 1 = 1/((k:ℝ)+1) := by field_simp <;> ring
    push_cast
    linarith

theorem floor_add_le_floor_add_floor_add_one (x y : ℝ) : ⌊x + y⌋ ≤ ⌊x⌋ + ⌊y⌋ + 1 := by
  rw [Int.floor_le_iff]
  push_cast
  linarith [Int.lt_floor_add_one x, Int.lt_floor_add_one y]

theorem three_le_div_add_div_add_div_cyclic (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 ≤ a / b + b / c + c / a := by
  rw [div_add_div _ _ hb.ne' hc.ne', div_add_div _ _ (by positivity) ha.ne', le_div_iff₀ (by positivity)]
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;> rcases le_total a c with h3 | h3 <;>
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3), sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a), mul_pos ha hb, mul_pos hb hc, mul_pos ha hc]

theorem avg_pow_le_avg_pow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : ((a + b) / 2) ^ n ≤ (a ^ n + b ^ n) / 2 := by
  convert (convexOn_pow n).2 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 hb)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 2 <;>
    simp only [smul_eq_mul] <;> ring

theorem two_mul_sq_mul_sq_le_pow_four_add (a b : ℝ) : 2 * (a ^ 2 * b ^ 2) ≤ a ^ 4 + b ^ 4 := by
  nlinarith [sq_nonneg (a^2 - b^2)]

theorem mul_sum_le_sum_sq_mul_sq (a b c : ℝ) : a * b * c * (a + b + c) ≤ a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2 := by
  nlinarith [sq_nonneg (a*b - b*c), sq_nonneg (b*c - c*a), sq_nonneg (c*a - a*b)]

theorem two_mul_sub_le_sq_div (a b : ℝ) (hb : 0 < b) : 2 * a - b ≤ a ^ 2 / b := by
  rw [le_div_iff₀ hb]
  nlinarith [sq_nonneg (a - b)]

theorem four_le_add_four_div (x : ℝ) (hx : 0 < x) : 4 ≤ x + 4 / x := by
  have h : 4 / x * x = 4 := div_mul_cancel₀ 4 hx.ne'
  nlinarith [sq_nonneg (x - 2)]

theorem add_inv_le_neg_two (x : ℝ) (hx : x < 0) : x + 1 / x ≤ -2 := by
  nlinarith [mul_one_div_cancel hx.ne, sq_nonneg (x + 1)]

theorem three_quarter_sq_add_le_sq_add_mul_add_sq (a b : ℝ) : 3 / 4 * (a + b) ^ 2 ≤ a ^ 2 + a * b + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem quarter_sq_add_le_sq_sub_mul_add_sq (a b : ℝ) : (a + b) ^ 2 / 4 ≤ a ^ 2 - a * b + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem two_div_one_add_mul_le_sum_inv_one_add_sq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 1 ≤ a * b) : 2 / (1 + a * b) ≤ 1 / (1 + a ^ 2) + 1 / (1 + b ^ 2) := by
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 h) (sq_nonneg (a - b))]

theorem sq_div_one_add_pow_four_le_half (x : ℝ) : x ^ 2 / (1 + x ^ 4) ≤ 1 / 2 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x^2 - 1)]

theorem inv_sq_succ_le_inv_sub_inv_succ (n : ℕ) (h : 1 ≤ n) : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
  have hx : (0:ℝ) < n := by exact_mod_cast h
  rw [div_sub_div _ _ hx.ne' (by positivity), div_le_div_iff₀ (by positivity) (mul_pos hx (by positivity))]
  nlinarith

theorem cube_le_three_mul_sum_range_succ_sq (n : ℕ) : n ^ 3 ≤ 3 * ∑ i ∈ Finset.range (n + 1), i ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    calc (k+1)^3 ≤ k^3 + 3*(k+1)^2 := by nlinarith [sq_nonneg k, Nat.zero_le k]
      _ ≤ 3 * ∑ i ∈ Finset.range (k + 1), i ^ 2 + 3*(k+1)^2 := Nat.add_le_add_right ih _
      _ = _ := by ring

theorem pow_four_le_four_mul_sum_range_succ_cube (n : ℕ) : n ^ 4 ≤ 4 * ∑ i ∈ Finset.range (n + 1), i ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ]; nlinarith [Nat.zero_le (k ^ 2), Nat.zero_le k]

theorem choose_mul_factorial_le_pow (n k : ℕ) : n.choose k * k.factorial ≤ n ^ k := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow n k

theorem four_pow_le_mul_central_choose (n : ℕ) : 4 ^ n ≤ (2 * n + 1) * Nat.choose (2 * n) n := Nat.four_pow_le_two_mul_add_one_mul_central_binom n

theorem one_add_inv_pow_le_exp_one (n : ℕ) (h : 1 ≤ n) : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
  calc _ ≤ Real.exp (1/(n:ℝ)) ^ n := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1/(n:ℝ))]) n
    _ = _ := by rw [← Real.exp_nat_mul, mul_one_div_cancel (by norm_cast; omega : (n:ℝ) ≠ 0)]

theorem mul_exp_neg_le_exp_neg_one (x : ℝ) : x * Real.exp (-x) ≤ Real.exp (-1) := by
  rw [show (-1:ℝ) = (x-1) + -x by ring, Real.exp_add]
  gcongr
  linarith [Real.add_one_le_exp (x-1)]

theorem sq_div_two_le_exp (x : ℝ) (hx : 0 ≤ x) : x ^ 2 / 2 ≤ Real.exp x := by linarith [Real.quadratic_le_exp_of_nonneg hx]

theorem half_le_log_two : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]

theorem floor_two_mul_le_two_mul_floor_add_one (x : ℝ) : ⌊2 * x⌋ ≤ 2 * ⌊x⌋ + 1 := Int.lt_add_one_iff.1 (Int.floor_lt.2 (by push_cast; linarith [Int.lt_floor_add_one x]))

theorem nat_add_div_two_le_max (a b : ℕ) : (a + b) / 2 ≤ max a b := by omega

theorem nat_sq_mul_add_mul_sq_le_cube_add (a b : ℕ) : a ^ 2 * b + a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by
  have h : (a:ℤ)^2*b + a*b^2 ≤ (a:ℤ)^3+(b:ℤ)^3 := by
    nlinarith [mul_nonneg (add_nonneg (Int.natCast_nonneg a) (Int.natCast_nonneg b)) (sq_nonneg ((a:ℤ)-b))]
  exact_mod_cast h

theorem two_mul_fib_le_fib_add_two (n : ℕ) : 2 * Nat.fib n ≤ Nat.fib (n + 2) := by
  rw [Nat.fib_add_two]
  have := Nat.fib_mono (n.le_add_right 1)
  omega

theorem sum_range_geom_le_inv_one_sub (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) : ∑ i ∈ Finset.range n, r ^ i ≤ 1 / (1 - r) := by
  rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
  linarith [pow_nonneg h0 n]

theorem one_add_pow_le_inv_one_sub_mul_nat (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (h : (n : ℝ) * x < 1) : (1 + x) ^ n ≤ 1 / (1 - (n : ℝ) * x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx1 : x < 1 := by nlinarith
  rw [le_div_iff₀ (by linarith)]
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ -x by linarith) n
  have h1 : ((1 + x) * (1 + -x)) ^ n ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  rw [mul_pow] at h1
  nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ 1 + x) n]

theorem abs_sqrt_sub_sqrt_le_sqrt_abs_sub (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  apply Real.abs_le_sqrt
  rcases le_total (Real.sqrt a) (Real.sqrt b) with h | h <;>
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, le_abs_self (a - b), neg_abs_le (a - b),
      mul_nonneg (Real.sqrt_nonneg a) (sub_nonneg.2 h),
      mul_nonneg (Real.sqrt_nonneg b) (sub_nonneg.2 h)]

theorem abs_le_sqrt_sq_add_sq (x y : ℝ) : |x| ≤ Real.sqrt (x ^ 2 + y ^ 2) := Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg y))

theorem neg_sqrt_two_le_sin_add_cos (x : ℝ) : -Real.sqrt 2 ≤ Real.sin x + Real.cos x := (abs_le.mp (Real.abs_le_sqrt (by nlinarith [sq_nonneg (Real.sin x - Real.cos x), Real.sin_sq_add_cos_sq x]))).1

theorem half_le_sin_pow_four_add_cos_pow_four (x : ℝ) : 1 / 2 ≤ Real.sin x ^ 4 + Real.cos x ^ 4 := by
  nlinarith [sq_nonneg (Real.sin x ^ 2 - Real.cos x ^ 2), Real.sin_sq_add_cos_sq x]

theorem mul_mul_le_one_div_27_of_add_eq_one (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) : a * b * c ≤ 1 / 27 := by
  have hc' : c = 1 - a - b := by linarith
  subst hc'
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - (1 - a - b)), sq_nonneg (a - (1 - a - b)), mul_nonneg ha (sq_nonneg (b - (1 - a - b))), mul_nonneg hb (sq_nonneg (a - (1 - a - b))), mul_nonneg hc (sq_nonneg (a - b))]

theorem quarter_le_cube_add_cube_of_add_eq_one (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1) : 1 / 4 ≤ a ^ 3 + b ^ 3 := by
  obtain rfl : b = 1 - a := by linarith
  nlinarith [sq_nonneg (a - 1/2)]

theorem mul_sum_sq_le_three_mul_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) ≤ 3 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (a-c)]

theorem one_sub_sum_le_prod_one_sub (f : ℕ → ℝ) (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) (n : ℕ) : 1 - ∑ i ∈ Finset.range n, f i ≤ ∏ i ∈ Finset.range n, (1 - f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (h1 n)), mul_nonneg (Finset.sum_nonneg (s := Finset.range n) fun i _ => h0 i) (h0 n)]

theorem div_add_one_lt_succ_div (x : ℝ) (hx : 0 ≤ x) : x / (x + 1) < (x + 1) / (x + 2) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem half_add_le_sq_add_div (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : (a + b) / 2 ≤ (a ^ 2 + b ^ 2) / (a + b) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg (a - b)]

theorem harmonic_mean_le_arith_mean (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 * a * b / (a + b) ≤ (a + b) / 2 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a - b)]

theorem two_sub_le_inv (x : ℝ) (hx : 0 < x) : 2 - x ≤ 1 / x := by
  rw [le_div_iff₀ hx]
  nlinarith [sq_nonneg (x - 1)]

theorem sqrt_le_add_sq_div_two_mul (x a : ℝ) (hx : 0 ≤ x) (ha : 0 < a) : Real.sqrt x ≤ (x + a ^ 2) / (2 * a) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt x - a), Real.sq_sqrt hx]

theorem abs_add_abs_le_abs_add_add_abs_sub (a b : ℝ) : |a| + |b| ≤ |a + b| + |a - b| := by
  rcases abs_choice a with h | h <;> rcases abs_choice b with h' | h' <;>
  linarith [le_abs_self (a+b), neg_abs_le (a+b), le_abs_self (a-b), neg_abs_le (a-b)]

theorem min_le_harmonic_and_harmonic_le_max (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : min a b ≤ 2 * a * b / (a + b) ∧ 2 * a * b / (a + b) ≤ max a b := by
  have hab : 0 < a + b := by linarith
  exact ⟨(le_div_iff₀ hab).2 (by nlinarith [mul_le_mul_of_nonneg_right (min_le_right a b) ha.le, mul_le_mul_of_nonneg_right (min_le_left a b) hb.le]), (div_le_iff₀ hab).2 (by nlinarith [mul_le_mul_of_nonneg_right (le_max_left a b) hb.le, mul_le_mul_of_nonneg_right (le_max_right a b) ha.le])⟩

theorem sq_sum_range_le_mul_sum_sq (f : ℕ → ℝ) (n : ℕ) : (∑ i ∈ Finset.range n, f i) ^ 2 ≤ (n : ℝ) * ∑ i ∈ Finset.range n, f i ^ 2 := by simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := f)

theorem two_pow_mul_factorial_le_factorial_two_mul (n : ℕ) : 2 ^ n * n.factorial ≤ (2 * n).factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by ring, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    nlinarith [Nat.mul_le_mul_left (2*k+2) ih, Nat.zero_le (k*k*(2*k).factorial), Nat.zero_le (k*(2*k).factorial)]

theorem nat_sub_le_sub_add_sub (a b c : ℕ) : a - b ≤ (a - c) + (c - b) := tsub_le_tsub_add_tsub

theorem nat_add_div_le_div_add_div_add_one (a b c : ℕ) (hc : 0 < c) : (a + b) / c ≤ a / c + b / c + 1 := by
  rw [Nat.add_div hc]
  split_ifs <;> omega

theorem cube_le_cube_of_le (a b : ℝ) (h : a ≤ b) : a ^ 3 ≤ b ^ 3 := (Odd.strictMono_pow ⟨1, rfl⟩).monotone h

theorem mul_one_add_le_exp_add (x y : ℝ) (hx : -1 ≤ x) (hy : -1 ≤ y) : (1 + x) * (1 + y) ≤ Real.exp (x + y) := by
  rw [Real.exp_add]
  exact mul_le_mul (by linarith [Real.add_one_le_exp x]) (by linarith [Real.add_one_le_exp y]) (by linarith) (Real.exp_pos x).le

theorem log_add_le_log_two_add_log_add_log (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) : Real.log (a + b) ≤ Real.log 2 + Real.log a + Real.log b := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  rw [← Real.log_mul, ← Real.log_mul]
  · exact Real.log_le_log (by linarith) (by nlinarith)
  all_goals positivity

theorem inv_succ_le_log_one_add_inv (n : ℕ) (h : 1 ≤ n) : 1 / ((n : ℝ) + 1) ≤ Real.log (1 + 1 / (n : ℝ)) := by
  have h0 : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h2 : (n:ℝ) + 1 ≠ 0 := by positivity
  convert Real.one_sub_inv_le_log_of_pos (by positivity : 0 < 1 + 1/(n:ℝ)) using 1
  field_simp <;> ring

theorem sum_range_mul_two_pow_le (n : ℕ) : ∑ i ∈ Finset.range n, i * 2 ^ i ≤ n * 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith [Nat.zero_le (2^k)]

theorem sum_range_mul_factorial_lt_factorial (n : ℕ) : ∑ i ∈ Finset.range n, i * i.factorial < n.factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ]
    nlinarith

theorem cyclic_sq_div_ge_sum (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a + b + c ≤ a ^ 2 / b + b ^ 2 / c + c ^ 2 / a := by
  have key : ∀ x y : ℝ, 0 < y → 2*x - y ≤ x^2/y := fun x y hy => by
    rw [le_div_iff₀ hy]; nlinarith [sq_nonneg (x-y)]
  linarith [key a b hb, key b c hc, key c a ha]

theorem sum_sq_le_sq_sum_of_nonneg (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : a ^ 2 + b ^ 2 + c ^ 2 ≤ (a + b + c) ^ 2 := by nlinarith

theorem sum_sq_mul_sq_le_sum_pow_four (a b c : ℝ) : a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2 ≤ a ^ 4 + b ^ 4 + c ^ 4 := by
  nlinarith [sq_nonneg (a^2 - b^2), sq_nonneg (b^2 - c^2), sq_nonneg (c^2 - a^2)]

theorem sq_sum_sq_le_add_mul_add_cube (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a ^ 2 + b ^ 2) ^ 2 ≤ (a + b) * (a ^ 3 + b ^ 3) := by
  nlinarith [mul_nonneg ha hb, sq_nonneg (a-b)]

theorem mul_add_add_le_sq_add_sq_add_one (x y : ℝ) : x * y + x + y ≤ x ^ 2 + y ^ 2 + 1 := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x + y - 2)]

theorem succ_sq_le_two_pow_of_six_le (n : ℕ) (h : 6 ≤ n) : (n + 1) ^ 2 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith [ih, hn, Nat.mul_le_mul hn hn]

theorem sq_le_three_pow (n : ℕ) : n ^ 2 ≤ 3 ^ n := by
  have h : ∀ m : ℕ, 2 ≤ m → m ^ 2 ≤ 3 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have e : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
      rw [e]
      nlinarith [ih, hk, sq_nonneg k]
  by_cases hn : 2 ≤ n
  · exact h n hn
  · have hn' : n < 2 := by omega
    interval_cases n <;> norm_num

theorem five_mul_le_two_pow_of_five_le (n : ℕ) (h : 5 ≤ n) : 5 * n ≤ 2 ^ n := by
  induction n, h using Nat.le_induction <;> simp_all [pow_succ] <;> omega

theorem sum_range_factorial_le_factorial (n : ℕ) : ∑ i ∈ Finset.range n, i.factorial ≤ n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ]
    rcases n with _ | n
    · simp
    · nlinarith [Nat.zero_le (n * (n+1).factorial)]

theorem max_add_zero_le_add_max_zero (a b : ℝ) : max (a + b) 0 ≤ max a 0 + max b 0 := by
  apply max_le
  · linarith [le_max_left a 0, le_max_left b 0]
  · linarith [le_max_right a 0, le_max_right b 0]

theorem sq_mul_add_mul_sub_one_le_prod_sq_add_one (a b c : ℝ) : (a * b + b * c + c * a - 1) ^ 2 ≤ (a ^ 2 + 1) * (b ^ 2 + 1) * (c ^ 2 + 1) := by
  nlinarith [sq_nonneg (a + b + c - a * b * c)]

theorem sq_mul_sub_mul_le_prod_sum_sq (a b c d : ℝ) : (a * d - b * c) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a * c + b * d)]

theorem lt_sqrt_sq_add_one (x : ℝ) : x < Real.sqrt (x ^ 2 + 1) := by
  apply Real.lt_sqrt_of_sq_lt
  linarith

theorem ceil_add_le_ceil_add_ceil (x y : ℝ) : ⌈x + y⌉ ≤ ⌈x⌉ + ⌈y⌉ := Int.ceil_add_le x y

theorem fib_sq_le_mul_fib_succ (n : ℕ) : Nat.fib n ^ 2 ≤ Nat.fib n * Nat.fib (n + 1) := by
  rw [sq]
  exact Nat.mul_le_mul le_rfl (Nat.fib_mono n.le_succ)

theorem fib_add_three_le_three_mul_fib_succ (n : ℕ) : Nat.fib (n + 3) ≤ 3 * Nat.fib (n + 1) := by
  have : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_mono (n.le_add_right 1)
  omega

theorem nat_min_le_add_div_two (a b : ℕ) : min a b ≤ (a + b) / 2 := by omega

theorem six_mul_choose_three_le_cube (n : ℕ) : 6 * n.choose 3 ≤ n ^ 3 := (Nat.descFactorial_eq_factorial_mul_choose n 3).symm.trans_le (Nat.descFactorial_le_pow n 3)

theorem one_le_abs_sin_add_abs_cos_le_sqrt_two (x : ℝ) : 1 ≤ |Real.sin x| + |Real.cos x| ∧ |Real.sin x| + |Real.cos x| ≤ Real.sqrt 2 := by
  have h1 : |Real.sin x| ^ 2 + |Real.cos x| ^ 2 = 1 := by
    rw [sq_abs, sq_abs, Real.sin_sq_add_cos_sq]
  have hs := abs_nonneg (Real.sin x)
  have hc := abs_nonneg (Real.cos x)
  exact ⟨by nlinarith [mul_nonneg hs hc], le_trans (le_abs_self _) (Real.abs_le_sqrt (by nlinarith [sq_nonneg (|Real.sin x| - |Real.cos x|)]))⟩

theorem avg_three_le_sqrt_mean_sq (a b c : ℝ) : (a + b + c) / 3 ≤ Real.sqrt ((a ^ 2 + b ^ 2 + c ^ 2) / 3) := (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]))

theorem harmonic_three_le_avg_three (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 / (1 / a + 1 / b + 1 / c) ≤ (a + b + c) / 3 := by
  have h : 1/a+1/b+1/c = (b*c+a*c+a*b)/(a*b*c) := by
    field_simp <;> ring
  rw [h, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_nonneg ha.le (sq_nonneg (b-c)), mul_nonneg hb.le (sq_nonneg (c-a)), mul_nonneg hc.le (sq_nonneg (a-b))]

theorem div_add_div_le_max_div (a b c d : ℝ) (hc : 0 < c) (hd : 0 < d) : (a + b) / (c + d) ≤ max (a / c) (b / d) := by
  rw [div_le_iff₀ (add_pos hc hd)]
  nlinarith [(div_le_iff₀ hc).mp (le_max_left (a/c) (b/d)), (div_le_iff₀ hd).mp (le_max_right (a/c) (b/d))]

theorem chebyshev_two_terms (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : (a + b) * (c + d) ≤ 2 * (a * c + b * d) := by
  nlinarith

theorem cyclic_four_mul_le_sum_sq (a b c d : ℝ) : a * b + b * c + c * d + d * a ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  nlinarith [sq_nonneg (a - b + c - d), sq_nonneg (a - c), sq_nonneg (b - d)]

theorem nine_mul_prod_le_sum_mul_sum_sq (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 9 * (a * b * c) ≤ (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a), ha, hb, hc]

theorem four_le_inv_mul_of_add_le_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + b ≤ 1) : 4 ≤ 1 / (a * b) := by
  rw [le_div_iff₀ (mul_pos ha hb)]
  nlinarith [sq_nonneg (a - b), mul_pos ha hb, h, ha, hb]

theorem three_le_sq_add_two_div (x : ℝ) (hx : 0 < x) : 3 ≤ x ^ 2 + 2 / x := by
  nlinarith [div_mul_cancel₀ (2:ℝ) hx.ne', mul_nonneg (sq_nonneg (x-1)) hx.le, sq_nonneg (x-1)]

theorem abs_pow_succ_le_abs_of_abs_le_one (x : ℝ) (h : |x| ≤ 1) (n : ℕ) : |x| ^ (n + 1) ≤ |x| := pow_le_of_le_one (abs_nonneg x) h n.succ_ne_zero

theorem one_add_inv_pow_lt_three (n : ℕ) (h : 1 ≤ n) : (1 + 1 / (n : ℝ)) ^ n < 3 := by
  calc (1 + 1/(n:ℝ))^n ≤ Real.exp (1/n) ^ n := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1/(n:ℝ))]) n
    _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_one_div_cancel (Nat.cast_ne_zero.2 (by omega))]
    _ < 3 := Real.exp_one_lt_d9.trans (by norm_num)

theorem sum_inv_factorial_succ_le_two (n : ℕ) : ∑ i ∈ Finset.range n, 1 / ((i + 1).factorial : ℝ) ≤ 2 := by
  have key : ∀ m : ℕ, ∑ i ∈ Finset.range (m+1), 1/((i+1).factorial:ℝ) ≤ 2 - 1/((m+1).factorial:ℝ) := by
    intro m
    induction m with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hf : (0:ℝ) < ((k+1).factorial:ℝ) := by positivity
      have h2 : ((k+1+1).factorial:ℝ) = ((k:ℝ)+2) * ((k+1).factorial:ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [h2]
      have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
      have h3 : 1/(((k:ℝ)+2)*((k+1).factorial:ℝ)) ≤ 1/(2*((k+1).factorial:ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h4 : 1/(2*((k+1).factorial:ℝ)) = (1/((k+1).factorial:ℝ))/2 := by
        ring
      linarith
  rcases n with _ | m
  · simp
  · have : (0:ℝ) < 1/((m+1).factorial:ℝ) := by positivity
    linarith [key m]

theorem abs_mul_add_mul_le_sqrt_prod (a b c d : ℝ) : |a * c + b * d| ≤ Real.sqrt ((a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2)) := by
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (a*d - b*c)]

theorem three_mul_sq_mul_le_two_cube_add_cube (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 3 * (a ^ 2 * b) ≤ 2 * a ^ 3 + b ^ 3 := by
  nlinarith [mul_nonneg ha (sq_nonneg (a - b)), mul_nonneg hb (sq_nonneg (a - b))]

theorem two_le_add_of_mul_eq_one (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (h : x * y = 1) : 2 ≤ x + y := by nlinarith [sq_nonneg (x - y)]

theorem add_le_sqrt_two_of_sq_add_sq_eq_one (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : x + y ≤ Real.sqrt 2 := (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (x - y)]))

theorem nine_div_two_mul_sum_le_sum_inv_pairs (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 9 / (2 * (a + b + c)) ≤ 1 / (a + b) + 1 / (b + c) + 1 / (c + a) := by
  have hx : 0 < a + b := by linarith
  have hy : 0 < b + c := by linarith
  have hz : 0 < c + a := by linarith
  have hs : 0 < 2 * (a + b + c) := by linarith
  rw [div_add_div _ _ hx.ne' hy.ne', div_add_div _ _ (mul_pos hx hy).ne' hz.ne', div_le_div_iff₀ hs (mul_pos (mul_pos hx hy) hz)]
  nlinarith [mul_nonneg hx.le (sq_nonneg (b - a)), mul_nonneg hy.le (sq_nonneg (c - b)), mul_nonneg hz.le (sq_nonneg (a - c))]

theorem avg_pow_four_le_avg_pow_four (a b : ℝ) : ((a + b) / 2) ^ 4 ≤ (a ^ 4 + b ^ 4) / 2 := by
  nlinarith [sq_nonneg ((a+b)*(a-b)), sq_nonneg ((a-b)^2)]

theorem sq_add_le_mul_sq_add_inv_mul_sq (a b ε : ℝ) (hε : 0 < ε) : (a + b) ^ 2 ≤ (1 + ε) * a ^ 2 + (1 + 1 / ε) * b ^ 2 := by
  have : 0 ≤ (ε*a - b)^2 / ε := by positivity
  rw [← sub_nonneg]; convert this using 1; field_simp; ring

theorem weighted_sq_le_weighted_sq_sum (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t * a + (1 - t) * b) ^ 2 ≤ t * a ^ 2 + (1 - t) * b ^ 2 := by
  nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (a - b))]

theorem floor_mul_floor_le_floor_mul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : ⌊x⌋ * ⌊y⌋ ≤ ⌊x * y⌋ := by
  rw [Int.le_floor]
  push_cast
  exact mul_le_mul (Int.floor_le x) (Int.floor_le y) (by positivity) hx

theorem nat_div_add_div_le_add_div (a b c : ℕ) (hc : 0 < c) : a / c + b / c ≤ (a + b) / c := Nat.add_div_le_add_div a b c

theorem log_two_lt_one : Real.log 2 < 1 := by linarith [Real.log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num)]

theorem sq_mul_one_sub_le_four_div_27 (x : ℝ) (hx : 0 ≤ x) : x ^ 2 * (1 - x) ≤ 4 / 27 := by
  nlinarith [mul_nonneg hx (sq_nonneg (x - 2/3)), sq_nonneg (x - 2/3)]

theorem three_quarters_le_sq_add_self_add_one (x : ℝ) : 3 / 4 ≤ x ^ 2 + x + 1 := by
  nlinarith [sq_nonneg (x + 1/2)]

theorem pow_four_add_sq_le_pow_six_add_one (x : ℝ) : x ^ 4 + x ^ 2 ≤ x ^ 6 + 1 := by nlinarith [sq_nonneg (x^3-x), sq_nonneg (x^2-1)]

theorem sqrt_sq_add_one_le_abs_add_one (x : ℝ) : Real.sqrt (x ^ 2 + 1) ≤ |x| + 1 := Real.sqrt_le_iff.2 ⟨by positivity, by simp [add_sq]⟩

theorem nat_sq_sum_three_le_three_mul_sum_sq (a b c : ℕ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg ((a:ℤ)-b), sq_nonneg ((b:ℤ)-c), sq_nonneg ((a:ℤ)-c)]

theorem two_mul_factorial_le_factorial_succ (n : ℕ) (h : 1 ≤ n) : 2 * n.factorial ≤ (n + 1).factorial := by
  rw [Nat.factorial_succ]; exact Nat.mul_le_mul (by omega) le_rfl

theorem nat_choose_le_two_pow_bound (n k : ℕ) : n.choose k ≤ 2 ^ n := Nat.choose_le_two_pow n k

theorem sum_range_three_pow_lt (n : ℕ) : ∑ i ∈ Finset.range n, 3 ^ i < 3 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem log_sub_log_le_div_sub_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : Real.log a - Real.log b ≤ a / b - 1 := by
  rw [← Real.log_div ha.ne' hb.ne']
  exact Real.log_le_sub_one_of_pos (div_pos ha hb)

theorem mixed_pow_five_le_sum_pow_five (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 4 * b + a * b ^ 4 ≤ a ^ 5 + b ^ 5 := by
  nlinarith [show 0 ≤ (a-b)^2 * ((a+b)*(a^2+b^2)) by positivity]

theorem six_mul_prod_le_sum_mul_sq (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 6 * (a * b * c) ≤ a * (b ^ 2 + c ^ 2) + b * (c ^ 2 + a ^ 2) + c * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (b - c), sq_nonneg (c - a), sq_nonneg (a - b)]

theorem sq_mul_add_mul_le_prod_sum_sq (a b c d : ℝ) : (a * d + b * c) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a*c - b*d)]

theorem sq_add_le_mul_sq_add_one (x y : ℝ) : (x + y) ^ 2 ≤ (x ^ 2 + 1) * (y ^ 2 + 1) := by
  nlinarith [sq_nonneg (x*y-1)]

theorem two_mul_sub_sub_two_le_sq_add_sq (x y : ℝ) : 2 * (x - y) - 2 ≤ x ^ 2 + y ^ 2 := by
  nlinarith [sq_nonneg (x - 1), sq_nonneg (y + 1)]

theorem neg_half_le_div_one_add_sq (x : ℝ) : -(1 / 2) ≤ x / (1 + x ^ 2) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x + 1)]

theorem one_add_sq_le_two_mul_one_add_sq (x : ℝ) : (1 + x) ^ 2 ≤ 2 * (1 + x ^ 2) := by
  nlinarith [sq_nonneg (x - 1)]

theorem add_le_one_add_mul_of_le_one (a b : ℝ) (ha : a ≤ 1) (hb : b ≤ 1) : a + b ≤ 1 + a * b := by nlinarith

theorem cube_mul_one_sub_le_27_div_256 (x : ℝ) : x ^ 3 * (1 - x) ≤ 27 / 256 := by nlinarith [sq_nonneg ((x-3/4)*(x+1/4)), sq_nonneg (x-3/4)]

theorem mul_one_sub_sq_le_four_div_27 (x : ℝ) (hx : x ≤ 1) : x * (1 - x) ^ 2 ≤ 4 / 27 := by
  nlinarith [mul_nonneg (sq_nonneg (x-1/3)) (sub_nonneg.2 hx), sq_nonneg (x-1/3)]

theorem sq_mul_one_sub_sq_le_sixteenth (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : (x * (1 - x)) ^ 2 ≤ 1 / 16 := by
  nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg (x - 1/2)), sq_nonneg (x - 1/2)]

theorem pos_pow_four_add_pow_three_add_sq_add_self_add_one (x : ℝ) : 0 < x ^ 4 + x ^ 3 + x ^ 2 + x + 1 := by
  nlinarith [sq_nonneg (x^2 + x/2), sq_nonneg (x + 2/3)]

theorem half_le_sq_add_sq_of_add_eq_one (a b : ℝ) (h : a + b = 1) : 1 / 2 ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]

theorem mul_le_half_of_sq_add_sq_eq_one (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : a * b ≤ 1 / 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem three_le_sum_cubes_of_add_eq_three (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 3) : 3 ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  nlinarith [mul_nonneg (sq_nonneg (a-1)) (add_nonneg ha zero_le_two), mul_nonneg (sq_nonneg (b-1)) (add_nonneg hb zero_le_two), mul_nonneg (sq_nonneg (c-1)) (add_nonneg hc zero_le_two)]

theorem eight_mul_prod_le_prod_one_sub_of_add_eq_one (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) : 8 * (a * b * c) ≤ (1 - a) * (1 - b) * (1 - c) := by
  obtain rfl : c = 1 - a - b := by linarith
  nlinarith [mul_nonneg ha (sq_nonneg (b - (1 - a - b))), mul_nonneg hb (sq_nonneg (a - (1 - a - b))), mul_nonneg hc (sq_nonneg (a - b))]

theorem nine_le_sum_inv_of_add_eq_one (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c = 1) : 9 ≤ 1 / a + 1 / b + 1 / c := by
  have key : ∀ x : ℝ, 0 < x → 6 - 9 * x ≤ 1 / x := fun x hx => by
    rw [le_div_iff₀ hx]; nlinarith [sq_nonneg (3 * x - 1)]
  linarith [key a ha, key b hb, key c hc]

theorem sum_inv_one_add_sq_le_two_div_one_add_mul (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * b ≤ 1) : 1 / (1 + a ^ 2) + 1 / (1 + b ^ 2) ≤ 2 / (1 + a * b) := by
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 h) (sq_nonneg (a - b))]

theorem max_le_add_of_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : max a b ≤ a + b := max_le (by linarith) (by linarith)

theorem abs_sub_abs_le_abs_add_real (a b : ℝ) : |a| - |b| ≤ |a + b| := by simpa using abs_sub_abs_le_abs_sub a (-b)

theorem sqrt_add_sqrt_add_sqrt_le_sqrt_three_mul (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : Real.sqrt a + Real.sqrt b + Real.sqrt c ≤ Real.sqrt (3 * (a + b + c)) := (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc, sq_nonneg (√a - √b), sq_nonneg (√b - √c), sq_nonneg (√a - √c)]))

theorem two_mul_div_one_add_le_sqrt (x : ℝ) (hx : 0 ≤ x) : 2 * x / (1 + x) ≤ Real.sqrt x := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x, mul_nonneg (Real.sqrt_nonneg x) (sq_nonneg (Real.sqrt x - 1))]

theorem inv_two_mul_sqrt_succ_le_sqrt_succ_sub_sqrt (x : ℝ) (hx : 0 ≤ x) : 1 / (2 * Real.sqrt (x + 1)) ≤ Real.sqrt (x + 1) - Real.sqrt x := by
  have ha : 0 < Real.sqrt (x+1) := Real.sqrt_pos.mpr (by linarith)
  rw [div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg (Real.sqrt (x+1) - Real.sqrt x), Real.sq_sqrt (by linarith : (0:ℝ) ≤ x+1), Real.sq_sqrt hx]

theorem two_mul_sqrt_succ_sub_two_le_sum_inv_sqrt (n : ℕ) : 2 * (Real.sqrt ((n : ℝ) + 1) - 1) ≤ ∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have ha : 0 < √((n:ℝ)+1) := by positivity
    have key : 2*(√((n:ℝ)+1+1) - √((n:ℝ)+1)) ≤ 1/√((n:ℝ)+1) := by
      rw [le_div_iff₀ ha]
      nlinarith [sq_nonneg (√((n:ℝ)+1+1) - √((n:ℝ)+1)), Real.sq_sqrt (show (0:ℝ) ≤ (n:ℝ)+1 by positivity), Real.sq_sqrt (show (0:ℝ) ≤ (n:ℝ)+1+1 by positivity)]
    push_cast
    linarith

theorem one_add_add_sq_div_two_le_exp (x : ℝ) (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 ≤ Real.exp x := Real.quadratic_le_exp_of_nonneg hx

theorem exp_sub_one_le_mul_exp (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h2 : Real.exp (-x) * Real.exp x = 1 := by simp [← Real.exp_add]
  nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le]

theorem log_one_add_le_self_of_neg_one_lt (x : ℝ) (hx : -1 < x) : Real.log (1 + x) ≤ x := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)

theorem neg_exp_neg_one_le_mul_log (x : ℝ) (hx : 0 < x) : -Real.exp (-1) ≤ x * Real.log x := by
  have h := Real.log_le_sub_one_of_pos (show 0 < Real.exp (-1) / x by positivity)
  rw [Real.log_div (Real.exp_pos _).ne' hx.ne', Real.log_exp] at h
  nlinarith [mul_le_mul_of_nonneg_right h hx.le, div_mul_cancel₀ (Real.exp (-1)) hx.ne']

theorem one_sub_pow_le_exp_neg_mul (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : (1 - x) ^ n ≤ Real.exp (-((n : ℝ) * x)) := by
  rw [← mul_neg, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-x)]) n

theorem one_add_pow_le_exp_mul (x : ℝ) (hx : -1 ≤ x) (n : ℕ) : (1 + x) ^ n ≤ Real.exp ((n : ℝ) * x) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (add_comm x 1 ▸ Real.add_one_le_exp x) n

theorem one_sub_two_mul_sq_le_cos_two_mul (x : ℝ) : 1 - 2 * x ^ 2 ≤ Real.cos (2 * x) := by nlinarith [sq_le_sq.mpr (Real.abs_sin_le_abs (x := x)), Real.cos_two_mul x, Real.cos_sq' x]

theorem floor_sub_le_floor_sub_floor (x y : ℝ) : ⌊x - y⌋ ≤ ⌊x⌋ - ⌊y⌋ := by
  rw [Int.floor_le_iff]
  push_cast
  linarith [Int.lt_floor_add_one x, Int.floor_le y]

theorem two_mul_floor_le_floor_two_mul (x : ℝ) : 2 * ⌊x⌋ ≤ ⌊2 * x⌋ := by
  rw [Int.le_floor]
  push_cast
  linarith [Int.floor_le x]

theorem ceil_add_ceil_le_ceil_add_add_one (x y : ℝ) : ⌈x⌉ + ⌈y⌉ ≤ ⌈x + y⌉ + 1 := Int.ceil_add_ceil_le x y

theorem cube_le_three_pow (n : ℕ) : n ^ 3 ≤ 3 ^ n := by
  obtain h | h := lt_or_ge n 3
  · interval_cases n <;> norm_num
  · induction n, h using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ 3 k]
      nlinarith [Nat.mul_le_mul_right (k ^ 2) hk, Nat.mul_le_mul_right k hk]

theorem sq_le_two_pow_add_one (n : ℕ) : n ^ 2 ≤ 2 ^ n + 1 := by
  rcases lt_or_ge n 4 with h | h
  · interval_cases n <;> norm_num
  · induction n, h using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => rw [pow_succ 2 k]; nlinarith

theorem two_mul_add_one_le_sq_of_three_le (n : ℕ) (h : 3 ≤ n) : 2 * n + 1 ≤ n ^ 2 := by nlinarith

theorem choose_le_succ_choose_succ (n k : ℕ) : n.choose k ≤ (n + 1).choose (k + 1) := by rw [Nat.choose_succ_succ]; omega

theorem factorial_add_le_two_pow_mul_factorial_mul_factorial (n m : ℕ) : (n + m).factorial ≤ 2 ^ (n + m) * n.factorial * m.factorial := by
  rw [← Nat.add_choose_mul_factorial_mul_factorial n m]
  gcongr
  exact Nat.choose_le_two_pow _ _

theorem sum_inv_succ_le_card (n : ℕ) : ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ≤ (n : ℝ) := by
  simpa using Finset.sum_le_card_nsmul (Finset.range n) (fun i => 1 / ((i:ℝ)+1)) 1
    fun i _ => div_le_one_of_le₀ (by simp) (by positivity)

theorem nat_div_two_pow_le_one (n : ℕ) : (n : ℝ) / 2 ^ n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)

theorem half_pow_le_inv_succ (n : ℕ) : (1 / 2 : ℝ) ^ n ≤ 1 / ((n : ℝ) + 1) := by
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.lt_two_pow_self)

theorem two_pow_pred_le_factorial (n : ℕ) : 2 ^ (n - 1) ≤ n.factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [Nat.factorial_succ, pow_succ]
      nlinarith [Nat.factorial_pos (m+1)]

theorem mul_le_sq_max_of_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a * b ≤ (max a b) ^ 2 := by rw [sq]; exact mul_le_mul (le_max_left _ _) (le_max_right _ _) hb (ha.trans (le_max_left _ _))

theorem sq_mul_le_sq_avg_sq (a b : ℝ) : (a * b) ^ 2 ≤ ((a ^ 2 + b ^ 2) / 2) ^ 2 := by
  nlinarith [sq_nonneg (a^2 - b^2)]

theorem nat_mul_le_sq_max (a b : ℕ) : a * b ≤ (max a b) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)

theorem three_mul_sub_two_mul_le_cube_div_sq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) : 3 * a - 2 * b ≤ a ^ 3 / b ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a-b)]

theorem sum_sq_sub_cyclic_le_three_mul_sum_sq (a b c : ℝ) : (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a + b + c)]

theorem sum_range_fib_lt_fib_add_two (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib i < Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.fib_add_two]
    omega

end Inequalities
