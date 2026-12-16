import Mathlib

namespace Inequalities

theorem sqrt_succ_sub_sqrt_le (x : ℝ) (hx : 0 < x) : Real.sqrt (x + 1) - Real.sqrt x ≤ 1 / (2 * Real.sqrt x) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (√(x+1) - √x), Real.mul_self_sqrt hx.le, Real.mul_self_sqrt (by positivity : (0:ℝ) ≤ x+1)]

theorem nine_le_one_add_inv_mul_of_add_eq_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + b = 1) : 9 ≤ (1 + 1 / a) * (1 + 1 / b) := by
  rw [one_add_div ha.ne', one_add_div hb.ne', div_mul_div_comm, le_div_iff₀ (by positivity)]
  obtain rfl : b = 1 - a := by linarith
  nlinarith [sq_nonneg (2*a-1)]

theorem cube_convex_combination (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t * a + (1 - t) * b) ^ 3 ≤ t * a ^ 3 + (1 - t) * b ^ 3 := by
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (a-b))) (add_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 1+t) ha) (mul_nonneg (by linarith : (0:ℝ) ≤ 2-t) hb))]

theorem one_add_inv_pow_lt_three (n : ℕ) (hn : 1 ≤ n) : (1 + 1 / (n : ℝ)) ^ n < 3 := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  calc (1 + 1 / (n:ℝ)) ^ n < Real.exp (1 / n) ^ n :=
        pow_lt_pow_left₀ (by linarith [Real.add_one_lt_exp (one_div_pos.mpr hn0).ne']) (by positivity) (by omega)
    _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_one_div_cancel hn0.ne']
    _ < 3 := by linarith [Real.exp_one_lt_d9]

theorem two_le_exp_add_exp_neg (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]

theorem nat_sum_pow_le_pow_succ (n k : ℕ) : ∑ i ∈ Finset.range n, i ^ k ≤ n ^ (k + 1) := by
  have := Finset.sum_le_card_nsmul (Finset.range n) (· ^ k) (n ^ k) fun i hi => Nat.pow_le_pow_left (Finset.mem_range.mp hi).le k
  simpa [pow_succ'] using this

theorem nesbitt_inequality (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 / 2 ≤ a / (b + c) + b / (a + c) + c / (a + b) := by
  rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (add_pos ha hb).le (sq_nonneg (a-b)), mul_nonneg (add_pos hb hc).le (sq_nonneg (b-c)), mul_nonneg (add_pos ha hc).le (sq_nonneg (a-c))]

theorem one_add_add_sq_add_cube_le_exp (x : ℝ) (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  convert Real.sum_le_exp_of_nonneg hx 4 using 1
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma sum_geom_half_eq_aux (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ n := by
  induction n <;> norm_num [Finset.sum_range_succ, *]
  ring

theorem sum_geom_half_le_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i ≤ 2 := sum_geometric_two_le n

theorem rearrangement_two_terms (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : a * d + b * c ≤ a * c + b * d := by
  nlinarith

theorem nat_add_le_mul_add_one (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ a * b + 1 := by nlinarith

theorem titu_two_terms (a b x y : ℝ) (hx : 0 < x) (hy : 0 < y) : (a + b) ^ 2 / (x + y) ≤ a ^ 2 / x + b ^ 2 / y := by
  rw [div_add_div _ _ hx.ne' hy.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (a*y - b*x)]

theorem add_inv_le_div_sq_add_div_sq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 1 / a + 1 / b ≤ a / b ^ 2 + b / a ^ 2 := by
  rw [div_add_div _ _ ha.ne' hb.ne', div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos ha hb, mul_nonneg (add_pos ha hb).le (sq_nonneg (a-b))]

theorem abs_div_one_add_sq_le_half (x : ℝ) : |x / (1 + x ^ 2)| ≤ 1 / 2 := by
  rw [abs_div, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x, le_abs_self (1 + x ^ 2)]

theorem abs_sub_le_one_sub_mul_of_abs_le_one (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a - b| ≤ 1 - a * b := by
  rw [abs_le] at *
  obtain ⟨_, _⟩ := ha
  obtain ⟨_, _⟩ := hb
  constructor <;> nlinarith

theorem nat_two_pow_add_two_pow_le (a b : ℕ) : 2 ^ a + 2 ^ b ≤ 2 ^ (a + b) + 1 := by
  rw [pow_add]
  exact nat_add_le_mul_add_one _ _ Nat.one_le_two_pow Nat.one_le_two_pow

theorem exp_tangent_le (a x : ℝ) : Real.exp a * (x - a + 1) ≤ Real.exp x := by
  have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x - a)) (Real.exp_pos a).le
  rwa [← Real.exp_add, add_sub_cancel] at this

theorem exp_le_inv_one_sub (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (by linarith)]
  linarith [exp_tangent_le x 0, Real.exp_zero]

theorem sqrt_le_half_add_one (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ≤ (x + 1) / 2 := by nlinarith [sq_nonneg (Real.sqrt x - 1), Real.mul_self_sqrt hx]

theorem min_le_midpoint_le_max (a b : ℝ) : min a b ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ max a b := by constructor <;> linarith [min_le_left a b, min_le_right a b, le_max_left a b, le_max_right a b]

theorem sqrt_le_half_sqrt_add_div (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) : Real.sqrt a ≤ Real.sqrt b / 2 + a / (2 * Real.sqrt b) := by
  have ht : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  rw [div_add_div _ _ (two_ne_zero) (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b), Real.mul_self_sqrt ha]

theorem abs_sin_add_cos_le_sqrt_two (x : ℝ) : |Real.sin x + Real.cos x| ≤ Real.sqrt 2 := by
  apply Real.abs_le_sqrt
  nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x - Real.cos x)]

theorem cube_add_ge_mixed (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b + a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by nlinarith [sq_nonneg (a - b)]

theorem two_mul_abs_le_abs_add_add_abs_sub (a b : ℝ) : 2 * |a| ≤ |a + b| + |a - b| := by
  have h := abs_add_le (a + b) (a - b)
  rw [add_add_sub_cancel, ← two_mul, abs_mul, abs_two] at h
  exact h

theorem nat_sum_succ_le_sq (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) ≤ n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith

lemma abs_sin_le_aux_nonneg (d : ℝ) (hd : 0 ≤ d) : |Real.sin d| ≤ d := Real.abs_sin_le_abs.trans_eq (abs_of_nonneg hd)

lemma abs_sin_le_abs_aux (d : ℝ) : |Real.sin d| ≤ |d| := by
  rcases le_total 0 d with h | h
  · simpa [abs_of_nonneg h] using abs_sin_le_aux_nonneg d h
  · simpa [abs_of_nonpos h] using abs_sin_le_aux_nonneg (-d) (neg_nonneg.mpr h)

theorem abs_sin_sub_sin_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_two]
  have h1 := abs_sin_le_abs_aux ((x - y) / 2)
  rw [abs_div, abs_two] at h1
  nlinarith [Real.abs_cos_le_one ((x + y) / 2), abs_nonneg (Real.sin ((x - y) / 2)), abs_nonneg (Real.cos ((x + y) / 2))]

theorem nat_choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2 ^ n := Nat.choose_le_two_pow n k

theorem exp_one_mul_le_exp (x : ℝ) : Real.exp 1 * x ≤ Real.exp x := by simpa using exp_tangent_le 1 x

lemma nat_succ_le_two_pow_aux (m : ℕ) : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self

theorem nat_sum_succ_le_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith [nat_succ_le_two_pow_aux k]

theorem two_mul_sum_le_sum_sq_add_three (a b c : ℝ) : 2 * (a + b + c) ≤ a ^ 2 + b ^ 2 + c ^ 2 + 3 := by
  nlinarith [sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg (c - 1)]

theorem quarter_le_sum_sq_four_of_sum_eq_one (a b c d : ℝ) (h : a + b + c + d = 1) : 1 / 4 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (c - d), sq_nonneg (a + b - c - d)]

theorem nat_two_mul_fib_le_fib_add_two (n : ℕ) : 2 * Nat.fib n ≤ Nat.fib (n + 2) := by linarith [@Nat.fib_add_two n, @Nat.fib_le_fib_succ n]

theorem sq_le_exp_of_nonneg (x : ℝ) (hx : 0 ≤ x) : x ^ 2 ≤ Real.exp x := by nlinarith [one_add_add_sq_add_cube_le_exp x hx, mul_nonneg hx (sq_nonneg (x - 3/2))]

end Inequalities
