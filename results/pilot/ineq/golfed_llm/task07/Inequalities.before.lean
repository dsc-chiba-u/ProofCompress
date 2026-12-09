import Mathlib

namespace Inequalities

theorem sq_add_le_two_mul_sq_add_sq (a b : ℝ) : (a + b)^2 ≤ 2 * (a^2 + b^2) := by
  nlinarith [sq_nonneg (a - b)]

theorem sqrt_mul_le_arith_mean (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a * b) ≤ (a + b) / 2 := by
  rw [Real.sqrt_le_iff]
  constructor <;> nlinarith [sq_nonneg (a - b)]

theorem abs_add_three_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by linarith [abs_add_le (a + b) c, abs_add_le a b]

theorem cauchy_schwarz_two_terms (a b c d : ℝ) : (a * c + b * d)^2 ≤ (a^2 + b^2) * (c^2 + d^2) := by
  nlinarith [sq_nonneg (a*d - b*c)]

theorem nat_sq_le_two_pow_of_four_le (n : ℕ) (h : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    change (n+1)^2 ≤ 2^n*2
    nlinarith [Nat.mul_le_mul_right n hn]

theorem sum_inv_sq_le_two_sub_inv (n : ℕ) (hn : 1 ≤ n) : ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1)^2 ≤ 2 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hx : (0 : ℝ) < n := by exact_mod_cast hn
    have : 1 / ((n : ℝ) + 1)^2 ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
      field_simp [hx] <;> nlinarith
    rw [Finset.sum_range_succ]
    push_cast
    linarith

theorem sqrt_le_sum_inv_sqrt (n : ℕ) : Real.sqrt (n : ℝ) ≤ ∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    suffices Real.sqrt ((k:ℝ)+1) ≤ Real.sqrt k + 1 / Real.sqrt ((k:ℝ)+1) by linarith
    have h : 0 < (k:ℝ)+1 := by positivity
    have p := Real.sqrt_pos.mpr h
    rw [add_div' _ _ _ p.ne', le_div_iff₀ p]
    have hs : Real.sqrt (k:ℝ) ≤ Real.sqrt ((k:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
    linarith [Real.mul_self_sqrt h.le,
      Real.mul_self_sqrt (show 0 ≤ (k:ℝ) by positivity),
      mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (k:ℝ))]

theorem two_pow_le_factorial_succ (n : ℕ) : 2^n ≤ (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ]
    nlinarith [Nat.zero_le (k * (k+1).factorial)]

theorem mul_add_le_add_cubes (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a * b * (a + b) ≤ a^3 + b^3 := by nlinarith [sq_nonneg (a-b)]

theorem two_le_div_add_div (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 ≤ a / b + b / a := by
  field_simp
  nlinarith [sq_nonneg (a - b)]

theorem cyclic_sq_sub_nonneg (a b c : ℝ) :
    0 ≤ (a-b)^2+(b-c)^2+(c-a)^2 := by positivity

theorem three_mul_pairwise_le_sq_sum (a b c : ℝ) : 3 * (a * b + b * c + c * a) ≤ (a + b + c)^2 := by linear_combination cyclic_sq_sub_nonneg a b c / 2

theorem pairwise_prod_le_sum_sq (a b c : ℝ) : a * b + b * c + c * a ≤ a^2 + b^2 + c^2 := by linear_combination cyclic_sq_sub_nonneg a b c / 2

theorem amgm_three_cubed (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 27 * (a * b * c) ≤ (a + b + c)^3 := by
  nlinarith [show 0 ≤ (4*(a+b)+c)*(a+b-2*c)^2 by positivity,
    mul_nonneg hc (sq_nonneg (a-b))]

theorem nesbitt_inequality (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 / 2 ≤ a / (b + c) + b / (a + c) + c / (a + b) := by
  have h (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 ≤ (x+y)*(x-y)^2 := by positivity
  rw [div_add_div, div_add_div, le_div_iff₀] <;>
    first | positivity | nlinarith [h a b ha hb, h b c hb hc, h a c ha hc]

theorem four_div_add_le_inv_add_inv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 / (a + b) ≤ 1 / a + 1 / b := by
  field_simp
  nlinarith [show 0 ≤ (a - b)^2 by positivity]

theorem four_mul_le_sq_add (a b : ℝ) : 4 * a * b ≤ (a + b)^2 := by
  nlinarith [sq_nonneg (a - b)]

theorem factorial_le_pow_self (n : ℕ) : n.factorial ≤ n^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left _ (ih.trans (Nat.pow_le_pow_left (Nat.le_succ _) _))

theorem sum_range_sq_le_cube (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i^2 ≤ n^3 := by
  induction n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ]
    nlinarith [Nat.zero_le n]

theorem quadratic_pos_of_discriminant_neg (x : ℝ) : 0 < x^2 - x + 1 := by nlinarith [sq_nonneg (x-1)]

theorem two_le_add_inv (x : ℝ) (hx : 0 < x) : 2 ≤ x + 1 / x := by
  by_contra! h
  nlinarith [sq_nonneg (x - 1), mul_one_div_cancel hx.ne', mul_lt_mul_of_pos_left h hx]

theorem sqrt_add_le_add_sqrt (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  constructor <;> nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, Real.sq_sqrt ha, Real.sq_sqrt hb]

theorem midpoint_between_of_le (a b : ℝ) (h : a ≤ b) : a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b := by grind

theorem geometric_half_sum_lt_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ)^i < 2 := by
  suffices (∑ i ∈ Finset.range n, (1 / 2 : ℝ)^i) = 2 - 2 * (1 / 2 : ℝ)^n by
    linarith [show 0 < (1 / 2 : ℝ)^n by positivity]
  induction n <;> simp_all [Finset.sum_range_succ, pow_succ] <;> ring

theorem rearrangement_two_terms (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : a * d + b * c ≤ a * c + b * d := by nlinarith

theorem nat_four_mul_le_sq_add (a b : ℕ) : 4 * a * b ≤ (a + b)^2 := by
  zify
  nlinarith [sq_nonneg ((a : ℤ) - b)]

theorem div_one_add_mono (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : x / (1 + x) ≤ y / (1 + y) := (div_le_div_iff₀ (by linarith) (by linarith)).2 (by nlinarith)

theorem sum_inv_mul_succ_lt_one (n : ℕ) : ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) < 1 := by
  suffices ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = 1 - 1 / ((n : ℝ) + 1) by
    rw [this]
    linarith [show 0 < 1 / ((n : ℝ) + 1) by positivity]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp (disch := positivity) <;> ring

theorem abs_sub_abs_le_abs_add (x y : ℝ) : |x| - |y| ≤ |x + y| := by
  rcases abs_cases x with ⟨⟩ | ⟨⟩ <;>
  rcases abs_cases y with ⟨⟩ | ⟨⟩ <;>
  rcases abs_cases (x + y) with ⟨⟩ | ⟨⟩ <;>
  linarith

theorem sq_add_sq_sq_le_two_mul_fourth_add (a b : ℝ) : (a^2 + b^2)^2 ≤ 2 * (a^4 + b^4) := by
  nlinarith [sq_nonneg (a^2 - b^2)]

theorem mul_add_add_le_sq_add_sq_add_one (a b : ℝ) : a * b + a + b ≤ a^2 + b^2 + 1 := by linear_combination cyclic_sq_sub_nonneg a b 1 / 2

end Inequalities
