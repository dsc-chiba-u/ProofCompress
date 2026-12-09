import Mathlib

namespace Inequalities

theorem sq_add_le_two_mul_sq_add_sq (a b : ℝ) : (a + b)^2 ≤ 2 * (a^2 + b^2) := by
  nlinarith [sq_nonneg (a - b)]

theorem sqrt_mul_le_arith_mean (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a * b) ≤ (a + b) / 2 := by
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith [sq_nonneg (a - b)]

theorem abs_add_three_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  have h1 := abs_add_le (a + b) c
  have h2 := abs_add_le a b
  linarith

theorem cauchy_schwarz_two_terms (a b c d : ℝ) : (a * c + b * d)^2 ≤ (a^2 + b^2) * (c^2 + d^2) := by
  nlinarith [sq_nonneg (a*d - b*c)]

theorem nat_sq_le_two_pow_of_four_le (n : ℕ) (h : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h2 : (2:ℕ)^(n+1) = 2 * 2^n := by ring
    rw [h2]
    have h1 : 4 * n ≤ n * n := Nat.mul_le_mul_right n hn
    nlinarith [ih, hn, h1]

theorem sum_inv_sq_le_two_sub_inv (n : ℕ) (hn : 1 ≤ n) : ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1)^2 ≤ 2 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.sum_range_succ]
    have hx : (0:ℝ) < (n:ℝ) := by
      exact_mod_cast hn
    have key : 1 / ((n:ℝ) + 1)^2 ≤ 1 / (n:ℝ) - 1 / ((n:ℝ) + 1) := by
      have h1 : 1 / (n:ℝ) - 1 / ((n:ℝ) + 1) = 1 / ((n:ℝ) * ((n:ℝ) + 1)) := by
        field_simp
        ring
      rw [h1]
      apply one_div_le_one_div_of_le
      · positivity
      · nlinarith
    push_cast
    linarith

theorem sqrt_le_sum_inv_sqrt (n : ℕ) : Real.sqrt (n : ℝ) ≤ ∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 : 0 < Real.sqrt ((k:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
    have h2 : Real.sqrt (k:ℝ) ≤ Real.sqrt ((k:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
    have h3 : Real.sqrt ((k:ℝ)+1) * Real.sqrt ((k:ℝ)+1) = (k:ℝ)+1 := Real.mul_self_sqrt (by positivity)
    have h4 : Real.sqrt (k:ℝ) * Real.sqrt (k:ℝ) = k := Real.mul_self_sqrt (by positivity)
    have h5 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (k:ℝ))
    push_cast
    have key : Real.sqrt ((k:ℝ)+1) ≤ Real.sqrt k + 1 / Real.sqrt ((k:ℝ)+1) := by
      rw [add_div' _ _ _ h1.ne', le_div_iff₀ h1]
      linarith
    linarith

theorem two_pow_le_factorial_succ (n : ℕ) : 2^n ≤ (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ (k+1), pow_succ]
    calc 2^k * 2 ≤ (k+1).factorial * 2 := Nat.mul_le_mul_right 2 ih
      _ ≤ (k+1+1) * (k+1).factorial := by
        nlinarith [Nat.factorial_pos (k+1), Nat.zero_le (k * (k+1).factorial)]

theorem mul_add_le_add_cubes (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a * b * (a + b) ≤ a^3 + b^3 := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a-b))]

theorem two_le_div_add_div (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 ≤ a / b + b / a := by
  rw [div_add_div _ _ hb.ne' ha.ne', le_div_iff₀ (mul_pos hb ha)]
  nlinarith [sq_nonneg (a - b)]

theorem three_mul_pairwise_le_sq_sum (a b c : ℝ) : 3 * (a * b + b * c + c * a) ≤ (a + b + c)^2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem pairwise_prod_le_sum_sq (a b c : ℝ) : a * b + b * c + c * a ≤ a^2 + b^2 + c^2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem amgm_three_cubed (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 27 * (a * b * c) ≤ (a + b + c)^3 := by
  nlinarith [mul_nonneg ha (sq_nonneg (b-c)), mul_nonneg hb (sq_nonneg (c-a)), mul_nonneg hc (sq_nonneg (a-b)),
    mul_nonneg ha (sq_nonneg (a-b)), mul_nonneg ha (sq_nonneg (c-a)),
    mul_nonneg hb (sq_nonneg (a-b)), mul_nonneg hb (sq_nonneg (b-c)),
    mul_nonneg hc (sq_nonneg (b-c)), mul_nonneg hc (sq_nonneg (c-a))]

theorem nesbitt_inequality (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 / 2 ≤ a / (b + c) + b / (a + c) + c / (a + b) := by
  have h1 : 0 < b + c := by linarith
  have h2 : 0 < a + c := by linarith
  have h3 : 0 < a + b := by linarith
  rw [div_add_div _ _ h1.ne' h2.ne', div_add_div _ _ (mul_pos h1 h2).ne' h3.ne', le_div_iff₀ (mul_pos (mul_pos h1 h2) h3)]
  nlinarith [mul_nonneg h3.le (sq_nonneg (a-b)), mul_nonneg h1.le (sq_nonneg (b-c)), mul_nonneg h2.le (sq_nonneg (a-c))]

theorem four_div_add_le_inv_add_inv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 / (a + b) ≤ 1 / a + 1 / b := by
  have h : 1 / a + 1 / b - 4 / (a + b) = (a - b)^2 / (a * b * (a + b)) := by
    field_simp
    ring
  have h2 : 0 ≤ (a - b)^2 / (a * b * (a + b)) := by positivity
  linarith

theorem four_mul_le_sq_add (a b : ℝ) : 4 * a * b ≤ (a + b)^2 := by
  nlinarith [sq_nonneg (a - b)]

theorem factorial_le_pow_self (n : ℕ) : n.factorial ≤ n^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc (n+1).factorial = (n+1) * n.factorial := Nat.factorial_succ n
      _ ≤ (n+1) * n^n := Nat.mul_le_mul_left _ ih
      _ ≤ (n+1) * (n+1)^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) n)
      _ = (n+1)^(n+1) := (pow_succ' (n+1) n).symm

theorem sum_range_sq_le_cube (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i^2 ≤ n^3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih, Nat.zero_le (n^2), Nat.zero_le n]

theorem quadratic_pos_of_discriminant_neg (x : ℝ) : 0 < x^2 - x + 1 := by
  nlinarith [sq_nonneg (x - 1/2)]

theorem two_le_add_inv (x : ℝ) (hx : 0 < x) : 2 ≤ x + 1 / x := by
  have hy : x * (1 / x) = 1 := mul_one_div_cancel hx.ne'
  have hpos : 0 < 1 / x := by positivity
  by_contra h
  push_neg at h
  have h3 : x * (x + 1 / x) < x * 2 := mul_lt_mul_of_pos_left h hx
  nlinarith [sq_nonneg (x - 1), hy, hx]

theorem sqrt_add_le_add_sqrt (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  have h3 := Real.sqrt_nonneg a
  have h4 := Real.sqrt_nonneg b
  constructor
  · linarith
  · nlinarith [mul_nonneg h3 h4]

theorem midpoint_between_of_le (a b : ℝ) (h : a ≤ b) : a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b := by
  constructor <;> linarith

theorem geometric_half_sum_lt_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ)^i < 2 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, (1 / 2 : ℝ)^i = 2 - 2 * (1/2 : ℝ)^m := by
    intro m
    induction m with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h n]
  have : (0:ℝ) < (1/2 : ℝ)^n := by positivity
  linarith

theorem rearrangement_two_terms (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : a * d + b * c ≤ a * c + b * d := by
  nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hcd)]

theorem nat_four_mul_le_sq_add (a b : ℕ) : 4 * a * b ≤ (a + b)^2 := by
  zify
  nlinarith [sq_nonneg ((a:ℤ) - (b:ℤ))]

theorem div_one_add_mono (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : x / (1 + x) ≤ y / (1 + y) := by
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 + y := by linarith
  have h : y / (1 + y) - x / (1 + x) = (y - x) / ((1 + x) * (1 + y)) := by
    field_simp
    ring
  have h3 : 0 ≤ (y - x) / ((1 + x) * (1 + y)) := by
    apply div_nonneg
    · linarith
    · positivity
  linarith

theorem sum_inv_mul_succ_lt_one (n : ℕ) : ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) < 1 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = 1 - 1 / ((m : ℝ) + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
      have h3 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp
      ring
  rw [h n]
  have : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

theorem abs_sub_abs_le_abs_add (x y : ℝ) : |x| - |y| ≤ |x + y| := by
  rcases abs_cases x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases abs_cases y with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
  rcases abs_cases (x + y) with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
  linarith

theorem sq_add_sq_sq_le_two_mul_fourth_add (a b : ℝ) : (a^2 + b^2)^2 ≤ 2 * (a^4 + b^4) := by
  nlinarith [sq_nonneg (a^2 - b^2)]

theorem mul_add_add_le_sq_add_sq_add_one (a b : ℝ) : a * b + a + b ≤ a^2 + b^2 + 1 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - 1), sq_nonneg (b - 1)]

end Inequalities
