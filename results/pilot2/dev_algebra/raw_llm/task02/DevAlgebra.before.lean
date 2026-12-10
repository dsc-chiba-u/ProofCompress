import Mathlib

namespace DevAlgebra

theorem sum_cubes_eq_sq_sum_range (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (i : ℤ) ^ 3 = (∑ i ∈ Finset.range (n + 1), (i : ℤ)) ^ 2 := by
  have h : ∀ n : ℕ, 2 * (∑ i ∈ Finset.range (n + 1), (i : ℤ)) = (n : ℤ) * ((n : ℤ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ (fun i : ℕ => (i : ℤ)) (k + 1)]
      push_cast
      nlinarith [ih]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (fun i : ℕ => (i : ℤ) ^ 3) (n + 1),
      Finset.sum_range_succ (fun i : ℕ => (i : ℤ)) (n + 1), ih]
    have h1 := h n
    have h2 : 2 * (∑ i ∈ Finset.range (n + 1), (i : ℤ)) * ((n : ℤ) + 1)
        = (n : ℤ) * ((n : ℤ) + 1) * ((n : ℤ) + 1) := by rw [h1]
    push_cast
    nlinarith [h2]

theorem sophie_germain_identity (a b : ℤ) : a ^ 4 + 4 * b ^ 4 = (a ^ 2 + 2 * b ^ 2 + 2 * a * b) * (a ^ 2 + 2 * b ^ 2 - 2 * a * b) := by
  ring

theorem am_gm_two_real (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a * b) ≤ (a + b) / 2 := by
  rw [Real.sqrt_le_iff]
  constructor
  · linarith
  · nlinarith [sq_nonneg (a - b)]

theorem sum_cubes_factorization (a b c : ℝ) (h : a + b + c = 0) : a ^ 3 + b ^ 3 + c ^ 3 = 3 * a * b * c := by
  have hc : c = -a - b := by linarith
  subst hc
  ring

theorem quadratic_roots_real (a b c x : ℝ) (ha : a ≠ 0) (h : a * x ^ 2 + b * x + c = 0) : x = (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) ∨ x = (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) := by
  have hE : b^2 - 4*a*c = (2*a*x+b)^2 := by
    linear_combination (-4*a) * h
  have hD : 0 ≤ b^2 - 4*a*c := by
    rw [hE]
    exact sq_nonneg _
  have hs : Real.sqrt (b^2 - 4*a*c) ^ 2 = b^2 - 4*a*c := Real.sq_sqrt hD
  have h2 : (2*a*x+b - Real.sqrt (b^2 - 4*a*c))*(2*a*x+b + Real.sqrt (b^2 - 4*a*c)) = 0 := by
    linear_combination (4*a) * h - hs
  have h2a : (2*a) ≠ 0 := mul_ne_zero two_ne_zero ha
  rcases mul_eq_zero.mp h2 with h3 | h3
  · left
    rw [eq_div_iff h2a]
    linarith
  · right
    rw [eq_div_iff h2a]
    linarith

theorem geometric_sum_mul_sub_one_rat (x : ℚ) (n : ℕ) : (x - 1) * ∑ i ∈ Finset.range n, x ^ i = x ^ n - 1 := by
  first
  | exact mul_geom_sum x n
  | induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring

theorem sq_sum_le_two_mul_sum_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

theorem no_int_solution_x_sq_sub_two_y_sq_eq_three (x y : ℤ) : x ^ 2 - 2 * y ^ 2 ≠ 3 := by
  intro h
  have h2 : ((x:ZMod 8))^2 - 2*(y:ZMod 8)^2 = 3 := by
    have := congrArg (Int.cast : ℤ → ZMod 8) h
    push_cast at this
    exact this
  generalize (x : ZMod 8) = a at h2
  generalize (y : ZMod 8) = b at h2
  revert a b
  decide

theorem cauchy_schwarz_two_variables (a b c d : ℝ) : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a * d - b * c)]

theorem polynomial_eval_product_of_roots_factor (r s : ℝ) : Polynomial.eval 0 ((Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C s)) = r * s := by
  simp [Polynomial.eval_mul, Polynomial.eval_sub]

theorem cube_diff_factorization_int (a b : ℤ) : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by
  ring

theorem abs_sub_lt_iff_sq_lt_real (x y : ℝ) (hy : 0 < y) : x ^ 2 < y ^ 2 ↔ |x| < y := by
  rw [sq_lt_sq, abs_of_pos hy]

end DevAlgebra
