import Mathlib

namespace DevAlgebra

theorem sum_cubes_eq_sq_sum_range (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (i : ℤ) ^ 3 = (∑ i ∈ Finset.range (n + 1), (i : ℤ)) ^ 2 := by
  have h : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range (n + 1), (i : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (fun i : ℕ => (i : ℤ) ^ 3) (n + 1), ih,
      Finset.sum_range_succ (fun i : ℕ => (i : ℤ)) (n + 1)]
    have hn := h n
    push_cast
    linear_combination (-((n : ℤ) + 1)) * hn

theorem sophie_germain_identity (a b : ℤ) : a ^ 4 + 4 * b ^ 4 = (a ^ 2 + 2 * b ^ 2 + 2 * a * b) * (a ^ 2 + 2 * b ^ 2 - 2 * a * b) := by
  ring

theorem sum_cubes_factorization (a b : ℚ) : a ^ 3 + b ^ 3 = (a + b) * (a ^ 2 - a * b + b ^ 2) := by
  ring

theorem quadratic_roots_real (a b c x : ℝ) (ha : a ≠ 0) (h : a * x ^ 2 + b * x + c = 0) : x = (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) ∨ x = (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) := by
  have hD : b ^ 2 - 4 * a * c = (2 * a * x + b) ^ 2 := by
    linear_combination (-4 * a) * h
  have h2 : (2 * a) ≠ 0 := by
    intro h0
    apply ha
    linarith
  rw [hD, Real.sqrt_sq_eq_abs]
  rcases abs_cases (2 * a * x + b) with ⟨h1, _⟩ | ⟨h1, _⟩
  · left
    rw [h1, eq_div_iff h2]
    ring
  · right
    rw [h1, eq_div_iff h2]
    ring

theorem am_gm_two_real (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : Real.sqrt (x * y) ≤ (x + y) / 2 := by
  rw [Real.sqrt_le_iff]
  constructor
  · linarith
  · nlinarith [sq_nonneg (x - y)]

theorem sq_add_sq_eq_zero_real (x y : ℝ) (h : x ^ 2 + y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]

theorem lagrange_two_square_identity (a b c d : ℤ) : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 := by
  ring

theorem geom_sum_mul_sub_one (x : ℚ) (n : ℕ) : (x - 1) * ∑ i ∈ Finset.range n, x ^ i = x ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem cube_sub_cube_factorization (a b : ℝ) : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by
  ring

theorem no_int_solution_two_mul_sq_eq_one_mod (x y : ℤ) : x ^ 2 + y ^ 2 ≠ 4 * 0 + 3 + 4 * (x ^ 2 + y ^ 2 : ℤ) / 4 - 4 * (x ^ 2 + y ^ 2 : ℤ) / 4 := by
  intro h
  generalize hs : x ^ 2 + y ^ 2 = s at h
  have hs3 : s = 3 := by omega
  rw [hs3] at hs
  have hx1 : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hx2 : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hy1 : y ≤ 1 := by nlinarith [sq_nonneg x]
  have hy2 : -1 ≤ y := by nlinarith [sq_nonneg x]
  interval_cases x <;> interval_cases y <;> norm_num at hs

theorem sq_sub_one_factor_int (n : ℤ) : n ^ 2 - 1 = (n - 1) * (n + 1) := by
  ring

end DevAlgebra
