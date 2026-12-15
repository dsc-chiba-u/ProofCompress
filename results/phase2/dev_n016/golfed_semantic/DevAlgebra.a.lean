import Mathlib

namespace DevAlgebra

theorem sum_cubes_eq_sq_sum_range (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (i : ℤ) ^ 3 = (∑ i ∈ Finset.range (n + 1), (i : ℤ)) ^ 2 := by
  have h : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range (n + 1), (i : ℤ) = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ]; push_cast; linear_combination ih
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (n + 1)]
    push_cast
    linear_combination (-((n:ℤ)+1)) * h n

theorem sophie_germain_identity (a b : ℤ) : a ^ 4 + 4 * b ^ 4 = (a ^ 2 + 2 * b ^ 2 + 2 * a * b) * (a ^ 2 + 2 * b ^ 2 - 2 * a * b) := by
  ring

theorem sum_cubes_factorization (a b : ℚ) : a ^ 3 + b ^ 3 = (a + b) * (a ^ 2 - a * b + b ^ 2) := by
  ring

theorem quadratic_real_roots_iff (a b c : ℝ) (ha : a ≠ 0) : (∃ x : ℝ, a * x ^ 2 + b * x + c = 0) ↔ 0 ≤ b ^ 2 - 4 * a * c := by
  refine ⟨fun ⟨x, hx⟩ => by nlinarith [sq_nonneg (2*a*x+b), mul_eq_zero_of_right a hx], fun h => ?_⟩
  refine ⟨(-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a), ?_⟩
  have hs := Real.sq_sqrt h
  generalize Real.sqrt (b ^ 2 - 4 * a * c) = s at hs ⊢
  have key : a * ((-b + s) / (2 * a)) ^ 2 + b * ((-b + s) / (2 * a)) + c
      = (s ^ 2 - (b ^ 2 - 4 * a * c)) / (4 * a) := by
    field_simp
    ring
  rw [key, hs]
  simp

theorem am_gm_three_variables (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 3 * (a * b * c) ^ ((1 : ℝ) / 3) ≤ a + b + c := by
  have h := Real.geom_mean_le_arith_mean3_weighted (w₁ := 1/3) (w₂ := 1/3) (w₃ := 1/3) (by norm_num) (by norm_num) (by norm_num) ha hb hc (by norm_num)
  rw [Real.mul_rpow (mul_nonneg ha hb) hc, Real.mul_rpow ha hb]
  linarith

theorem cubic_sum_zero_identity (a b c : ℝ) (h : a + b + c = 0) : a ^ 3 + b ^ 3 + c ^ 3 = 3 * a * b * c := by
  rw [show c = -a - b by linarith]
  ring

theorem int_square_sub_square_eq_prime_solutions (x y : ℤ) (h : x ^ 2 - y ^ 2 = 13) : (x = 7 ∨ x = -7) ∧ (y = 6 ∨ y = -6) := by
  have h1 : (x - y) * (x + y) = 13 := by linear_combination h
  generalize ha : x - y = a at h1
  have h2 := Int.le_of_dvd (by norm_num) (Dvd.intro _ h1)
  have h3 := Int.le_of_dvd (by norm_num) (neg_dvd.mpr (Dvd.intro _ h1))
  have h4 : -13 ≤ a := by omega
  interval_cases a <;> omega

theorem sq_add_sq_ge_two_mul_abs_mul (a b : ℝ) : 2 * |a * b| ≤ a ^ 2 + b ^ 2 := by simpa [abs_mul, sq_abs, mul_assoc] using two_mul_le_add_sq |a| |b|

theorem sum_first_odd_numbers_eq_sq (n : ℕ) : ∑ i ∈ Finset.range n, (2 * (i : ℤ) + 1) = (n : ℤ) ^ 2 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem cauchy_schwarz_two_variables (a b c d : ℝ) : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  linear_combination sq_nonneg (a * d - b * c)

theorem brahmagupta_fibonacci_identity (a b c d : ℤ) : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 := by
  ring

theorem vieta_formulas_distinct_roots (p q x y : ℝ) (hx : x ^ 2 + p * x + q = 0) (hy : y ^ 2 + p * y + q = 0) (hne : x ≠ y) : x + y = -p ∧ x * y = q := by
  have h : x + y + p = 0 := (mul_eq_zero.mp (by linear_combination hx - hy : (x - y) * (x + y + p) = 0)).resolve_left (sub_ne_zero.mpr hne)
  exact ⟨by linarith, by linear_combination x * h - hx⟩

theorem int_mul_eq_add_solutions (x y : ℤ) : x * y = x + y ↔ (x = 0 ∧ y = 0) ∨ (x = 2 ∧ y = 2) := by
  refine ⟨fun h => ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num⟩
  have := Int.eq_one_or_neg_one_of_mul_eq_one' (by linear_combination h : (x - 1) * (y - 1) = 1)
  omega

theorem no_rational_square_root_two : ¬ ∃ q : ℚ, q ^ 2 = 2 := by
  rintro ⟨q, hq⟩
  refine irrational_sqrt_two ⟨|q|, ?_⟩
  have : ((|q| : ℚ) : ℝ)^2 = 2 := by exact_mod_cast (sq_abs q).trans hq
  rw [← this, Real.sqrt_sq (by positivity)]

theorem quadratic_inequality_solution_interval (x : ℝ) : x ^ 2 - 3 * x + 2 < 0 ↔ 1 < x ∧ x < 2 := ⟨fun h => ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ => by nlinarith⟩

theorem sq_sum_ge_pairwise_products (a b c : ℝ) : a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

end DevAlgebra
