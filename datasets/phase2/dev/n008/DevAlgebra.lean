import Mathlib

namespace DevAlgebra

theorem sum_cubes_eq_sq_sum_range (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (i : ℤ) ^ 3 = (∑ i ∈ Finset.range (n + 1), (i : ℤ)) ^ 2 := by
  have h : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range (n + 1), (i : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      push_cast
      nlinarith [ih]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (n + 1)]
    have := h n
    push_cast
    linear_combination (-((n:ℤ)+1)) * this

theorem sophie_germain_identity (a b : ℤ) : a ^ 4 + 4 * b ^ 4 = (a ^ 2 + 2 * b ^ 2 + 2 * a * b) * (a ^ 2 + 2 * b ^ 2 - 2 * a * b) := by
  ring

theorem am_gm_three_variables (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 3 * (a * b * c) ^ ((1 : ℝ) / 3) ≤ a + b + c := by
  have h := Real.geom_mean_le_arith_mean3_weighted (w₁ := 1/3) (w₂ := 1/3) (w₃ := 1/3) (p₁ := a) (p₂ := b) (p₃ := c) (by norm_num) (by norm_num) (by norm_num) ha hb hc (by norm_num)
  rw [Real.mul_rpow (mul_nonneg ha hb) hc, Real.mul_rpow ha hb]
  linarith

theorem cubic_sum_zero_identity (a b c : ℝ) (h : a + b + c = 0) : a ^ 3 + b ^ 3 + c ^ 3 = 3 * a * b * c := by
  have hc : c = -a - b := by linarith
  subst hc
  ring

theorem int_square_sub_square_eq_prime_solutions (x y : ℤ) (h : x ^ 2 - y ^ 2 = 13) : (x = 7 ∨ x = -7) ∧ (y = 6 ∨ y = -6) := by
  have h1 : (x - y) * (x + y) = 13 := by
    have : (x - y) * (x + y) = x ^ 2 - y ^ 2 := by ring
    rw [this]; exact h
  obtain ⟨a, ha⟩ : ∃ a, a = x - y := ⟨_, rfl⟩
  rw [← ha] at h1
  have hd : a ∣ 13 := Dvd.intro _ h1
  have h2 : a ≤ 13 := Int.le_of_dvd (by norm_num) hd
  have h3 : -a ≤ 13 := Int.le_of_dvd (by norm_num) ((neg_dvd).mpr hd)
  have h4 : -13 ≤ a := by omega
  interval_cases a <;> omega

theorem brahmagupta_fibonacci_identity (a b c d : ℤ) : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 := by
  ring

theorem no_rational_square_root_two : ¬ ∃ q : ℚ, q ^ 2 = 2 := by
  rintro ⟨q, hq⟩
  apply irrational_sqrt_two
  refine ⟨|q|, ?_⟩
  have h1 : (|q|)^2 = 2 := by
    rw [sq_abs]; exact hq
  have h2 : ((|q| : ℚ) : ℝ)^2 = 2 := by exact_mod_cast h1
  rw [← h2, Real.sqrt_sq (Rat.cast_nonneg.mpr (abs_nonneg q))]

theorem sq_sum_ge_pairwise_products (a b c : ℝ) : a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

end DevAlgebra
