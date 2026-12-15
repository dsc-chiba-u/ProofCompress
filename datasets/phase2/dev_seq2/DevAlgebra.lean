import Mathlib

namespace DevAlgebra

theorem int_square_sub_square_eq_prime_solutions (x y : ℤ) (h : x ^ 2 - y ^ 2 = 13) : (x = 7 ∨ x = -7) ∧ (y = 6 ∨ y = -6) := by
  obtain ⟨a, ha⟩ : ∃ a, x = y + a := ⟨x - y, by ring⟩
  subst ha
  have h2 : a * (2 * y + a) = 13 := by nlinarith
  have hd : a ∣ 13 := ⟨_, h2.symm⟩
  have h1 : a ≤ 13 := Int.le_of_dvd (by norm_num) hd
  have h3 : -a ≤ 13 := Int.le_of_dvd (by norm_num) ((neg_dvd).2 hd)
  clear h
  have h4 : -13 ≤ a := by linarith
  interval_cases a <;> omega

theorem am_gm_three_variables (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 3 * (a * b * c) ^ ((1 : ℝ) / 3) ≤ a + b + c := by
  have h := Real.geom_mean_le_arith_mean3_weighted (w₁ := 1/3) (w₂ := 1/3) (w₃ := 1/3)
    (p₁ := a) (p₂ := b) (p₃ := c) (by norm_num) (by norm_num) (by norm_num) ha hb hc
    (by norm_num)
  rw [← Real.mul_rpow ha hb, ← Real.mul_rpow (mul_nonneg ha hb) hc] at h
  linarith

theorem cubic_sum_zero_identity (a b c : ℝ) (h : a + b + c = 0) : a ^ 3 + b ^ 3 + c ^ 3 = 3 * a * b * c := by
  have hc : c = -a - b := by linarith
  subst hc
  ring

theorem brahmagupta_fibonacci_identity (a b c d : ℤ) : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 := by
  ring

theorem sq_sum_ge_pairwise_products (a b c : ℝ) : a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem no_rational_square_root_two : ¬ ∃ q : ℚ, q ^ 2 = 2 := by
  rintro ⟨q, hq⟩
  have h1 : ((q : ℝ)) ^ 2 = 2 := by exact_mod_cast hq
  have h2 : Real.sqrt 2 = |(q : ℝ)| := by
    have h3 := Real.sqrt_sq_eq_abs (q : ℝ)
    rw [h1] at h3
    exact h3
  have h4 : ((|q| : ℚ) : ℝ) = Real.sqrt 2 := by
    rw [Rat.cast_abs]
    exact h2.symm
  exact irrational_sqrt_two ⟨|q|, h4⟩

lemma sum_range_id_double_aux (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), (i : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem sum_cubes_eq_sq_sum_range (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (i : ℤ) ^ 3 = (∑ i ∈ Finset.range (n + 1), (i : ℤ)) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := sum_range_id_double_aux n
    rw [Finset.sum_range_succ (fun i : ℕ => (i : ℤ) ^ 3) (n + 1), ih,
      Finset.sum_range_succ (fun i : ℕ => (i : ℤ)) (n + 1)]
    push_cast
    linear_combination (-((n : ℤ) + 1)) * h

theorem sophie_germain_identity (a b : ℤ) : a ^ 4 + 4 * b ^ 4 = (a ^ 2 + 2 * b ^ 2 + 2 * a * b) * (a ^ 2 + 2 * b ^ 2 - 2 * a * b) := by
  ring

end DevAlgebra
