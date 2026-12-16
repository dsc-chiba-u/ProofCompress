import Mathlib

namespace FiniteSums

theorem gauss_range (R : Type*) [CommRing R] (n : ℕ) :
    2 * ∑ i ∈ Finset.range n, (i : R) = n * (n - 1) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem sum_range_succ_id_double (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
  have := gauss_range ℤ (n + 1)
  push_cast at this
  zify
  linear_combination this

theorem sum_squares_closed_form (n : ℕ) : 6 * ∑ i ∈ Finset.range (n + 1), i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add] at * <;> linarith

theorem geometric_sum_real_closed_form (x : ℝ) (hx : x ≠ 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i = (x ^ n - 1) / (x - 1) := geom_sum_eq hx n

theorem geometric_sum_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n := by
  induction n <;> simp [Finset.sum_range_succ, pow_succ] at * <;> omega

theorem arithmetic_sum_real (a d : ℝ) (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (a + (i : ℝ) * d) = (n : ℝ) * (2 * a + ((n : ℝ) - 1) * d) := by
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linear_combination d * gauss_range ℝ n

theorem sum_odd_squares_closed_form (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * (i : ℤ) + 1) ^ 2 = (n : ℤ) * (4 * (n : ℤ) ^ 2 - 1) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem telescoping_sum_Icc_reciprocal (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / ((i : ℝ) * ((i : ℝ) + 1)) = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    field_simp
    ring

theorem telescoping_sum_odd_reciprocals (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 3)) = (n : ℝ) / (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem telescoping_sum_square_differences (n : ℕ) : ∑ i ∈ Finset.range n, (((i : ℤ) + 1) ^ 2 - (i : ℤ) ^ 2) = (n : ℤ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_mul_factorial_add_one (n : ℕ) : ∑ i ∈ Finset.range n, i * Nat.factorial i + 1 = Nat.factorial n := by
  induction n <;> simp_all [Finset.sum_range_succ, Nat.factorial_succ] <;> nlinarith

theorem prod_one_add_inv_succ (n : ℕ) : ∏ i ∈ Finset.range n, (1 + 1 / ((i : ℝ) + 1)) = (n : ℝ) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp <;> ring

theorem prod_one_sub_inv_add_two (n : ℕ) : ∏ i ∈ Finset.range n, (1 - 1 / ((i : ℝ) + 2)) = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp
    ring

theorem sum_fib_odd_indices (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (2 * i + 1) = Nat.fib (2 * n) := by
  induction n <;> simp [Finset.sum_range_succ, *, mul_add, Nat.fib_add_two]

theorem sum_fib_squares (n : ℕ) : ∑ i ∈ Finset.range (n + 1), Nat.fib i ^ 2 = Nat.fib n * Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.fib_add_two]
    ring

theorem recurrence_double_closed_form (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * a n) : ∀ n, a n = 2 ^ n := fun n => by induction n <;> simp [*, pow_succ']

theorem recurrence_arithmetic_progression (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) : ∀ n, a n = a 0 + (n : ℝ) * d := by
  intro n
  induction n <;> simp [*, add_mul, add_assoc]

theorem recurrence_affine_closed_form (a : ℕ → ℝ) (r c : ℝ) (hr : r ≠ 1) (h : ∀ n, a (n + 1) = r * a n + c) : ∀ n, a n = r ^ n * a 0 + c * ((r ^ n - 1) / (r - 1)) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [h n, ih]; field_simp [sub_ne_zero.mpr hr]; ring

theorem geometric_progression_sum_formula (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : (r - 1) * ∑ i ∈ Finset.range n, a i = a 0 * (r ^ n - 1) := by
  have hc : ∀ i, a i = a 0 * r ^ i := fun i => by
    induction i <;> simp_all [pow_succ', mul_left_comm]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, hc n]; ring

theorem alternating_sum_squares (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), ((-1 : ℤ) ^ i) * (i : ℤ) ^ 2 = ((-1 : ℤ) ^ n) * (n : ℤ) * ((n : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem two_pow_le_two_mul_factorial (n : ℕ) : 2 ^ n ≤ 2 * Nat.factorial n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.factorial_succ]
    rcases k with _ | k
    · simp
    · nlinarith [Nat.mul_le_mul_right (k+1).factorial (show 2 ≤ k + 1 + 1 by omega)]

theorem sum_triple_product_closed_form (n : ℕ) : 4 * ∑ i ∈ Finset.range (n + 1), i * (i + 1) * (i + 2) = n * (n + 1) * (n + 2) * (n + 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_Icc_squares_rat (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (i : ℚ) ^ 2 = (n : ℚ) * ((n : ℚ) + 1) * (2 * (n : ℚ) + 1) / 6 := by
  induction n <;> simp [Finset.sum_Icc_succ_top, *] <;> ring

theorem sum_mul_geometric_real (x : ℝ) (n : ℕ) : (x - 1) ^ 2 * ∑ i ∈ Finset.range n, (i : ℝ) * x ^ i = ((n : ℝ) - 1) * x ^ (n + 1) - (n : ℝ) * x ^ n + x := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *]
  ring

theorem tsum_mul_geometric_half : ∑' n : ℕ, (n : ℝ) * (1 / 2 : ℝ) ^ n = 2 := by
  rw [tsum_coe_mul_geometric_of_norm_lt_one] <;> norm_num [abs_of_pos]

theorem recurrence_jacobsthal (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + 2 * a n) : ∀ n, 3 * a n = 2 ^ n - (-1) ^ n := by
  have key : ∀ n, 3 * a n = 2 ^ n - (-1) ^ n ∧ 3 * a (n+1) = 2 ^ (n+1) - (-1) ^ (n+1) := fun n => by
    induction n with
    | zero => simp [h0, h1]
    | succ k ih => exact ⟨ih.2, by linear_combination 3 * h k + ih.2 + 2 * ih.1⟩
  exact fun n => (key n).1

theorem recurrence_triangular_increments (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n : ℤ)) : ∀ n, 2 * a n = (n : ℤ) * ((n : ℤ) - 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [h]; push_cast; nlinarith

theorem recurrence_three_and_minus_one (a : ℕ → ℤ) (h0 : a 0 = 2) (h1 : a 1 = 2) (h : ∀ n, a (n + 2) = 2 * a (n + 1) + 3 * a n) : ∀ n, a n = 3 ^ n + (-1) ^ n := by
  intro n
  induction n using Nat.twoStepInduction
  · rw [h0]; norm_num
  · rw [h1]; norm_num
  · simp only [h, *]; ring

theorem recurrence_arithmetic_strict_mono (a : ℕ → ℝ) (d : ℝ) (hd : 0 < d) (h : ∀ n, a (n + 1) = a n + d) : StrictMono a := strictMono_nat_of_lt_succ fun n => by linarith [h n]

theorem recurrence_lucas_fib (a : ℕ → ℕ) (h0 : a 0 = 2) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, a (n + 1) = Nat.fib (n + 2) + Nat.fib n := by
  have key : ∀ n, a (n+1) = Nat.fib (n+2) + Nat.fib n ∧ a (n+2) = Nat.fib (n+3) + Nat.fib (n+1) := by
    intro n
    induction n with
    | zero => exact ⟨by rw [h1]; norm_num, by rw [h 0, h1, h0]; norm_num⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      show a (n+3) = Nat.fib (n+4) + Nat.fib (n+2)
      have e : a (n+3) = a (n+2) + a (n+1) := h (n+1)
      have f1 : Nat.fib (n+2) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
      have f2 : Nat.fib (n+3) = Nat.fib (n+1) + Nat.fib (n+2) := Nat.fib_add_two
      have f3 : Nat.fib (n+4) = Nat.fib (n+2) + Nat.fib (n+3) := Nat.fib_add_two
      omega
  exact fun n => (key n).1

theorem arithmetic_progression_add_index (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (m n : ℕ) : a (m + n) + a 0 = a m + a n := by
  induction n with
  | zero => simp
  | succ k ih => rw [← add_assoc, h, h]; linarith

theorem tsum_geometric_half_shift : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = 1 := by
  simp_rw [pow_succ, tsum_mul_right, tsum_geometric_two]
  norm_num

theorem tendsto_geometric_partial_sums_half : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i) Filter.atTop (nhds 2) := hasSum_geometric_two.tendsto_sum_nat

theorem sum_geometric_half_lt_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i < 2 := by
  rw [geom_sum_eq (by norm_num), div_lt_iff_of_neg (by norm_num)]
  have := pow_pos (by norm_num : (0:ℝ) < 1/2) n
  linarith

theorem sqrt_le_sum_inv_sqrt (n : ℕ) : Real.sqrt (n : ℝ) ≤ ∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have hs : 0 < √((k:ℝ)+1) := by positivity
    have h4 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith) : √(k:ℝ) ≤ √((k:ℝ)+1)) (Real.sqrt_nonneg (k:ℝ))
    have key : √((k:ℝ)+1) ≤ √k + 1 / √((k:ℝ)+1) := by
      rw [← sub_le_iff_le_add', le_div_iff₀ hs]
      nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg k : (0:ℝ) ≤ k), Real.mul_self_sqrt (by positivity : (0:ℝ) ≤ k+1)]
    linarith

theorem sum_cubes_eq_sq_sum (n : ℕ) : (∑ i ∈ Finset.range (n + 1), i) ^ 2 = ∑ i ∈ Finset.range (n + 1), i ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun i => i ^ 3), ← ih]
    have h := Finset.sum_range_id_mul_two (n + 1)
    rw [Nat.add_sub_cancel] at h
    have h3 : (∑ i ∈ Finset.range (n + 1), i) * 2 * (n + 1) = (n + 1) * n * (n + 1) := by rw [h]
    nlinarith [h3]

theorem prod_one_add_pow_two_pow (x : ℝ) (n : ℕ) : (x - 1) * ∏ i ∈ Finset.range n, (1 + x ^ (2 ^ i)) = x ^ (2 ^ n) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, pow_succ 2 n, pow_mul]
    ring

theorem factorial_dvd_prod_consecutive (n k : ℕ) :
    k.factorial ∣ ∏ i ∈ Finset.range k, (n + i) :=
  Nat.ascFactorial_eq_prod_range n k ▸ Nat.factorial_dvd_ascFactorial n k

theorem six_dvd_triple_product (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := (by simpa [Finset.prod_range_succ] using factorial_dvd_prod_consecutive n 3 :
    Nat.factorial 3 ∣ n * (n + 1) * (n + 2))

theorem eight_dvd_nine_pow_sub_one (n : ℕ) : (8 : ℤ) ∣ 9 ^ n - 1 := by simpa using sub_one_dvd_pow_sub_one (9 : ℤ) n

theorem sum_odd_cubes_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, (2 * (i : ℤ) + 1) ^ 3 = (n : ℤ) ^ 2 * (2 * (n : ℤ) ^ 2 - 1) := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem telescoping_sum_cube_differences (n : ℕ) : ∑ i ∈ Finset.range n, (((i : ℤ) + 1) ^ 3 - (i : ℤ) ^ 3) = (n : ℤ) ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem alternating_sum_odd_numbers (n : ℕ) : ∑ i ∈ Finset.range n, ((-1 : ℤ) ^ i) * (2 * (i : ℤ) + 1) = ((-1 : ℤ) ^ (n + 1)) * (n : ℤ) := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem choose_two_add_choose_two_succ (n : ℕ) : n.choose 2 + (n + 1).choose 2 = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have := Nat.choose_succ_succ (k+1) 1
    have := Nat.choose_succ_succ k 1
    simp at *
    nlinarith

theorem prod_one_sub_inv_sq_add_two (n : ℕ) : ∏ i ∈ Finset.range n, (1 - 1 / ((i : ℝ) + 2) ^ 2) = ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp
    ring

theorem fib_add_three_eq (n : ℕ) : Nat.fib (n + 3) = 2 * Nat.fib (n + 1) + Nat.fib n := Nat.fib_add_two.trans (by rw [Nat.fib_add_two]; ring)

theorem fib_add_four_int (n : ℕ) : (Nat.fib (n + 4) : ℤ) = 3 * (Nat.fib (n + 2) : ℤ) - (Nat.fib n : ℤ) := by
  simp [Nat.fib_add_two] <;> ring

theorem double_sum_mul_indices (n : ℕ) : 4 * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (i : ℤ) * (j : ℤ) = ((n : ℤ) * ((n : ℤ) - 1)) ^ 2 := by
  have h : ∀ m : ℕ, 2 * ∑ i ∈ Finset.range m, (i:ℤ) = (m:ℤ) * ((m:ℤ) - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  rw [← Finset.sum_mul_sum, ← h n]
  ring

theorem geometric_sum_even_powers_real (x : ℝ) (n : ℕ) : (1 - x ^ 2) * ∑ i ∈ Finset.range n, x ^ (2 * i) = 1 - x ^ (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem recurrence_add_three_closed_form (a : ℕ → ℕ) (h0 : a 0 = 2) (h : ∀ n, a (n + 1) = a n + 3) : ∀ n, a n = 3 * n + 2 := fun n => by induction n <;> simp [*] <;> omega

theorem sum_range_squares_int_pred (n : ℕ) : 6 * ∑ i ∈ Finset.range n, (i : ℤ) ^ 2 = (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem geometric_sum_alternating_real (x : ℝ) (n : ℕ) : (1 + x) * ∑ i ∈ Finset.range n, (-x) ^ i = 1 - (-x) ^ n := by rw [← sub_neg_eq_add, mul_neg_geom_sum]

theorem telescoping_sum_three_consecutive_reciprocal (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2) * ((i : ℝ) + 3)) = (n : ℝ) * ((n : ℝ) + 3) / (4 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem two_dvd_fib_three_mul (n : ℕ) : 2 ∣ Nat.fib (3 * n) := Nat.fib_dvd 3 _ (dvd_mul_right 3 n)

theorem recurrence_double_minus_one (a : ℕ → ℤ) (h0 : a 0 = 3) (h : ∀ n, a (n + 1) = 2 * a n - 1) : ∀ n, a n = 2 ^ (n + 1) + 1 := by
  intro n
  induction n with
  | zero => norm_num [h0]
  | succ k ih => rw [h, ih]; ring

theorem recurrence_double_plus_three_pow (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 3 ^ n) : ∀ n, a n = 3 ^ n - 2 ^ n := by
  intro n
  induction n <;> simp [h, h0, *] <;> ring

theorem recurrence_arithmetic_strict_anti (a : ℕ → ℝ) (d : ℝ) (hd : d < 0) (h : ∀ n, a (n + 1) = a n + d) : StrictAnti a := strictAnti_nat_of_succ_lt fun n => by linarith [h n]

theorem recurrence_geometric_tendsto_zero (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ n, a (n + 1) = r * a n) : Filter.Tendsto a Filter.atTop (nhds 0) := by
  have h1 : ∀ n, a n = a 0 * r ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [h n, ih, pow_succ]
      ring
  rw [funext h1, ← mul_zero (a 0)]
  exact (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).const_mul _

theorem sum_Ico_id_closed_form (a b : ℕ) (hab : a ≤ b) : 2 * ∑ i ∈ Finset.Ico a b, (i : ℤ) = ((b : ℤ) - (a : ℤ)) * ((a : ℤ) + (b : ℤ) - 1) := by
  rw [Finset.sum_Ico_eq_sub _ hab]
  linear_combination gauss_range ℤ b - gauss_range ℤ a

theorem double_sum_triangle_closed_form (n : ℕ) : 6 * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (i + 1), (j : ℤ) = ((n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) + 1) := by
  have h : ∀ m : ℕ, 2 * ∑ j ∈ Finset.range (m+1), (j:ℤ) = (m:ℤ) * ((m:ℤ)+1) := fun m => by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    linear_combination 3 * h k

theorem prod_telescoping_squares_ratio (n : ℕ) : ∏ i ∈ Finset.range n, (((i : ℝ) + 2) ^ 2 / (((i : ℝ) + 1) * ((i : ℝ) + 3))) = 2 * ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp
    ring

theorem tsum_geometric_quarter : ∑' n : ℕ, (1 / 4 : ℝ) ^ n = 4 / 3 := by rw [tsum_geometric_of_lt_one] <;> norm_num

theorem tendsto_geometric_partial_sums_third : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 / 3 : ℝ) ^ i) Filter.atTop (nhds (3 / 2)) := by
  convert (hasSum_geometric_of_lt_one (r := (1/3:ℝ)) (by norm_num) (by norm_num)).tendsto_sum_nat using 2
  norm_num

theorem sum_sq_mul_two_pow_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℤ) ^ 2 * 2 ^ i = ((n : ℤ) ^ 2 - 4 * (n : ℤ) + 6) * 2 ^ n - 6 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem sum_inv_sqrt_add_sqrt_telescoping (n : ℕ) : ∑ i ∈ Finset.range n, 1 / (Real.sqrt ((i : ℝ) + 1) + Real.sqrt (i : ℝ)) = Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h : Real.sqrt ((n:ℝ)+1) + Real.sqrt n ≠ 0 := by positivity
    field_simp
    nlinarith [Real.sq_sqrt (by positivity : (0:ℝ) ≤ n+1), Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem alternating_sum_index_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), ((-1 : ℤ) ^ i) * (i : ℤ) = -(n : ℤ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k+1) = 2*k+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [pow_succ, pow_mul] <;> ring

theorem mean_first_naturals_rat (n : ℕ) (hn : n ≠ 0) : (∑ i ∈ Finset.range n, (i : ℚ)) / (n : ℚ) = ((n : ℚ) - 1) / 2 := by
  rw [div_eq_div_iff (by exact_mod_cast hn) two_ne_zero]
  linear_combination gauss_range ℚ n

theorem sum_choose_mul_three_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), n.choose i * 3 ^ i = 4 ^ n := by simpa [mul_comm] using (add_pow (3:ℕ) 1 n).symm

theorem geometric_sum_neg_two_int (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (-2 : ℤ) ^ i = 1 - (-2) ^ n := by linear_combination geom_sum_mul_neg (-2 : ℤ) n

theorem geometric_sum_third_rat (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (1 / 3 : ℚ) ^ i = 3 - 3 * (1 / 3 : ℚ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_mul_three_pow_closed_form (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i : ℤ) * 3 ^ i = (2 * (n : ℤ) - 3) * 3 ^ n + 3 := by
  induction n <;> simp_all [Finset.sum_range_succ, mul_add] <;> ring

theorem sum_fifth_powers_closed_form (n : ℕ) : 12 * ∑ i ∈ Finset.range (n + 1), (i : ℤ) ^ 5 = (n : ℤ) ^ 2 * ((n : ℤ) + 1) ^ 2 * (2 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 1) := by
  induction n <;> simp_all [Finset.sum_range_succ, mul_add] <;> ring

theorem five_dvd_pow_five_sub_self (n : ℤ) : (5 : ℤ) ∣ n ^ 5 - n := by
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ (5:ℕ) - n) 5).mp
    (by push_cast; generalize (n : ZMod 5) = x; revert x; decide)

theorem twentyfour_dvd_four_consecutive_product (n : ℕ) : 24 ∣ n * (n + 1) * (n + 2) * (n + 3) := (by simpa [Finset.prod_range_succ] using factorial_dvd_prod_consecutive n 4 :
    Nat.factorial 4 ∣ n * (n + 1) * (n + 2) * (n + 3))

theorem tsum_geometric_two_thirds : ∑' n : ℕ, (2 / 3 : ℝ) ^ n = 3 := by
  rw [tsum_geometric_of_lt_one] <;> norm_num

theorem tsum_geometric_neg_half : ∑' n : ℕ, (-1 / 2 : ℝ) ^ n = 2 / 3 := by
  rw [tsum_geometric_of_abs_lt_one] <;> norm_num [abs_lt]

theorem recurrence_add_three_pow (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 3 ^ n) : ∀ n, 2 * a n = 3 ^ n - 1 := fun n => by induction n <;> simp [*, pow_succ] <;> linarith

theorem recurrence_four_minus_two_closed_form (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 6) (h : ∀ n, a (n + 2) = 2 * a (n + 1) + 8 * a n) : ∀ n, a n = 4 ^ n - (-2) ^ n := fun
  | 0 => by simp [h0]
  | 1 => by norm_num [h1]
  | n+2 => by
    rw [h, recurrence_four_minus_two_closed_form a h0 h1 h n,
      recurrence_four_minus_two_closed_form a h0 h1 h (n+1)]
    ring

theorem recurrence_halving_closed_form (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = a n / 2) : ∀ n, a n = a 0 / 2 ^ n := fun n => by induction n <;> simp [*, pow_succ, div_div]

theorem recurrence_alternating_sign (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = -a n) : ∀ n, a n = (-1) ^ n * a 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [h, ih]; ring

theorem recurrence_geometric_strict_mono_of_one_lt (a : ℕ → ℝ) (r : ℝ) (hr : 1 < r) (h0 : 0 < a 0) (h : ∀ n, a (n + 1) = r * a n) : StrictMono a := by
  have pos : ∀ n, 0 < a n := fun n => by
    induction n with
    | zero => exact h0
    | succ n ih => rw [h]; nlinarith
  exact strictMono_nat_of_lt_succ fun n => by rw [h n]; nlinarith [pos n]

theorem recurrence_fib_plus_one (a : ℕ → ℕ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n + 1) : ∀ n, a n + 1 = Nat.fib (n + 2) := by
  have key : ∀ n, a n + 1 = Nat.fib (n + 2) ∧ a (n + 1) + 1 = Nat.fib (n + 3) := fun n => by
    induction n with
    | zero => rw [h0, h1]; decide
    | succ n ih =>
      have e : Nat.fib (n + 1 + 3) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
      have h' : a (n + 1 + 1) = a (n + 1) + a n + 1 := h n
      exact ⟨ih.2, by omega⟩
  exact fun n => (key n).1

theorem recurrence_sum_of_previous (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = ∑ i ∈ Finset.range (n + 1), a i) : ∀ n, a (n + 1) = 2 ^ n := by
  intro n
  induction n
  · simp [h 0, h0]
  next k ih => rw [h, Finset.sum_range_succ, ← h, ih]; ring

theorem recurrence_triple_plus_two_pow (a : ℕ → ℤ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 3 * a n + 2 ^ n) : ∀ n, a n = 2 * 3 ^ n - 2 ^ n := by intro n; induction n <;> simp [*]; ring

theorem fib_add_five_eq (n : ℕ) : Nat.fib (n + 5) = 5 * Nat.fib (n + 1) + 3 * Nat.fib n := by
  simp only [Nat.fib_add_two]
  ring

theorem double_sum_add_indices_rect (m n : ℕ) : 2 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, ((i : ℤ) + (j : ℤ)) = (m : ℤ) * (n : ℤ) * ((m : ℤ) + (n : ℤ) - 2) := by
  have h1 : ∀ n : ℕ, 2 * ∑ j ∈ Finset.range n, (j:ℤ) = (n:ℤ) * ((n:ℤ) - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_add_distrib]
    simp
    linear_combination h1 n

theorem one_add_sum_le_prod_one_add (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) : 1 + ∑ i ∈ Finset.range n, f i ≤ ∏ i ∈ Finset.range n, (1 + f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    nlinarith [mul_nonneg (sub_nonneg.2 ih) (hf n), mul_nonneg (Finset.sum_nonneg (s := Finset.range n) fun i _ => hf i) (hf n)]

theorem telescoping_sum_two_pow_ratio (n : ℕ) : ∑ i ∈ Finset.range n, (2 : ℝ) ^ i / ((1 + 2 ^ i) * (1 + 2 ^ (i + 1))) = 1 / 2 - 1 / (1 + 2 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    field_simp
    ring

theorem telescoping_sum_fourth_power_differences (n : ℕ) : ∑ i ∈ Finset.range n, (((i : ℤ) + 1) ^ 4 - (i : ℤ) ^ 4) = (n : ℤ) ^ 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem prod_one_add_two_div_succ (n : ℕ) : ∏ i ∈ Finset.range n, (1 + 2 / ((i : ℝ) + 1)) = ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp
    ring

theorem sum_choose_mul_neg_two_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℤ) * (-2) ^ i = (-1) ^ n := by
  rw [show (-1:ℤ) = -2 + 1 by norm_num, add_pow]
  exact Finset.sum_congr rfl fun i _ => by rw [one_pow, mul_one, mul_comm]

theorem sum_falling_factorial_two_int (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (i : ℤ) * ((i : ℤ) - 1) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem sum_range_succ_eq_choose_two_succ (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) = (n + 1).choose 2 := by
  rw [Nat.choose_two_right, ← Finset.sum_range_id, Finset.sum_range_succ'] <;> rfl

theorem telescoping_sum_log_ratio (n : ℕ) : ∑ i ∈ Finset.range n, Real.log (((i : ℝ) + 2) / ((i : ℝ) + 1)) = Real.log ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Real.log_div (by positivity) (by positivity)]
    push_cast
    ring_nf

theorem geometric_sum_seven_pow (n : ℕ) : 6 * ∑ i ∈ Finset.range n, 7 ^ i + 1 = 7 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

theorem recurrence_factorial_shift (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = (n + 2) * a n) : ∀ n, a n = Nat.factorial (n + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [h, ih, Nat.factorial_succ (n+1)]

theorem recurrence_triple_plus_one_nat (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 3 * a n + 1) : ∀ n, 2 * a n + 1 = 3 ^ n := by
  intro n
  induction n <;> simp_all [pow_succ]
  omega

theorem geometric_sum_le_inv (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) : ∑ i ∈ Finset.range n, r ^ i ≤ 1 / (1 - r) := by
  rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
  linarith [pow_nonneg h0 n]

theorem sum_sq_mul_three_pow_closed_form (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (i : ℤ) ^ 2 * 3 ^ i = ((n : ℤ) ^ 2 - 3 * (n : ℤ) + 3) * 3 ^ n - 3 := by
  induction n <;> simp_all [Finset.sum_range_succ, mul_add] <;> ring

theorem telescoping_sum_four_consecutive_reciprocal (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2) * ((i : ℝ) + 3) * ((i : ℝ) + 4)) = 1 / 18 - 1 / (3 * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem prod_ratio_gap_two (n : ℕ) : ∏ i ∈ Finset.range n, (((i : ℝ) + 1) / ((i : ℝ) + 3)) = 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp
    ring

theorem sum_mul_sub_index_int (n : ℕ) : 6 * ∑ i ∈ Finset.range (n + 1), (i : ℤ) * ((n : ℤ) - (i : ℤ)) = ((n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) + 1) := by
  have h1 : ∀ m : ℕ, 2 * ∑ i ∈ Finset.range (m + 1), (i : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h2 : ∑ i ∈ Finset.range (n + 1), (i : ℤ) * (((n + 1 : ℕ) : ℤ) - (i : ℤ)) = ∑ i ∈ Finset.range (n + 1), ((i : ℤ) * ((n : ℤ) - (i : ℤ)) + (i : ℤ)) :=
      Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [h2, Finset.sum_add_distrib]
    push_cast
    linear_combination ih + 3 * h1 n

theorem choose_two_double (n : ℕ) : (2 * n).choose 2 = n * (2 * n - 1) := by simp [Nat.choose_two_right, mul_assoc]

theorem nine_dvd_ten_pow_sub_one (n : ℕ) : (9 : ℤ) ∣ 10 ^ n - 1 := by simpa using sub_dvd_pow_sub_pow (10:ℤ) 1 n

theorem tsum_succ_mul_geometric_half : ∑' n : ℕ, ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n = 4 := by
  have h3 := (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖ < 1)).add (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num))
  convert h3.tsum_eq using 1
  · congr 1; ext n; ring
  · norm_num

theorem tsum_geometric_even_powers_half : ∑' n : ℕ, (1 / 2 : ℝ) ^ (2 * n) = 4 / 3 := by
  simp_rw [pow_mul]
  rw [tsum_geometric_of_lt_one] <;> norm_num

theorem recurrence_fib_eq (a : ℕ → ℕ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, a n = Nat.fib n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [h0]
    | 1, _ => simp [h1]
    | n + 2, ih =>
      have h2 := h n
      have e1 := ih (n + 1) (by omega)
      have e2 := ih n (by omega)
      have e3 := Nat.fib_add_two (n := n)
      omega

theorem recurrence_period_two (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = 1 - a n) : ∀ n, a (n + 2) = a n := by
  intro n
  rw [h (n + 1), h]
  ring

theorem geometric_progression_prod_sq (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : (∏ i ∈ Finset.range n, a i) ^ 2 = (a 0) ^ (2 * n) * r ^ (n * (n - 1)) := by
  have ha : ∀ k, a k = r ^ k * a 0 := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [h, ih]; ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, mul_pow, ih, ha n, show (n+1)*(n+1-1) = n*(n-1) + 2*n from (by
      rcases n with _ | m
      · rfl
      simp only [Nat.add_sub_cancel]
      ring)]
    ring

theorem alternating_sum_squares_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), ((-1 : ℤ) ^ i) * (i : ℤ) ^ 2 = -((n : ℤ) * (2 * (n : ℤ) - 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [pow_succ, pow_mul]
    ring

theorem sum_mod_two_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), i % 2 = n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k+1) = 2*k+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    omega

theorem two_pow_le_factorial_of_four_le (n : ℕ) (hn : 4 ≤ n) : 2 ^ n ≤ Nat.factorial n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ, Nat.factorial_succ, mul_comm (n + 1)]
    exact Nat.mul_le_mul ih (by omega)

theorem recurrence_triple_minus_two (a : ℕ → ℤ) (h0 : a 0 = 2) (h : ∀ n, a (n + 1) = 3 * a n - 2) : ∀ n, a n = 3 ^ n + 1 := by
  intro n
  induction n <;> simp [*] <;> ring

theorem recurrence_choose_two (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + n) : ∀ n, a n = n.choose 2 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih, Nat.choose_succ_succ n 1, Nat.choose_one_right]
    exact Nat.add_comm _ _

theorem recurrence_averaging_invariant (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = (a (n + 1) + a n) / 2) : ∀ n, 2 * a (n + 1) + a n = 2 * a 1 + a 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => linarith [(h n : a (n+1+1) = _)]

theorem recurrence_fibonacci_cassini_general (a : ℕ → ℤ) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, a (n + 2) * a n - a (n + 1) ^ 2 = (-1) ^ n * (a 2 * a 0 - a 1 ^ 2) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : a (n + 3) = a (n + 2) + a (n + 1) := h _
    show a (n + 3) * a (n + 1) - a (n + 2) ^ 2 = _
    linear_combination a (n + 1) * h2 - a (n + 2) * h n - ih

theorem prod_cos_doubling_angles (x : ℝ) (n : ℕ) : 2 ^ n * Real.sin x * ∏ i ∈ Finset.range n, Real.cos (2 ^ i * x) = Real.sin (2 ^ n * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, pow_succ', mul_assoc (2:ℝ) (2^n) x, Real.sin_two_mul, ← ih]
    ring

theorem tsum_geometric_shift_general (r : ℝ) (hr : |r| < 1) : ∑' n : ℕ, r ^ (n + 1) = r / (1 - r) := by
  simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_abs_lt_one hr, div_eq_mul_inv]

theorem partial_sums_monotone_of_nonneg (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) : Monotone (fun n : ℕ => ∑ i ∈ Finset.range n, f i) := monotone_nat_of_le_succ fun n => by simp [Finset.sum_range_succ, hf]

theorem sum_odd_consecutive_products (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * (i : ℤ) + 1) * (2 * (i : ℤ) + 3) = (n : ℤ) * (4 * (n : ℤ) ^ 2 + 6 * (n : ℤ) - 1) := by
  induction n <;> simp_all [Finset.sum_range_succ, mul_add]
  ring

theorem sum_two_pow_lt_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem recurrence_sum_of_increments (a b : ℕ → ℝ) (h : ∀ n, a (n + 1) = a n + b n) : ∀ n, a n = a 0 + ∑ i ∈ Finset.range n, b i := by
  intro n
  induction n <;> simp_all [Finset.sum_range_succ, add_assoc]

theorem recurrence_prod_of_ratios (a b : ℕ → ℝ) (h : ∀ n, a (n + 1) = b n * a n) : ∀ n, a n = a 0 * ∏ i ∈ Finset.range n, b i := by
  intro n
  induction n <;> simp [*, Finset.prod_range_succ] <;> ring

theorem recurrence_choose_three (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + n.choose 2) : ∀ n, a n = n.choose 3 := by
  intro n
  induction n <;> simp_all [Nat.choose_succ_succ, add_comm]

end FiniteSums
