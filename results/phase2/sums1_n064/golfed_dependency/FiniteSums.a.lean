import Mathlib

namespace FiniteSums

theorem sum_range_succ_id_double (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
  rw [mul_comm 2, Finset.sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]

theorem sum_squares_closed_form (n : ℕ) : 6 * ∑ i ∈ Finset.range (n + 1), i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add] at * <;> linarith

theorem geometric_sum_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n := by
  induction n <;> simp [Finset.sum_range_succ, pow_succ] at * <;> omega

theorem sum_odd_squares_closed_form (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * (i : ℤ) + 1) ^ 2 = (n : ℤ) * (4 * (n : ℤ) ^ 2 - 1) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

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

theorem recurrence_double_closed_form (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * a n) : ∀ n, a n = 2 ^ n := fun n => by induction n <;> simp [*, pow_succ']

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

theorem tsum_mul_geometric_half : ∑' n : ℕ, (n : ℝ) * (1 / 2 : ℝ) ^ n = 2 := by
  rw [tsum_coe_mul_geometric_of_norm_lt_one] <;> norm_num [abs_of_pos]

theorem recurrence_jacobsthal (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + 2 * a n) : ∀ n, 3 * a n = 2 ^ n - (-1) ^ n := by
  have key : ∀ n, 3 * a n = 2 ^ n - (-1) ^ n ∧ 3 * a (n+1) = 2 ^ (n+1) - (-1) ^ (n+1) := fun n => by
    induction n with
    | zero => simp [h0, h1]
    | succ k ih => exact ⟨ih.2, by linear_combination 3 * h k + ih.2 + 2 * ih.1⟩
  exact fun n => (key n).1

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

theorem factorial_dvd_consecutive_prod (n k : ℕ) : Nat.factorial k ∣ ∏ i ∈ Finset.range k, (n + i) := by
  rw [← Nat.ascFactorial_eq_prod_range]
  exact Nat.factorial_dvd_ascFactorial n k

theorem six_dvd_triple_product (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  have h := factorial_dvd_consecutive_prod n 3
  rw [show Nat.factorial 3 = 6 from rfl] at h
  simpa [Finset.prod_range_succ] using h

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

theorem fib_add_four_int (n : ℕ) : (Nat.fib (n + 4) : ℤ) = 3 * (Nat.fib (n + 2) : ℤ) - (Nat.fib n : ℤ) := by
  simp [Nat.fib_add_two] <;> ring

theorem geometric_sum_even_powers_real (x : ℝ) (n : ℕ) : (1 - x ^ 2) * ∑ i ∈ Finset.range n, x ^ (2 * i) = 1 - x ^ (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_range_squares_int_pred (n : ℕ) : 6 * ∑ i ∈ Finset.range n, (i : ℤ) ^ 2 = (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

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

theorem sum_choose_mul_three_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), n.choose i * 3 ^ i = 4 ^ n := by simpa [mul_comm] using (add_pow (3:ℕ) 1 n).symm

theorem geometric_sum_neg_two_int (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (-2 : ℤ) ^ i = 1 - (-2) ^ n := by linear_combination geom_sum_mul_neg (-2 : ℤ) n

theorem geometric_sum_third_rat (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (1 / 3 : ℚ) ^ i = 3 - 3 * (1 / 3 : ℚ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem five_dvd_pow_five_sub_self (n : ℤ) : (5 : ℤ) ∣ n ^ 5 - n := by
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ (5:ℕ) - n) 5).mp
    (by push_cast; generalize (n : ZMod 5) = x; revert x; decide)

theorem twentyfour_dvd_four_consecutive_product (n : ℕ) : 24 ∣ n * (n + 1) * (n + 2) * (n + 3) := by
  have h := factorial_dvd_consecutive_prod n 4
  rw [show Nat.factorial 4 = 24 from rfl] at h
  simpa [Finset.prod_range_succ] using h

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

theorem recurrence_triple_plus_two_pow (a : ℕ → ℤ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 3 * a n + 2 ^ n) : ∀ n, a n = 2 * 3 ^ n - 2 ^ n := by intro n; induction n <;> simp [*]; ring

theorem fib_add_five_eq (n : ℕ) : Nat.fib (n + 5) = 5 * Nat.fib (n + 1) + 3 * Nat.fib n := by
  simp only [Nat.fib_add_two]
  ring

theorem one_add_sum_le_prod_one_add (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) : 1 + ∑ i ∈ Finset.range n, f i ≤ ∏ i ∈ Finset.range n, (1 + f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    nlinarith [mul_nonneg (sub_nonneg.2 ih) (hf n), mul_nonneg (Finset.sum_nonneg (s := Finset.range n) fun i _ => hf i) (hf n)]

theorem telescoping_sum_fourth_power_differences (n : ℕ) : ∑ i ∈ Finset.range n, (((i : ℤ) + 1) ^ 4 - (i : ℤ) ^ 4) = (n : ℤ) ^ 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_range_succ_eq_choose_two_succ (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) = (n + 1).choose 2 := by
  rw [Nat.choose_two_right, ← Finset.sum_range_id, Finset.sum_range_succ'] <;> rfl

theorem telescoping_sum_log_ratio (n : ℕ) : ∑ i ∈ Finset.range n, Real.log (((i : ℝ) + 2) / ((i : ℝ) + 1)) = Real.log ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Real.log_div (by positivity) (by positivity)]
    push_cast
    ring_nf

theorem geometric_sum_le_inv (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) : ∑ i ∈ Finset.range n, r ^ i ≤ 1 / (1 - r) := by
  rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
  linarith [pow_nonneg h0 n]

theorem choose_two_double (n : ℕ) : (2 * n).choose 2 = n * (2 * n - 1) := by simp [Nat.choose_two_right, mul_assoc]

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

theorem recurrence_averaging_invariant (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = (a (n + 1) + a n) / 2) : ∀ n, 2 * a (n + 1) + a n = 2 * a 1 + a 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => linarith [(h n : a (n+1+1) = _)]

theorem sum_two_pow_lt_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

end FiniteSums
