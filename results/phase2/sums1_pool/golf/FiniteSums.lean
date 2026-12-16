import Mathlib

namespace FiniteSums

theorem sum_range_succ_id_double (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
  rw [mul_comm 2, Finset.sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]

theorem sum_first_odd_numbers (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n <;> simp_all [Finset.sum_range_succ]
  ring

theorem sum_first_even_numbers (n : ℕ) : ∑ i ∈ Finset.range n, 2 * (i + 1) = n * (n + 1) := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem sum_squares_closed_form (n : ℕ) : 6 * ∑ i ∈ Finset.range (n + 1), i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add] at * <;> linarith

theorem sum_cubes_closed_form (n : ℕ) : 4 * ∑ i ∈ Finset.range (n + 1), i ^ 3 = n ^ 2 * (n + 1) ^ 2 := by
  induction n <;> simp_all [Finset.sum_range_succ, mul_add]; ring

theorem geometric_sum_real_closed_form (x : ℝ) (hx : x ≠ 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i = (x ^ n - 1) / (x - 1) := geom_sum_eq hx n

theorem geometric_sum_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n := by
  induction n <;> simp [Finset.sum_range_succ, pow_succ] at * <;> omega

theorem geometric_sum_three_pow (n : ℕ) : 2 * ∑ i ∈ Finset.range n, 3 ^ i + 1 = 3 ^ n := by
  induction n <;> simp [Finset.sum_range_succ, pow_succ] <;> linarith

theorem geometric_sum_half_rat (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℚ) ^ i = 2 - 2 * (1 / 2 : ℚ) ^ n := by
  induction n <;> simp_all [Finset.sum_range_succ, pow_succ] <;> ring

theorem arithmetic_sum_real (a d : ℝ) (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (a + (i : ℝ) * d) = (n : ℝ) * (2 * a + ((n : ℝ) - 1) * d) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem sum_Icc_one_id (n : ℕ) : 2 * ∑ i ∈ Finset.Icc 1 n, i = n * (n + 1) := by
  induction n <;> simp [Finset.sum_Icc_succ_top, mul_add, *] <;> ring

theorem sum_range_eq_choose_two (n : ℕ) : ∑ i ∈ Finset.range n, i = n.choose 2 := Nat.choose_two_right n ▸ Finset.sum_range_id n

theorem sum_mul_succ_closed_form (n : ℕ) : 3 * ∑ i ∈ Finset.range (n + 1), i * (i + 1) = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith

theorem sum_succ_mul_add_two_closed_form (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (i + 1) * (i + 2) = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring

theorem sum_odd_squares_closed_form (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * (i : ℤ) + 1) ^ 2 = (n : ℤ) * (4 * (n : ℤ) ^ 2 - 1) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem sum_mul_two_pow_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℤ) * 2 ^ i = ((n : ℤ) - 2) * 2 ^ n + 2 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem sum_succ_mul_two_pow_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, ((i : ℤ) + 1) * 2 ^ i = ((n : ℤ) - 1) * 2 ^ n + 1 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem telescoping_sum_reciprocal_products (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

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

theorem sum_fib_even_indices (n : ℕ) : ∑ i ∈ Finset.range (n + 1), Nat.fib (2 * i) + 1 = Nat.fib (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, show 2*(k+1)+1 = 2*k+1+2 by ring, Nat.fib_add_two, show 2*(k+1) = 2*k+1+1 by ring]
    omega

theorem sum_fib_squares (n : ℕ) : ∑ i ∈ Finset.range (n + 1), Nat.fib i ^ 2 = Nat.fib n * Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.fib_add_two]
    ring

theorem fib_cassini_int (n : ℕ) : (Nat.fib (n + 2) : ℤ) * (Nat.fib n : ℤ) - (Nat.fib (n + 1) : ℤ) ^ 2 = (-1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.fib_add_two, show n+1+1 = n+2 from rfl]
    push_cast [Nat.fib_add_two] at *
    linear_combination -ih

theorem sum_choose_mul_two_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), n.choose i * 2 ^ i = 3 ^ n := by
  rw [show (3:ℕ)^n = (2+1)^n by norm_num, add_pow]
  simp [mul_comm]

theorem recurrence_double_closed_form (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * a n) : ∀ n, a n = 2 ^ n := fun n => by induction n <;> simp [*, pow_succ']

theorem recurrence_arithmetic_progression (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) : ∀ n, a n = a 0 + (n : ℝ) * d := by
  intro n
  induction n <;> simp [*, add_mul, add_assoc]

theorem recurrence_geometric_progression (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) : ∀ n, a n = a 0 * r ^ n := fun n => by induction n <;> simp [*] <;> ring

theorem recurrence_affine_closed_form (a : ℕ → ℝ) (r c : ℝ) (hr : r ≠ 1) (h : ∀ n, a (n + 1) = r * a n + c) : ∀ n, a n = r ^ n * a 0 + c * ((r ^ n - 1) / (r - 1)) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [h n, ih]; field_simp [sub_ne_zero.mpr hr]; ring

theorem recurrence_five_six_closed_form (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 5 * a (n + 1) - 6 * a n) : ∀ n, a n = 3 ^ n - 2 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [h0]
    | 1, _ => simp [h1]
    | n+2, ih => rw [h, ih n (by omega), ih (n+1) (by omega)]; ring

theorem recurrence_second_difference_zero (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = 2 * a (n + 1) - a n) : ∀ n, a n = a 0 + (n : ℝ) * (a 1 - a 0) := by
  intro n
  induction n using Nat.twoStepInduction
  · simp
  · simp
  · simp only [h, *]; push_cast; ring

theorem recurrence_odd_increments (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (2 * n + 1)) : ∀ n, a n = n ^ 2 := fun n => by induction n <;> simp [*] <;> ring

theorem recurrence_factorial (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = (n + 1) * a n) : ∀ n, a n = Nat.factorial n := fun n => by induction n <;> simp_all [Nat.factorial_succ]

theorem recurrence_harmonic_fraction (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n / (1 + a n)) : ∀ n, a n = 1 / ((n : ℝ) + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h, ih]
    push_cast
    field_simp <;> ring_nf

theorem arithmetic_progression_sum_formula (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), a i = ((n : ℝ) + 1) * (a 0 + a n) := by
  have hc : ∀ n : ℕ, a n = a 0 + (n : ℝ) * d := fun n => by
    induction n <;> simp [h, *] <;> ring
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, hc (n+1), hc n]
    push_cast
    ring

theorem geometric_progression_sum_formula (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : (r - 1) * ∑ i ∈ Finset.range n, a i = a 0 * (r ^ n - 1) := by
  have hc : ∀ i, a i = a 0 * r ^ i := fun i => by
    induction i <;> simp_all [pow_succ', mul_left_comm]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, hc n]; ring

theorem alternating_sum_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), ((-1 : ℤ) ^ i) = 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [pow_succ, pow_mul]

theorem alternating_sum_squares (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), ((-1 : ℤ) ^ i) * (i : ℤ) ^ 2 = ((-1 : ℤ) ^ n) * (n : ℤ) * ((n : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem tsum_geometric_one_third : ∑' n : ℕ, (1 / 3 : ℝ) ^ n = 3 / 2 := by
  rw [tsum_geometric_of_lt_one] <;> norm_num

theorem three_dvd_four_pow_sub_one (n : ℕ) : (3 : ℤ) ∣ 4 ^ n - 1 := by simpa using sub_dvd_pow_sub_pow (4:ℤ) 1 n

theorem two_pow_le_two_mul_factorial (n : ℕ) : 2 ^ n ≤ 2 * Nat.factorial n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.factorial_succ]
    rcases k with _ | k
    · simp
    · nlinarith [Nat.mul_le_mul_right (k+1).factorial (show 2 ≤ k + 1 + 1 by omega)]

theorem binomial_second_order_lower_bound (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : 2 + 2 * (n : ℝ) * x + (n : ℝ) * ((n : ℝ) - 1) * x ^ 2 ≤ 2 * (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : (0:ℝ) ≤ k*(k-1)*x^3 := by
      rcases k with _ | k
      · simp
      · simp
        positivity
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left ih (by linarith : (0:ℝ) ≤ 1 + x), h, pow_succ (1+x) k]

theorem sum_triple_product_closed_form (n : ℕ) : 4 * ∑ i ∈ Finset.range (n + 1), i * (i + 1) * (i + 2) = n * (n + 1) * (n + 2) * (n + 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_fourth_powers_closed_form (n : ℕ) : 30 * ∑ i ∈ Finset.range (n + 1), (i : ℤ) ^ 4 = (n : ℤ) * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) * (3 * (n : ℤ) ^ 2 + 3 * (n : ℤ) - 1) := by
  induction n
  · simp
  next n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem sum_Icc_squares_rat (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (i : ℚ) ^ 2 = (n : ℚ) * ((n : ℚ) + 1) * (2 * (n : ℚ) + 1) / 6 := by
  induction n <;> simp [Finset.sum_Icc_succ_top, *] <;> ring

theorem sum_mul_geometric_real (x : ℝ) (n : ℕ) : (x - 1) ^ 2 * ∑ i ∈ Finset.range n, (i : ℝ) * x ^ i = ((n : ℝ) - 1) * x ^ (n + 1) - (n : ℝ) * x ^ n + x := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *]
  ring

theorem tsum_mul_geometric_half : ∑' n : ℕ, (n : ℝ) * (1 / 2 : ℝ) ^ n = 2 := by
  rw [tsum_coe_mul_geometric_of_norm_lt_one] <;> norm_num [abs_of_pos]

theorem sum_mul_choose_eq_mul_two_pow (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i * n.choose i = n * 2 ^ n := by
  rw [two_mul]
  nth_rw 2 [← Finset.sum_range_reflect]
  rw [← Finset.sum_add_distrib, ← Nat.sum_range_choose, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := Finset.mem_range_succ_iff.mp hi
  simp only [Nat.add_sub_cancel]
  rw [Nat.choose_symm h, ← add_mul, Nat.add_sub_cancel' h]

theorem sum_arithmetic_pentagonal_int (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (3 * (i : ℤ) + 1) = (n : ℤ) * (3 * (n : ℤ) - 1) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem recurrence_add_two_pow (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 2 ^ n) : ∀ n, a n = 2 ^ n - 1 := fun n => by induction n <;> simp_all [pow_succ] <;> ring

theorem recurrence_double_plus_one (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 1) : ∀ n, a n = 2 ^ n - 1 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih]
    ring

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

theorem recurrence_affine_fixed_point (a : ℕ → ℝ) (r c : ℝ) (hr : r ≠ 1) (h0 : a 0 * (1 - r) = c) (h : ∀ n, a (n + 1) = r * a n + c) : ∀ n, a n = a 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [h n, ih, ← h0]; ring

theorem recurrence_one_three_closed_form (a : ℕ → ℤ) (h0 : a 0 = 1) (h1 : a 1 = 3) (h : ∀ n, a (n + 2) = 3 * a (n + 1) - 2 * a n) : ∀ n, a n = 2 ^ (n + 1) - 1 := by
  have key : ∀ n, a n = 2 ^ (n + 1) - 1 ∧ a (n + 1) = 2 ^ (n + 2) - 1 := fun n => by
    induction n with
    | zero => norm_num [h0, h1]
    | succ k ih => exact ⟨ih.2, by rw [h k, ih.1, ih.2]; ring⟩
  exact fun n => (key n).1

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

theorem geometric_progression_add_index (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (m n : ℕ) : a (m + n) * a 0 = a m * a n := by
  have key : ∀ n, a n = r^n * a 0 := fun n => by
    induction n with
    | zero => simp
    | succ k ih => rw [h, ih]; ring
  rw [key (m+n), key m, key n]
  ring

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

theorem sum_choose_two_eq_choose_three (n : ℕ) : ∑ i ∈ Finset.range n, i.choose 2 = n.choose 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, add_comm]
    exact (Nat.choose_succ_succ n 2).symm

theorem prod_two_mul_succ_eq_two_pow_mul_factorial (n : ℕ) : ∏ i ∈ Finset.range n, (2 * (i + 1)) = 2 ^ n * Nat.factorial n := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_range_add_one_eq_factorial]

theorem prod_one_add_pow_two_pow (x : ℝ) (n : ℕ) : (x - 1) * ∏ i ∈ Finset.range n, (1 + x ^ (2 ^ i)) = x ^ (2 ^ n) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, pow_succ 2 n, pow_mul]
    ring

theorem telescoping_sum_reciprocal_gap_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 3)) = (n : ℝ) * (3 * (n : ℝ) + 5) / (4 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem telescoping_sum_factorial_reciprocals (n : ℕ) : ∑ i ∈ Finset.range n, ((i : ℝ) + 1) / ((Nat.factorial (i + 2) : ℕ) : ℝ) = 1 - 1 / ((Nat.factorial (n + 1) : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ (n+1)]
    push_cast
    field_simp
    ring

theorem six_dvd_cube_sub_self (n : ℤ) : (6 : ℤ) ∣ n ^ 3 - n := by
  rw [Int.dvd_iff_emod_eq_zero]
  rcases (by omega : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5) with h | h | h | h | h | h <;>
    simp [h, pow_succ, Int.mul_emod, Int.sub_emod]

theorem six_dvd_triple_product (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  apply Nat.dvd_of_mod_eq_zero
  have := n.mod_lt (by norm_num : 6 > 0)
  interval_cases hr : n % 6 <;> simp [Nat.mul_mod, Nat.add_mod, hr]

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

theorem prod_odd_even_pairs_eq_factorial (n : ℕ) : ∏ i ∈ Finset.range n, ((2 * i + 1) * (2 * i + 2)) = Nat.factorial (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, show 2*(n+1) = 2*n+1+1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    ring

theorem fib_add_three_eq (n : ℕ) : Nat.fib (n + 3) = 2 * Nat.fib (n + 1) + Nat.fib n := Nat.fib_add_two.trans (by rw [Nat.fib_add_two]; ring)

theorem fib_sq_difference_eq_product (n : ℕ) : (Nat.fib (n + 2) : ℤ) ^ 2 - (Nat.fib (n + 1) : ℤ) ^ 2 = (Nat.fib n : ℤ) * (Nat.fib (n + 3) : ℤ) := by
  rw [Nat.fib_add_two (n := n+1), Nat.fib_add_two]
  push_cast
  ring

theorem fib_add_four_int (n : ℕ) : (Nat.fib (n + 4) : ℤ) = 3 * (Nat.fib (n + 2) : ℤ) - (Nat.fib n : ℤ) := by
  simp [Nat.fib_add_two] <;> ring

theorem double_sum_add_indices (n : ℕ) : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ((i : ℤ) + (j : ℤ)) = (n : ℤ) ^ 2 * ((n : ℤ) - 1) := by
  have hS : ∀ m : ℕ, 2 * ∑ i ∈ Finset.range m, (i : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
  linear_combination (n : ℤ) * hS n

theorem double_sum_mul_indices (n : ℕ) : 4 * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (i : ℤ) * (j : ℤ) = ((n : ℤ) * ((n : ℤ) - 1)) ^ 2 := by
  have h : ∀ m : ℕ, 2 * ∑ i ∈ Finset.range m, (i:ℤ) = (m:ℤ) * ((m:ℤ) - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  rw [← Finset.sum_mul_sum, ← h n]
  ring

theorem geometric_sum_five_pow (n : ℕ) : 4 * ∑ i ∈ Finset.range n, 5 ^ i + 1 = 5 ^ n := by
  induction n <;> simp [Finset.sum_range_succ, pow_succ] <;> linarith

theorem geometric_sum_even_powers_real (x : ℝ) (n : ℕ) : (1 - x ^ 2) * ∑ i ∈ Finset.range n, x ^ (2 * i) = 1 - x ^ (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem recurrence_add_three_closed_form (a : ℕ → ℕ) (h0 : a 0 = 2) (h : ∀ n, a (n + 1) = a n + 3) : ∀ n, a n = 3 * n + 2 := fun n => by induction n <;> simp [*] <;> omega

theorem fib_add_two_le_two_mul_fib_succ (n : ℕ) : Nat.fib (n + 2) ≤ 2 * Nat.fib (n + 1) := by rw [Nat.fib_add_two]; have := @Nat.fib_le_fib_succ n; omega

theorem sum_Icc_cubes_rat (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (i : ℚ) ^ 3 = ((n : ℚ) * ((n : ℚ) + 1) / 2) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [Finset.sum_Icc_succ_top, ih]
    ring

theorem sum_range_squares_int_pred (n : ℕ) : 6 * ∑ i ∈ Finset.range n, (i : ℤ) ^ 2 = (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem geometric_sum_four_pow (n : ℕ) : 3 * ∑ i ∈ Finset.range n, 4 ^ i + 1 = 4 ^ n := by
  induction n <;> simp [Finset.sum_range_succ, pow_succ] at * <;> linarith

theorem geometric_sum_alternating_real (x : ℝ) (n : ℕ) : (1 + x) * ∑ i ∈ Finset.range n, (-x) ^ i = 1 - (-x) ^ n := by rw [← sub_neg_eq_add, mul_neg_geom_sum]

theorem telescoping_sum_three_consecutive_reciprocal (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2) * ((i : ℝ) + 3)) = (n : ℝ) * ((n : ℝ) + 3) / (4 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem sum_choose_sq_eq_central (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (n.choose i) ^ 2 = (2 * n).choose n := by
  rw [two_mul, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_congr rfl fun i hi => by
    simp [Nat.choose_symm (Finset.mem_range_succ_iff.mp hi), sq]

theorem sum_succ_mul_choose (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), (i + 1) * n.choose i = (n + 2) * 2 ^ n := by
  rw [two_mul]
  nth_rw 1 [← Finset.sum_range_reflect (fun i => (i+1) * n.choose i) (n+1)]
  rw [← Finset.sum_add_distrib, ← Nat.sum_range_choose, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
  rw [show n + 1 - 1 - j = n - j by omega, Nat.choose_symm hj', ← add_mul]
  congr 1
  omega

theorem fib_le_two_pow (n : ℕ) : Nat.fib n ≤ 2 ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp
    | 1, _ => simp
    | n+2, ih =>
      have h1 := ih n (by omega)
      have h2 := ih (n+1) (by omega)
      rw [pow_succ] at h2
      rw [Nat.fib_add_two, pow_succ, pow_succ]
      omega

theorem two_dvd_fib_three_mul (n : ℕ) : 2 ∣ Nat.fib (3 * n) := Nat.fib_dvd 3 _ (dvd_mul_right 3 n)

theorem recurrence_double_minus_one (a : ℕ → ℤ) (h0 : a 0 = 3) (h : ∀ n, a (n + 1) = 2 * a n - 1) : ∀ n, a n = 2 ^ (n + 1) + 1 := by
  intro n
  induction n with
  | zero => norm_num [h0]
  | succ k ih => rw [h, ih]; ring

theorem recurrence_triple_root_closed_form (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 3) (h : ∀ n, a (n + 2) = 6 * a (n + 1) - 9 * a n) : ∀ n, a n = (n : ℤ) * 3 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [h0]
    | 1 => simp [h1]
    | n + 2 =>
      rw [h, ih n (by omega), ih (n + 1) (by omega)]
      push_cast
      ring

theorem recurrence_three_minus_two_closed_form (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 5) (h : ∀ n, a (n + 2) = a (n + 1) + 6 * a n) : ∀ n, a n = 3 ^ n - (-2) ^ n := by
  have key : ∀ n, a n = 3 ^ n - (-2) ^ n ∧ a (n+1) = 3 ^ (n+1) - (-2) ^ (n+1) := fun n => by
    induction n with
    | zero => norm_num [h0, h1]
    | succ k ih => exact ⟨ih.2, by rw [h k, ih.1, ih.2]; ring⟩
  exact fun n => (key n).1

theorem recurrence_sum_of_naturals (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n + 1)) : ∀ n, 2 * a n = n * (n + 1) := by
  intro n
  induction n <;> simp [h0, h] <;> nlinarith

theorem recurrence_sum_of_squares (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n + 1) ^ 2) : ∀ n, 6 * a n = n * (n + 1) * (2 * n + 1) := by
  intro n
  induction n <;> simp [*, mul_add]
  ring

theorem recurrence_square_doubling_exponent (a : ℕ → ℕ) (h0 : a 0 = 2) (h : ∀ n, a (n + 1) = a n ^ 2) : ∀ n, a n = 2 ^ (2 ^ n) := by
  intro n
  induction n <;> simp [*, pow_succ, pow_mul]

theorem recurrence_double_plus_index (a : ℕ → ℤ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * a n + (n : ℤ)) : ∀ n, a n = 2 ^ (n + 1) - (n : ℤ) - 1 := by
  intro n
  induction n <;> simp [*] <;> ring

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

theorem recurrence_geometric_pos (a : ℕ → ℝ) (r : ℝ) (hr : 0 < r) (h0 : 0 < a 0) (h : ∀ n, a (n + 1) = r * a n) : ∀ n, 0 < a n := fun n => Nat.rec h0 (fun k ih => (h k).symm ▸ mul_pos hr ih) n

theorem arithmetic_progression_middle_term (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : 2 * a (n + 1) = a n + a (n + 2) := by linarith [h n, h (n + 1)]

theorem geometric_progression_middle_term (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : a (n + 1) ^ 2 = a n * a (n + 2) := by
  rw [show a (n+2) = _ from h (n+1), h]
  ring

theorem recurrence_fibonacci_partial_sum (a : ℕ → ℤ) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, ∑ i ∈ Finset.range n, a i + a 1 = a (n + 1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith [(h n : a (n+1+1) = _)]

theorem sum_Ico_id_closed_form (a b : ℕ) (hab : a ≤ b) : 2 * ∑ i ∈ Finset.Ico a b, (i : ℤ) = ((b : ℤ) - (a : ℤ)) * ((a : ℤ) + (b : ℤ) - 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, mul_add, ih]
    push_cast
    ring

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

theorem prod_odd_mul_two_pow_factorial (n : ℕ) : (∏ i ∈ Finset.range n, (2 * i + 1)) * (2 ^ n * Nat.factorial n) = Nat.factorial (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, show 2*(n+1) = 2*n+1+1 by ring,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, pow_succ, ← ih]
    ring

theorem prod_telescoping_squares_ratio (n : ℕ) : ∏ i ∈ Finset.range n, (((i : ℝ) + 2) ^ 2 / (((i : ℝ) + 1) * ((i : ℝ) + 3))) = 2 * ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp
    ring

theorem three_dvd_cube_add_two_mul (n : ℤ) : (3 : ℤ) ∣ n ^ 3 + 2 * n := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [Int.dvd_iff_emod_eq_zero, pow_succ, Int.add_emod, Int.mul_emod, h]

theorem nine_dvd_four_pow_add_six_mul_sub_one (n : ℕ) : (9 : ℤ) ∣ 4 ^ n + 6 * (n : ℤ) - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨4*m - 2*k + 1, by push_cast [pow_succ]; linarith⟩

theorem one_thirty_three_dvd_eleven_twelve (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 11^(n+1+2) + 12^(2*(n+1)+1) = 11 * (11^(n+2) + 12^(2*n+1)) + 133 * 12^(2*n+1) by ring]
    exact dvd_add (ih.mul_left 11) (dvd_mul_right _ _)

theorem seven_dvd_two_pow_add_three_pow (n : ℕ) : 7 ∣ 2 ^ (n + 2) + 3 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [show 2^(k+1+2) + 3^(2*(k+1)+1) = 2*(2^(k+2)+3^(2*k+1)) + 7*3^(2*k+1) by ring]
    exact (ih.mul_left 2).add (dvd_mul_right 7 _)

theorem six_dvd_sum_squares_product (n : ℕ) : 6 ∣ n * (n + 1) * (2 * n + 1) := by
  apply Nat.dvd_of_mod_eq_zero
  have : n % 6 < 6 := by omega
  interval_cases h : n % 6 <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem tsum_geometric_quarter : ∑' n : ℕ, (1 / 4 : ℝ) ^ n = 4 / 3 := by rw [tsum_geometric_of_lt_one] <;> norm_num

theorem tsum_geometric_scaled (c r : ℝ) (hr : |r| < 1) : ∑' n : ℕ, c * r ^ n = c / (1 - r) := by
  rw [tsum_mul_left, tsum_geometric_of_abs_lt_one hr, div_eq_mul_inv]

theorem tsum_reciprocal_products : ∑' n : ℕ, (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) = 1 := by
  refine HasSum.tsum_eq ((hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity) 1).2 ?_)
  have key : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1:ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = 1 - 1/((n:ℝ)+1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; field_simp; ring
  have h2 := (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at h2
  exact h2.congr fun n => (key n).symm

theorem tendsto_geometric_partial_sums_third : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 / 3 : ℝ) ^ i) Filter.atTop (nhds (3 / 2)) := by
  convert (hasSum_geometric_of_lt_one (r := (1/3:ℝ)) (by norm_num) (by norm_num)).tendsto_sum_nat using 2
  norm_num

theorem tendsto_nat_div_succ : Filter.Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 1) := tendsto_natCast_div_add_atTop 1

theorem sum_first_even_squares (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * (i + 1)) ^ 2 = 2 * n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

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

theorem alternating_sum_odd_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n + 1), ((-1 : ℤ) ^ i) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [pow_succ, pow_mul]

theorem alternating_sum_index_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), ((-1 : ℤ) ^ i) * (i : ℤ) = -(n : ℤ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k+1) = 2*k+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [pow_succ, pow_mul] <;> ring

theorem sum_range_two_mul_int (n : ℕ) : ∑ i ∈ Finset.range (2 * n), (i : ℤ) = (n : ℤ) * (2 * (n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    push_cast
    ring

theorem mean_first_naturals_rat (n : ℕ) (hn : n ≠ 0) : (∑ i ∈ Finset.range n, (i : ℚ)) / (n : ℚ) = ((n : ℚ) - 1) / 2 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, (i : ℚ) = m * (m - 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [h, mul_div_assoc, mul_div_cancel_left₀ _ (by exact_mod_cast hn)]

theorem sum_choose_mul_three_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), n.choose i * 3 ^ i = 4 ^ n := by simpa [mul_comm] using (add_pow (3:ℕ) 1 n).symm

theorem sum_Icc_two_pow_int (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (2 : ℤ) ^ i = 2 ^ (n + 1) - 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top le_add_self, ih]
    ring

theorem geometric_sum_Ico_real (x : ℝ) (m n : ℕ) (hmn : m ≤ n) : (x - 1) * ∑ i ∈ Finset.Ico m n, x ^ i = x ^ n - x ^ m := by
  rw [mul_comm]
  exact geom_sum_Ico_mul x hmn

theorem telescoping_sum_reciprocal_gap_three (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((3 * (i : ℝ) + 1) * (3 * (i : ℝ) + 4)) = (n : ℝ) / (3 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem telescoping_sum_reciprocal_squares_gap (n : ℕ) : ∑ i ∈ Finset.range n, (2 * (i : ℝ) + 3) / (((i : ℝ) + 1) ^ 2 * ((i : ℝ) + 2) ^ 2) = 1 - 1 / ((n : ℝ) + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem sum_Icc_odd_int (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (2 * (i : ℤ) - 1) = (n : ℤ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

theorem geometric_sum_six_pow (n : ℕ) : 5 * ∑ i ∈ Finset.range n, 6 ^ i + 1 = 6 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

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

theorem sum_succ_mul_succ_factorial (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) * Nat.factorial (i + 1) + 1 = Nat.factorial (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ (n+1)]
    nlinarith

theorem sum_fib_add_two (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (i + 2) + 2 = Nat.fib (n + 3) := by
  induction n with
  | zero => simp [Nat.fib_add_two]
  | succ n ih =>
    rw [Finset.sum_range_succ, show n + 1 + 3 = n + 2 + 2 from rfl,
      Nat.fib_add_two (n := n + 2), show n + 2 + 1 = n + 3 from rfl]
    omega

theorem prod_two_pow_eq_two_pow_choose (n : ℕ) : ∏ i ∈ Finset.range n, (2 : ℕ) ^ i = 2 ^ n.choose 2 := by
  rw [Finset.prod_pow_eq_pow_sum, Finset.sum_range_id, Nat.choose_two_right]

theorem sq_sum_le_card_mul_sum_sq_real (f : ℕ → ℝ) (n : ℕ) : (∑ i ∈ Finset.range n, f i) ^ 2 ≤ (n : ℝ) * ∑ i ∈ Finset.range n, f i ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1:ℝ)) f

theorem five_dvd_pow_five_sub_self (n : ℤ) : (5 : ℤ) ∣ n ^ 5 - n := by
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ (5:ℕ) - n) 5).mp
    (by push_cast; generalize (n : ZMod 5) = x; revert x; decide)

theorem twentyfour_dvd_four_consecutive_product (n : ℕ) : 24 ∣ n * (n + 1) * (n + 2) * (n + 3) := by
  have h1 := (Nat.mod_modEq n 24).symm
  exact Nat.dvd_of_mod_eq_zero (Eq.trans (((h1.mul (h1.add_right 1)).mul (h1.add_right 2)).mul (h1.add_right 3)) ((by decide : ∀ r < 24, r * (r+1) * (r+2) * (r+3) % 24 = 0) _ (Nat.mod_lt _ (by norm_num))))

theorem tsum_mul_geometric_third : ∑' n : ℕ, (n : ℝ) * (1 / 3 : ℝ) ^ n = 3 / 4 := by
  rw [tsum_coe_mul_geometric_of_norm_lt_one (by norm_num [Real.norm_eq_abs, abs_lt] : ‖(1/3:ℝ)‖ < 1)]
  norm_num

theorem tsum_geometric_two_thirds : ∑' n : ℕ, (2 / 3 : ℝ) ^ n = 3 := by
  rw [tsum_geometric_of_lt_one] <;> norm_num

theorem tsum_geometric_neg_half : ∑' n : ℕ, (-1 / 2 : ℝ) ^ n = 2 / 3 := by
  rw [tsum_geometric_of_abs_lt_one] <;> norm_num [abs_lt]

theorem tendsto_sum_reciprocal_products : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2))) Filter.atTop (nhds 1) := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = 1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
      have h3 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp <;> ring
  simp only [h]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat

theorem tendsto_nat_div_two_mul_succ : Filter.Tendsto (fun n : ℕ => (n : ℝ) / (2 * (n : ℝ) + 1)) Filter.atTop (nhds (1 / 2)) := by
  have h : Filter.Tendsto (fun n : ℕ => (1:ℝ) / (2 + 1 / (n:ℝ))) Filter.atTop (nhds (1 / (2 + 0))) := by
    apply Filter.Tendsto.div tendsto_const_nhds (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 1))
    norm_num
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have h1 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp
  try ring

theorem recurrence_triple_plus_two (a : ℕ → ℤ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 3 * a n + 2) : ∀ n, a n = 2 * 3 ^ n - 1 := by
  intro n
  induction n <;> simp [*] <;> ring

theorem recurrence_add_three_pow (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 3 ^ n) : ∀ n, 2 * a n = 3 ^ n - 1 := fun n => by induction n <;> simp [*, pow_succ] <;> linarith

theorem recurrence_sum_of_cubes (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n + 1) ^ 3) : ∀ n, 4 * a n = n ^ 2 * (n + 1) ^ 2 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [h, mul_add, ih]; ring

theorem recurrence_four_three_closed_form (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 7 * a (n + 1) - 12 * a n) : ∀ n, a n = 4 ^ n - 3 ^ n := by
  have key : ∀ n, a n = 4 ^ n - 3 ^ n ∧ a (n+1) = 4 ^ (n+1) - 3 ^ (n+1) := fun n => by
    induction n with
    | zero => simp [h0, h1]
    | succ n ih => exact ⟨ih.2, by rw [show a (n+1+1) = _ from h n, ih.2, ih.1]; ring⟩
  exact fun n => (key n).1

theorem recurrence_four_minus_two_closed_form (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 6) (h : ∀ n, a (n + 2) = 2 * a (n + 1) + 8 * a n) : ∀ n, a n = 4 ^ n - (-2) ^ n := fun
  | 0 => by simp [h0]
  | 1 => by norm_num [h1]
  | n+2 => by
    rw [h, recurrence_four_minus_two_closed_form a h0 h1 h n,
      recurrence_four_minus_two_closed_form a h0 h1 h (n+1)]
    ring

theorem recurrence_halving_closed_form (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = a n / 2) : ∀ n, a n = a 0 / 2 ^ n := fun n => by induction n <;> simp [*, pow_succ, div_div]

theorem recurrence_telescoping_reciprocal (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) : ∀ n, a n = (n : ℝ) / ((n : ℝ) + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih]
    push_cast
    field_simp <;> ring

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

theorem recurrence_halving_plus_one (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n / 2 + 1) : ∀ n, a n = 2 - 2 * (1 / 2 : ℝ) ^ n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [h, ih]; ring

theorem recurrence_affine_tendsto (a : ℕ → ℝ) (r c : ℝ) (hr : |r| < 1) (h : ∀ n, a (n + 1) = r * a n + c) : Filter.Tendsto a Filter.atTop (nhds (c / (1 - r))) := by
  have hr1 : 1 - r ≠ 0 := by intro; linarith [(abs_lt.mp hr).2]
  have key : ∀ n, a n = c / (1 - r) + r ^ n * (a 0 - c / (1 - r)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [h, ih, pow_succ]
      linear_combination (div_mul_cancel₀ c hr1).symm
  rw [funext key]
  simpa using ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).mul_const (a 0 - c / (1 - r))).const_add (c / (1 - r))

theorem recurrence_arithmetic_tendsto_atTop (a : ℕ → ℝ) (d : ℝ) (hd : 0 < d) (h : ∀ n, a (n + 1) = a n + d) : Filter.Tendsto a Filter.atTop Filter.atTop := by
  have h1 : ∀ n : ℕ, a n = a 0 + (n : ℝ) * d := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [h, ih]; push_cast; ring
  exact (Filter.tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hd)).congr fun n => (h1 n).symm

theorem geometric_progression_two_step (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : a (n + 2) = r ^ 2 * a n := by
  rw [h (n+1), h]
  ring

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

theorem recurrence_inverse_two_minus (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 1 / (2 - a n)) : ∀ n, a n = (n : ℝ) / ((n : ℝ) + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih]
    have h1 : (n:ℝ) + 1 ≠ 0 := by positivity
    have h2 : 2 - (n:ℝ) / ((n:ℝ) + 1) = ((n:ℝ) + 2) / ((n:ℝ) + 1) := by
      field_simp <;> ring_nf
    rw [h2, one_div_div]
    push_cast
    ring

theorem recurrence_triple_plus_two_pow (a : ℕ → ℤ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 3 * a n + 2 ^ n) : ∀ n, a n = 2 * 3 ^ n - 2 ^ n := by intro n; induction n <;> simp [*]; ring

theorem fib_add_five_eq (n : ℕ) : Nat.fib (n + 5) = 5 * Nat.fib (n + 1) + 3 * Nat.fib n := by
  simp only [Nat.fib_add_two]
  ring

theorem three_dvd_fib_four_mul (n : ℕ) : 3 ∣ Nat.fib (4 * n) := Nat.fib_dvd 4 _ (dvd_mul_right 4 n)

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

theorem sum_inv_sqrt_le_two_sqrt (n : ℕ) : ∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have : 1 / Real.sqrt ((k:ℝ)+1) ≤ 2 * Real.sqrt ((k:ℝ)+1) - 2 * Real.sqrt (k:ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (Real.sqrt (k:ℝ) - Real.sqrt ((k:ℝ)+1)), Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k), Real.sq_sqrt (by positivity : (0:ℝ) ≤ k+1)]
    push_cast
    linarith

theorem one_add_sum_le_prod_one_add (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) : 1 + ∑ i ∈ Finset.range n, f i ≤ ∏ i ∈ Finset.range n, (1 + f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    nlinarith [mul_nonneg (sub_nonneg.2 ih) (hf n), mul_nonneg (Finset.sum_nonneg (s := Finset.range n) fun i _ => hf i) (hf n)]

theorem two_pow_le_factorial_succ (n : ℕ) : 2 ^ n ≤ Nat.factorial (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ, mul_comm (n + 1 + 1)]
    exact Nat.mul_le_mul ih (by omega)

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

theorem sum_arithmetic_four_mul_add_three (n : ℕ) : ∑ i ∈ Finset.range n, (4 * i + 3) = n * (2 * n + 1) := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem recurrence_le_double_bound (a : ℕ → ℝ) (h : ∀ n, a (n + 1) ≤ 2 * a n) : ∀ n, a n ≤ 2 ^ n * a 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; nlinarith [h n]

theorem sum_falling_factorial_two_int (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (i : ℤ) * ((i : ℤ) - 1) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem tsum_geometric_third_shift : ∑' n : ℕ, (1 / 3 : ℝ) ^ (n + 1) = 1 / 2 := by
  simp_rw [pow_succ, tsum_mul_right]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem sum_inv_two_pow_succ_real (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / 2 ^ (i + 1) = 1 - 1 / 2 ^ n := by
  induction n <;> simp_all [Finset.sum_range_succ, pow_succ] <;> ring

theorem sum_Icc_three_pow_nat (n : ℕ) : 2 * ∑ i ∈ Finset.Icc 1 n, 3 ^ i + 3 = 3 ^ (n + 1) := by
  induction n <;> simp_all [Finset.sum_Icc_succ_top, pow_succ] <;> linarith

theorem repunit_sum_ten_pow (n : ℕ) : 9 * ∑ i ∈ Finset.range n, 10 ^ i + 1 = 10 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

theorem sum_range_succ_eq_choose_two_succ (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) = (n + 1).choose 2 := by
  rw [Nat.choose_two_right, ← Finset.sum_range_id, Finset.sum_range_succ'] <;> rfl

theorem sum_cubes_even_numbers (n : ℕ) : ∑ i ∈ Finset.range n, (2 * (i + 1)) ^ 3 = 2 * n ^ 2 * (n + 1) ^ 2 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem sum_triple_consecutive_product (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i + 1) * (i + 2) * (i + 3) = n * (n + 1) * (n + 2) * (n + 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_four_consecutive_product (n : ℕ) : 5 * ∑ i ∈ Finset.range n, (i + 1) * (i + 2) * (i + 3) * (i + 4) = n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
  induction n <;> simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_add 5, *] <;> ring

theorem sum_cube_difference_terms_nat (n : ℕ) : ∑ i ∈ Finset.range n, (3 * i ^ 2 + 3 * i + 1) = n ^ 3 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem sum_succ_mul_geometric_real (x : ℝ) (n : ℕ) : (x - 1) ^ 2 * ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * x ^ i = (n : ℝ) * x ^ (n + 1) - ((n : ℝ) + 1) * x ^ n + 1 := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem telescoping_sum_log_ratio (n : ℕ) : ∑ i ∈ Finset.range n, Real.log (((i : ℝ) + 2) / ((i : ℝ) + 1)) = Real.log ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Real.log_div (by positivity) (by positivity)]
    push_cast
    ring_nf

theorem telescoping_sum_Icc_four_sq_sub_one (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (4 * (i : ℝ) ^ 2 - 1) = (n : ℝ) / (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    have h : 4 * ((n:ℝ)+1)^2 - 1 = (2*n+1)*(2*n+3) := by ring
    rw [h]
    field_simp
    ring

theorem sum_range_succ_sq_six (n : ℕ) : 6 * ∑ i ∈ Finset.range n, (i + 1) ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *]; ring

theorem geometric_sum_seven_pow (n : ℕ) : 6 * ∑ i ∈ Finset.range n, 7 ^ i + 1 = 7 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

theorem geometric_sum_nat_general (q n : ℕ) (hq : 1 ≤ q) : (q - 1) * ∑ i ∈ Finset.range n, q ^ i + 1 = q ^ n := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel, mul_comm]
  exact geom_sum_mul_add p n

theorem alternating_sum_choose (n : ℕ) (hn : 0 < n) : ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (n.choose i : ℤ) = 0 := by rw [Int.alternating_sum_range_choose, if_neg hn.ne']

theorem recurrence_add_four_n_plus_three (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (4 * n + 3)) : ∀ n, a n = 2 * n ^ 2 + n := fun n => by induction n <;> simp [*] <;> ring

theorem recurrence_double_factorial_odd (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = (2 * n + 1) * a n) : ∀ n, a n * (2 ^ n * Nat.factorial n) = Nat.factorial (2 * n) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, show 2*(n+1) = 2*n+1+1 by ring, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, ← ih]
    ring

theorem recurrence_cube_increments (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (3 * n ^ 2 + 3 * n + 1)) : ∀ n, a n = n ^ 3 := by
  intro n
  induction n <;> simp [*] <;> ring

theorem recurrence_factorial_shift (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = (n + 2) * a n) : ∀ n, a n = Nat.factorial (n + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [h, ih, Nat.factorial_succ (n+1)]

theorem recurrence_triple_plus_one_nat (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 3 * a n + 1) : ∀ n, 2 * a n + 1 = 3 ^ n := by
  intro n
  induction n <;> simp_all [pow_succ]
  omega

theorem recurrence_pell_cassini (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 2 * a (n + 1) + a n) : ∀ n, a (n + 2) * a n - a (n + 1) ^ 2 = (-1) ^ (n + 1) := by
  intro n
  induction n with
  | zero => simp [h0, h1]
  | succ n ih =>
    rw [h (n + 1)]
    show (2 * a (n + 2) + a (n + 1)) * a (n + 1) - a (n + 2) ^ 2 = _
    linear_combination -ih - a (n + 2) * h n

theorem five_dvd_fib_five_mul (n : ℕ) : 5 ∣ Nat.fib (5 * n) := Nat.fib_dvd 5 _ (dvd_mul_right 5 n)

theorem geometric_sum_le_inv (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) : ∑ i ∈ Finset.range n, r ^ i ≤ 1 / (1 - r) := by
  rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
  linarith [pow_nonneg h0 n]

theorem prod_one_add_le_exp_sum (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) : ∏ i ∈ Finset.range n, (1 + f i) ≤ Real.exp (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
    have h : 1 + f n ≤ Real.exp (f n) := by
      have := Real.add_one_le_exp (f n)
      linarith
    have h0 : 0 ≤ 1 + f n := by
      have := hf n
      linarith
    exact mul_le_mul ih h h0 (Real.exp_pos _).le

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

theorem arithmetic_sum_nat_general (a d n : ℕ) : 2 * ∑ i ∈ Finset.range n, (a + d * i) = 2 * a * n + d * (n * (n - 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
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

theorem four_dvd_five_pow_sub_one (n : ℕ) : (4 : ℤ) ∣ 5 ^ n - 1 := by simpa using sub_one_dvd_pow_sub_one (5 : ℤ) n

theorem tsum_succ_mul_geometric_half : ∑' n : ℕ, ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n = 4 := by
  have h3 := (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖ < 1)).add (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num))
  convert h3.tsum_eq using 1
  · congr 1; ext n; ring
  · norm_num

theorem tsum_geometric_even_powers_half : ∑' n : ℕ, (1 / 2 : ℝ) ^ (2 * n) = 4 / 3 := by
  simp_rw [pow_mul]
  rw [tsum_geometric_of_lt_one] <;> norm_num

theorem tendsto_geometric_partial_sums_quarter : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 / 4 : ℝ) ^ i) Filter.atTop (nhds (4 / 3)) := by
  convert (hasSum_geometric_of_lt_one (r := (1/4:ℝ)) (by norm_num) (by norm_num)).tendsto_sum_nat using 2
  norm_num

theorem recurrence_double_plus_two_pow (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 2 ^ n) : ∀ n, 2 * a n = n * 2 ^ n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [h, pow_succ]; linarith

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

theorem recurrence_double_plus_three (a : ℕ → ℤ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * a n + 3) : ∀ n, a n = 2 ^ (n + 2) - 3 := by
  intro n
  induction n with
  | zero => norm_num [h0]
  | succ k ih => rw [h, ih]; ring

theorem recurrence_period_two (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = 1 - a n) : ∀ n, a (n + 2) = a n := by
  intro n
  rw [h (n + 1), h]
  ring

theorem recurrence_harmonic_sum (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 1 / ((n : ℝ) + 1)) : ∀ n, a n = ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) := fun n => by induction n <;> simp [*, Finset.sum_range_succ]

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

theorem sum_even_odd_square_differences (n : ℕ) : ∑ i ∈ Finset.range n, ((2 * (i : ℤ) + 2) ^ 2 - (2 * (i : ℤ) + 1) ^ 2) = (n : ℤ) * (2 * (n : ℤ) + 1) := by
  induction n <;> simp [Finset.sum_range_succ, *, -Finset.sum_sub_distrib] <;> ring

theorem alternating_sum_squares_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), ((-1 : ℤ) ^ i) * (i : ℤ) ^ 2 = -((n : ℤ) * (2 * (n : ℤ) - 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [pow_succ, pow_mul]
    ring

theorem sum_floor_half_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), i / 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      show 2*k/2 = k by omega, show (2*k+1)/2 = k by omega]
    rcases k with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]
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

theorem double_sum_geometric_triangle (n : ℕ) : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (i + 1), (2 : ℤ) ^ j = 2 ^ (n + 1) - (n : ℤ) - 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    linear_combination geom_sum_mul (2:ℤ) (k+1)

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

theorem sum_range_id_le_half_sq (n : ℕ) : 2 * ∑ i ∈ Finset.range n, i ≤ n ^ 2 := by
  rw [mul_comm, Finset.sum_range_id_mul_two, sq]
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

theorem prod_cos_doubling_angles (x : ℝ) (n : ℕ) : 2 ^ n * Real.sin x * ∏ i ∈ Finset.range n, Real.cos (2 ^ i * x) = Real.sin (2 ^ n * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, pow_succ', mul_assoc (2:ℝ) (2^n) x, Real.sin_two_mul, ← ih]
    ring

theorem sum_exp_geometric (n : ℕ) : (Real.exp 1 - 1) * ∑ i ∈ Finset.range n, Real.exp (i : ℝ) = Real.exp (n : ℝ) - 1 := by
  simp only [← Real.exp_one_pow]
  rw [mul_comm, geom_sum_mul]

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
