import Mathlib

namespace FiniteSums

theorem sum_range_id_mul_two (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by rw [mul_comm, Finset.sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]

theorem sum_first_odd_numbers_eq_sq (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> ring

theorem sum_squares_closed_form (n : ℕ) : 6 * ∑ i ∈ Finset.range (n + 1), i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n <;> simp_all [Finset.sum_range_succ, mul_add] <;> ring

theorem sum_cubes_eq_sq_of_sum (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i ^ 3 = (∑ i ∈ Finset.range (n + 1), i) ^ 2 := by
  have h : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (n + 1)]
    nlinarith [show 2 * (∑ i ∈ Finset.range (n + 1), i) * (n + 1) = n * (n + 1) * (n + 1) by rw [h n]]

theorem geom_sum_real_closed_form (x : ℝ) (hx : x ≠ 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i = (x ^ n - 1) / (x - 1) := geom_sum_eq hx n

theorem geom_sum_two_nat (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n := by
  induction n <;> simp [Finset.sum_range_succ, pow_succ] <;> omega

theorem geom_sum_three_nat (n : ℕ) : ∑ i ∈ Finset.range n, 2 * 3 ^ i + 1 = 3 ^ n := by
  induction n <;> simp_all [Finset.sum_range_succ, pow_succ] <;> omega

theorem telescoping_sum_reciprocal_product (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp <;> ring

theorem telescoping_sum_reciprocal_triple_product (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2) * ((i : ℝ) + 3)) = (n : ℝ) * ((n : ℝ) + 3) / (4 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem sum_mul_factorial_add_one (n : ℕ) : ∑ i ∈ Finset.range n, i * Nat.factorial i + 1 = Nat.factorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ]
    linarith

theorem sum_fib_sq_eq_mul (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (i + 1) ^ 2 = Nat.fib n * Nat.fib (n + 1) := by
  induction n <;> simp [Finset.sum_range_succ, *, Nat.fib_add_two] <;> ring

theorem sum_fib_odd_index (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (2 * i + 1) = Nat.fib (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih => simp [Finset.sum_range_succ, ih, mul_add, Nat.fib_add_two]

theorem sum_fib_even_index_add_one (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (2 * i + 2) + 1 = Nat.fib (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, show 2*(n+1)+1 = 2*n+1+2 by ring, Nat.fib_add_two (n := 2*n+1), ← ih]
    ring_nf

theorem arithmetic_progression_sum (a d : ℝ) (n : ℕ) : ∑ i ∈ Finset.range n, (a + d * (i : ℝ)) = (n : ℝ) * a + d * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem geom_sum_mul_one_sub (a r : ℝ) (n : ℕ) : (∑ i ∈ Finset.range n, a * r ^ i) * (1 - r) = a * (1 - r ^ n) := by
  rw [← Finset.mul_sum, mul_assoc, geom_sum_mul_neg]

theorem tsum_geometric_mul_const (a r : ℝ) (hr : |r| < 1) : ∑' n : ℕ, a * r ^ n = a / (1 - r) := by
  rw [tsum_mul_left, tsum_geometric_of_abs_lt_one hr, div_eq_mul_inv]

theorem geom_sum_le_inv_one_sub (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ 1 / (1 - x) := by simpa using geom_sum_Ico_le_of_lt_one h0 h1 (m := 0) (n := n)

theorem recurrence_geometric_closed_form (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : a n = a 0 * r ^ n := by
  induction n <;> simp [*, pow_succ] <;> ring

theorem recurrence_arithmetic_closed_form (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : a n = a 0 + (n : ℝ) * d := by
  induction n <;> simp [*, add_mul, add_assoc]

theorem recurrence_affine_closed_form (a : ℕ → ℝ) (r c : ℝ) (hr : r ≠ 1) (h : ∀ n, a (n + 1) = r * a n + c) (n : ℕ) : a n = r ^ n * (a 0 - c / (1 - r)) + c / (1 - r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h, ih]
    field_simp [sub_ne_zero.2 hr.symm]
    ring

theorem recurrence_second_order_two_pow_add_three_pow (a : ℕ → ℝ) (h0 : a 0 = 2) (h1 : a 1 = 5) (h : ∀ n, a (n + 2) = 5 * a (n + 1) - 6 * a n) (n : ℕ) : a n = 2 ^ n + 3 ^ n := by
  have key : ∀ n, a n = 2 ^ n + 3 ^ n ∧ a (n+1) = 2 ^ (n+1) + 3 ^ (n+1) := fun n => by
    induction n with
    | zero => norm_num [h0, h1]
    | succ k ih => exact ⟨ih.2, by rw [show k + 1 + 1 = k + 2 from rfl, h, ih.1, ih.2]; ring⟩
  exact (key n).1

theorem recurrence_double_add_one (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 1) (n : ℕ) : a n + 1 = 2 ^ n := by
  induction n <;> simp [*, pow_succ] <;> omega

theorem recurrence_add_odd_eq_sq (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 2 * n + 1) (n : ℕ) : a n = n ^ 2 := by
  induction n <;> simp [*] <;> ring

theorem recurrence_factorial (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = (n + 1) * a n) (n : ℕ) : a n = Nat.factorial n := by
  induction n <;> simp [*, Nat.factorial_succ]

theorem recurrence_fibonacci_eq_fib (a : ℕ → ℕ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) (n : ℕ) : a n = Nat.fib n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [h0]
    | 1, _ => simp [h1]
    | k + 2, ih => rw [h k, ih k (by omega), ih (k + 1) (by omega), Nat.fib_add_two]; omega

theorem recurrence_harmonic_like (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n / (1 + a n)) (n : ℕ) : a n = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih]
    push_cast
    field_simp

theorem recurrence_sqrt_two_bounded (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = Real.sqrt (2 + a n)) (n : ℕ) : a n < 2 := by
  induction n with
  | zero => simp [h0]
  | succ k ih => rw [h, Real.sqrt_lt' (by norm_num)]; nlinarith

theorem fib_cassini_int (n : ℕ) : ((Nat.fib (n + 1) : ℤ)) ^ 2 - (Nat.fib (n + 2) : ℤ) * (Nat.fib n : ℤ) = (-1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.fib_add_two] at *
    push_cast at *
    linear_combination -ih

theorem sum_range_id_eq_choose_two (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i = Nat.choose (n + 1) 2 := by rw [Finset.sum_range_id, Nat.choose_two_right]

theorem sum_mul_succ_closed_form (n : ℕ) : 3 * ∑ i ∈ Finset.range (n + 1), i * (i + 1) = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_succ_mul_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) * 2 ^ i + 2 ^ n = n * 2 ^ n + 1 := by
  induction n <;> simp [Finset.sum_range_succ, pow_succ] at * <;> nlinarith

theorem sum_sqrt_telescoping (n : ℕ) : ∑ i ∈ Finset.range n, (Real.sqrt ((i : ℝ) + 1) - Real.sqrt (i : ℝ)) = Real.sqrt (n : ℝ) := by simpa using Finset.sum_range_sub (fun i : ℕ => Real.sqrt i) n

theorem sum_inv_sq_le_two_sub_inv (n : ℕ) (hn : 1 ≤ n) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hpos : (0:ℝ) < n := Nat.cast_pos.2 hn
    rw [Finset.sum_range_succ]
    push_cast
    have h : 1/(n:ℝ) - 1/(n+1) - 1/(n+1)^2 = 1/(n*(n+1)^2) := by
      field_simp
      ring
    have : 0 ≤ 1/((n:ℝ)*(n+1)^2) := by positivity
    linarith

theorem sum_half_pow_succ (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

theorem alternating_sum_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), ((-1 : ℤ) ^ i) = 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k+1) = 2*k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [pow_succ, pow_mul]

theorem alternating_sum_odd_numbers (n : ℕ) : ∑ i ∈ Finset.range n, ((-1 : ℤ) ^ i * (2 * (i : ℤ) + 1)) = (-1) ^ (n + 1) * (n : ℤ) := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> ring

theorem sum_first_even_numbers (n : ℕ) : ∑ i ∈ Finset.range n, 2 * (i + 1) = n * (n + 1) := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem sum_difference_of_squares (n : ℕ) : ∑ i ∈ Finset.range n, (((i : ℤ) + 1) ^ 2 - (i : ℤ) ^ 2) = (n : ℤ) ^ 2 := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> linarith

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
    field_simp <;> ring

theorem sum_odd_squares_closed_form (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * i + 1) ^ 2 + n = 4 * n ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith

theorem sum_fourth_powers_rat (n : ℕ) : ∑ i ∈ Finset.range (n + 1), ((i : ℚ) ^ 4) = (n : ℚ) * ((n : ℚ) + 1) * (2 * (n : ℚ) + 1) * (3 * (n : ℚ) ^ 2 + 3 * (n : ℚ) - 1) / 30 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem sum_mul_geometric_closed_form (x : ℝ) (hx : x ≠ 1) (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) * x ^ i = (x - (n : ℝ) * x ^ n + ((n : ℝ) - 1) * x ^ (n + 1)) / (1 - x) ^ 2 := by
  have h : (1 - x) ≠ 0 := sub_ne_zero.mpr hx.symm
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem arithmetic_sequence_middle_term_mean (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : a (n + 1) = (a n + a (n + 2)) / 2 := by linarith [h n, (h (n+1) : a (n+2) = _)]

theorem geometric_sequence_middle_term_sq (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : a n * a (n + 2) = a (n + 1) ^ 2 := by rw [show a (n+2) = _ from h (n+1), h n]; ring

theorem geometric_sequence_partial_sum_telescope (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : (r - 1) * ∑ i ∈ Finset.range n, a i = a n - a 0 := by
  induction n <;> simp_all [Finset.sum_range_succ, mul_add] <;> ring

theorem sum_cubes_four_mul (n : ℕ) : 4 * ∑ i ∈ Finset.range (n + 1), i ^ 3 = n ^ 2 * (n + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_odd_cubes_add_sq (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) ^ 3 + n ^ 2 = 2 * n ^ 4 := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> nlinarith

theorem sum_even_squares_closed_form (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * (i + 1)) ^ 2 = 2 * n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_triple_product_closed_form (n : ℕ) : 4 * ∑ i ∈ Finset.range (n + 1), i * (i + 1) * (i + 2) = n * (n + 1) * (n + 2) * (n + 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_cube_telescope_nat (n : ℕ) : ∑ i ∈ Finset.range n, (3 * i ^ 2 + 3 * i + 1) = n ^ 3 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem sum_range_two_mul_add_one (n : ℕ) : ∑ i ∈ Finset.range (2 * n + 1), i = n * (2 * n + 1) := by
  rw [Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_left_comm, Nat.mul_div_cancel_left _ two_pos, mul_comm]

theorem sum_arith_three_mul_add_one (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (3 * i + 1) + n = 3 * n ^ 2 := by
  induction n <;> simp [Finset.sum_range_succ] <;> nlinarith

theorem sum_fib_add_two (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (i + 2) + 2 = Nat.fib (n + 3) := by
  induction n with
  | zero => simp [Nat.fib_add_two]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h2 : Nat.fib (n+4) = Nat.fib (n+2) + Nat.fib (n+3) := Nat.fib_add_two
    show _ = Nat.fib (n+4)
    omega

theorem geom_sum_five_nat (n : ℕ) : 4 * ∑ i ∈ Finset.range n, 5 ^ i + 1 = 5 ^ n := by
  induction n <;> simp [Finset.sum_range_succ, pow_succ] at * <;> omega

theorem geom_sum_four_nat (n : ℕ) : 3 * ∑ i ∈ Finset.range n, 4 ^ i + 1 = 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

theorem geom_sum_one_third_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 3 : ℝ) ^ i = 3 / 2 * (1 - (1 / 3 : ℝ) ^ n) := by
  rw [geom_sum_eq (by norm_num)]
  ring

theorem geom_sum_even_powers_mul (x : ℝ) (n : ℕ) : (∑ i ∈ Finset.range n, x ^ (2 * i)) * (1 - x ^ 2) = 1 - x ^ (2 * n) := by
  simp only [pow_mul]
  exact geom_sum_mul_neg _ n

theorem alternating_sum_odd_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n + 1), ((-1 : ℤ) ^ i) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    norm_num [pow_succ, pow_mul]

theorem geom_sum_half_lt_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i < 2 := by
  rw [geom_sum_eq (by norm_num), div_lt_iff_of_neg (by norm_num)]
  linarith [pow_pos (by norm_num : (0:ℝ) < 1/2) n]

theorem tendsto_geom_sum_half : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i) Filter.atTop (nhds 2) := hasSum_geometric_two.tendsto_sum_nat

theorem tsum_geometric_one_third : ∑' n : ℕ, (1 / 3 : ℝ) ^ n = 3 / 2 := by
  rw [tsum_geometric_of_lt_one] <;> norm_num

theorem tsum_geometric_shift (x : ℝ) (hx : |x| < 1) : ∑' n : ℕ, x ^ (n + 1) = x / (1 - x) := by
  simp_rw [pow_succ, tsum_mul_right, tsum_geometric_of_abs_lt_one hx, div_eq_inv_mul]

theorem six_dvd_seven_pow_sub_one (n : ℕ) : (6 : ℤ) ∣ 7 ^ n - 1 := by simpa using sub_dvd_pow_sub_pow (7 : ℤ) 1 n

theorem nine_dvd_four_pow_add_fifteen_mul_sub_one (n : ℕ) : (9 : ℤ) ∣ 4 ^ n + 15 * (n : ℤ) - 1 := by
  induction n with
  | zero => norm_num
  | succ n ih => push_cast [pow_succ] at *; omega

theorem recurrence_add_index (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + n) (n : ℕ) : 2 * a n + n = n ^ 2 := by
  induction n <;> simp [*] <;> nlinarith

theorem recurrence_second_order_arithmetic (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = 2 * a (n + 1) - a n) (n : ℕ) : a n = a 0 + (n : ℝ) * (a 1 - a 0) := by
  have key : ∀ n : ℕ, a n = a 0 + (n : ℝ) * (a 1 - a 0) ∧ a (n+1) = a 0 + ((n : ℝ) + 1) * (a 1 - a 0) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      rw [show a (k + 1 + 1) = _ from h k, h1, h2]
      push_cast
      constructor <;> ring
  exact (key n).1

theorem recurrence_double_root (a : ℕ → ℝ) (h0 : a 0 = 1) (h1 : a 1 = 4) (h : ∀ n, a (n + 2) = 4 * a (n + 1) - 4 * a n) (n : ℕ) : a n = ((n : ℝ) + 1) * 2 ^ n := by
  have key : ∀ n : ℕ, a n = ((n : ℝ) + 1) * 2 ^ n ∧ a (n+1) = (((n+1 : ℕ) : ℝ) + 1) * 2 ^ (n+1) := by
    intro n
    induction n with
    | zero => norm_num [h0, h1]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [h k, ih.1, ih.2]
      push_cast
      ring
  exact (key n).1

theorem recurrence_lucas_via_fib (a : ℕ → ℤ) (h0 : a 0 = 2) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) (n : ℕ) : a n = 2 * (Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ) := by
  induction n using Nat.twoStepInduction <;> simp [h, *, Nat.fib_add_two] <;> ring

theorem recurrence_add_two_pow (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 2 ^ n) (n : ℕ) : a n + 1 = 2 ^ n := by
  induction n <;> simp [h, h0, pow_succ] <;> omega

theorem recurrence_square_two (a : ℕ → ℕ) (h0 : a 0 = 2) (h : ∀ n, a (n + 1) = a n ^ 2) (n : ℕ) : a n = 2 ^ (2 ^ n) := by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [h, ih, ← pow_mul, ← pow_succ]

theorem recurrence_geometric_monotone (a : ℕ → ℝ) (r : ℝ) (hr : 1 ≤ r) (ha : 0 ≤ a 0) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : a n ≤ a (n + 1) := by
  have hnn : ∀ n, 0 ≤ a n := fun n => by
    induction n with
    | zero => exact ha
    | succ k ih => rw [h k]; nlinarith
  rw [h n]; nlinarith [hnn n]

theorem recurrence_three_mul_add_two_pow (a : ℕ → ℤ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 3 * a n + 2 ^ n) (n : ℕ) : a n = 2 * 3 ^ n - 2 ^ n := by
  induction n <;> simp [*, pow_succ] <;> ring

theorem recurrence_add_succ_sq (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n + 1) ^ 2) (n : ℕ) : 6 * a n = n * (n + 1) * (2 * n + 1) := by
  induction n <;> simp [*, mul_add] <;> ring

theorem telescoping_sum_reciprocal_gap_two (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 3)) = 3 / 2 - 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    field_simp
    ring

theorem sum_div_succ_factorial (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) / ((Nat.factorial (i + 1) : ℕ) : ℝ) = 1 - 1 / ((Nat.factorial n : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ]
    push_cast
    field_simp
    ring

theorem sum_choose_add_diagonal (m n : ℕ) : ∑ i ∈ Finset.range (n + 1), Nat.choose (m + i) i = Nat.choose (m + n + 1) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, ← add_assoc, Nat.choose_succ_succ (m+n+1) n]

theorem prod_odd_mul_two_pow_factorial (n : ℕ) : (∏ i ∈ Finset.range n, (2 * i + 1)) * (2 ^ n * Nat.factorial n) = Nat.factorial (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, show 2*(n+1) = 2*n+1+1 by ring, Nat.factorial_succ (2*n+1),
      Nat.factorial_succ (2*n), Nat.factorial_succ n, pow_succ, ← ih]
    ring

theorem prod_one_sub_inv_sq_add_two (n : ℕ) : ∏ i ∈ Finset.range n, (1 - 1 / ((i : ℝ) + 2) ^ 2) = ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp
    ring

theorem prod_succ_div_add_two (n : ℕ) : ∏ i ∈ Finset.range n, (((i : ℝ) + 1) / ((i : ℝ) + 2)) = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp <;> ring

theorem arithmetic_sequence_add_index (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (m n : ℕ) : a (m + n) + a 0 = a m + a n := by
  induction n with
  | zero => simp
  | succ k ih => rw [← add_assoc, h, h]; linarith

theorem geometric_sequence_mul_index (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (m n : ℕ) : a (m + n) * a 0 = a m * a n := by
  have hform : ∀ n, a n = r^n * a 0 := fun n => by
    induction n with
    | zero => simp
    | succ k ih => rw [h k, ih]; ring
  rw [hform (m+n), hform m, hform n]; ring

theorem sum_choose_mul_two_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), Nat.choose n i * 2 ^ i = 3 ^ n := by simpa [mul_comm] using (add_pow (2:ℕ) 1 n).symm

theorem alternating_sum_squares (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), ((-1 : ℤ) ^ i * (i : ℤ) ^ 2) = (-1) ^ n * ((n : ℤ) * ((n : ℤ) + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem sum_int_mul_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℤ) * 2 ^ i = ((n : ℤ) - 2) * 2 ^ n + 2 := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> ring

theorem sum_succ_div_two_pow_succ (n : ℕ) : ∑ i ∈ Finset.range n, ((i : ℝ) + 1) / 2 ^ (i + 1) + ((n : ℝ) + 2) / 2 ^ n = 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linear_combination ih

theorem two_pow_le_two_mul_factorial (n : ℕ) : 2 ^ n ≤ 2 * Nat.factorial n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases k with _ | m
    · simp
    · rw [pow_succ, Nat.factorial_succ]; nlinarith [Nat.zero_le (m * (m + 1).factorial)]

theorem sum_sq_le_cube (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [Nat.zero_le (n ^ 2), Nat.zero_le n]

theorem fib_sq_add_mul (n : ℕ) : Nat.fib (n + 2) ^ 2 = Nat.fib (n + 1) ^ 2 + Nat.fib n * Nat.fib (n + 3) := by
  rw [Nat.fib_add_two (n := n+1), Nat.fib_add_two]
  ring

theorem sum_reciprocal_product_lt_one (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) < 1 := by
  have h (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = 1 - 1 / ((n : ℝ) + 1) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  rw [h]
  linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]

theorem doubling_sequence_partial_sum (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = 2 * a n) (n : ℕ) : ∑ i ∈ Finset.range n, a i + a 0 = a n := by
  induction n <;> simp [Finset.sum_range_succ, h] <;> linarith

theorem telescoping_sum_reciprocal_odd_product (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 3)) = (n : ℝ) / (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem sum_succ_mul_factorial_succ (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) * Nat.factorial (i + 1) + 1 = Nat.factorial (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ (n+1)]
    nlinarith

theorem sum_succ_sq_closed_form (n : ℕ) : 6 * ∑ i ∈ Finset.range n, (i + 1) ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem sum_succ_cubes_four_mul (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i + 1) ^ 3 = n ^ 2 * (n + 1) ^ 2 := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem sum_choose_succ_two_eq_choose_three (n : ℕ) : ∑ i ∈ Finset.range n, Nat.choose (i + 1) 2 = Nat.choose (n + 1) 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : (n+1+1).choose 3 = (n+1).choose 2 + (n+1).choose 3 := Nat.choose_succ_succ _ _
    omega

theorem sum_four_consecutive_product (n : ℕ) : 5 * ∑ i ∈ Finset.range (n + 1), i * (i + 1) * (i + 2) * (i + 3) = n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_even_cubes_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, (2 * (i + 1)) ^ 3 = 2 * n ^ 2 * (n + 1) ^ 2 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem sum_difference_of_cubes (n : ℕ) : ∑ i ∈ Finset.range n, (((i : ℤ) + 1) ^ 3 - (i : ℤ) ^ 3) = (n : ℤ) ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem alternating_sum_range_two_mul_id (n : ℕ) : ∑ i ∈ Finset.range (2 * n), ((-1 : ℤ) ^ i * (i : ℤ)) = -(n : ℤ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k+1) = 2*k+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [pow_succ, pow_mul]
    ring

theorem sum_range_two_mul_split (f : ℕ → ℝ) (n : ℕ) : ∑ i ∈ Finset.range (2 * n), f i = ∑ i ∈ Finset.range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k+1) = 2 * k + 1 + 1 by ring]
    simp only [Finset.sum_range_succ, ih]
    ring

theorem geom_sum_neg_two_int (n : ℕ) : (3 : ℤ) * ∑ i ∈ Finset.range n, (-2 : ℤ) ^ i = 1 - (-2) ^ n := by
  linear_combination -geom_sum_mul (-2:ℤ) n

theorem geom_sum_two_thirds_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, (2 / 3 : ℝ) ^ i = 3 * (1 - (2 / 3 : ℝ) ^ n) := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem geom_sum_shift_mul_one_sub (x : ℝ) (n k : ℕ) : (∑ i ∈ Finset.range n, x ^ (i + k)) * (1 - x) = x ^ k - x ^ (n + k) := by
  simp_rw [pow_add, ← Finset.sum_mul]
  rw [mul_right_comm, geom_sum_mul_neg]
  ring

theorem telescoping_sum_inv_sub_inv (n : ℕ) : ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) = 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem telescoping_sum_inv_sq_diff (n : ℕ) : ∑ i ∈ Finset.range n, ((2 * (i : ℝ) + 3) / (((i : ℝ) + 1) ^ 2 * ((i : ℝ) + 2) ^ 2)) = 1 - 1 / ((n : ℝ) + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem sum_log_ratio_telescoping (n : ℕ) : ∑ i ∈ Finset.range n, Real.log (((i : ℝ) + 2) / ((i : ℝ) + 1)) = Real.log ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, ← Real.log_mul (by positivity : (k:ℝ)+1 ≠ 0) (by positivity : ((k:ℝ)+2)/(k+1) ≠ 0)]
    push_cast
    congr 1
    field_simp <;> ring

theorem prod_two_mul_succ_eq_two_pow_mul_factorial (n : ℕ) : ∏ i ∈ Finset.range n, (2 * (i + 1)) = 2 ^ n * Nat.factorial n := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_range_add_one_eq_factorial]

theorem two_pow_le_factorial_succ (n : ℕ) : 2 ^ n ≤ Nat.factorial (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.factorial_succ (n+1)]
    nlinarith [Nat.factorial_pos (n+1), Nat.zero_le n]

theorem sum_cubes_le_pow_four (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 3 ≤ n ^ 4 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [Nat.zero_le (k^3), Nat.zero_le (k^2)]

theorem three_mul_sum_sq_le_cube (n : ℕ) : 3 * ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by
  induction' n with k <;> simp_all [Finset.sum_range_succ] <;> nlinarith [k.zero_le]

theorem geom_sum_le_card_of_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ (n : ℝ) := by simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) => pow_le_one₀ (n := i) h0 h1

theorem recurrence_double_add_index (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + n) (n : ℕ) : a n + n + 1 = 2 ^ n := by
  induction n <;> simp [*, pow_succ] <;> omega

theorem recurrence_triple_add_two (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 3 * a n + 2) (n : ℕ) : a n + 1 = 3 ^ n := by
  induction n <;> simp [*, pow_succ] <;> omega

theorem recurrence_add_mul_succ_cube (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + n * (n + 1)) (n : ℕ) : 3 * a n + n = n ^ 3 := by
  induction n <;> simp [h, h0] <;> nlinarith

theorem recurrence_jacobsthal (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + 2 * a n) (n : ℕ) : 3 * a n = 2 ^ n - (-1) ^ n := by
  induction n using Nat.twoStepInduction
  · simp [h0]
  · norm_num [h1]
  · rename_i k ih1 ih2
    rw [h, mul_add, mul_left_comm, ih1, ih2]
    ring

theorem recurrence_two_pow_sub_one (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 3 * a (n + 1) - 2 * a n) (n : ℕ) : a n = 2 ^ n - 1 := by
  have key : ∀ n : ℕ, a n = 2 ^ n - 1 ∧ a (n+1) = 2 ^ (n+1) - 1 := fun n => by
    induction n with
    | zero => norm_num [h0, h1]
    | succ n ih =>
      exact ⟨ih.2, by linear_combination (h n : a (n+1+1) = 3 * a (n+1) - 2 * a n) + 3 * ih.2 - 2 * ih.1⟩
  exact (key n).1

theorem recurrence_neg_geometric (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = -a n) (n : ℕ) : a n = (-1) ^ n * a 0 := by
  induction n <;> simp [*, pow_succ]

theorem recurrence_inv_two_sub (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 1 / (2 - a n)) (n : ℕ) : a n = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have hn : (n:ℝ) + 1 ≠ 0 := by positivity
    rw [h, ih, show (2:ℝ) - n/(n+1) = (n+2)/(n+1) by field_simp; ring, one_div_div]
    push_cast
    ring

theorem arithmetic_sequence_shift (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (m k : ℕ) : a (m + k) = a m + (k : ℝ) * d := by
  induction k with
  | zero => simp
  | succ k ih => rw [← add_assoc, h, ih]; push_cast; ring

theorem geometric_sequence_shift (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (m k : ℕ) : a (m + k) = a m * r ^ k := by
  induction k <;> simp [← add_assoc, *, pow_succ] <;> ring

theorem geometric_sequence_partial_sum_div (a : ℕ → ℝ) (r : ℝ) (hr : r ≠ 1) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : ∑ i ∈ Finset.range n, a i = a 0 * (r ^ n - 1) / (r - 1) := by
  have ha : ∀ k, a k = a 0 * r ^ k := fun k => by
    induction k <;> simp [h, *, pow_succ] <;> ring
  rw [Finset.sum_congr rfl fun i _ => ha i, ← Finset.mul_sum, geom_sum_eq hr n, mul_div_assoc]

theorem arithmetic_sequence_partial_sum_two_mul (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : 2 * ∑ i ∈ Finset.range n, a i = (n : ℝ) * (2 * a 0 + ((n : ℝ) - 1) * d) := by
  have hform : ∀ i : ℕ, a i = a 0 + (i : ℝ) * d := fun i => by
    induction i <;> simp [h, *] <;> ring
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, hform k]
    push_cast
    ring

theorem geometric_sequence_pos (a : ℕ → ℝ) (r : ℝ) (h0 : 0 < a 0) (hr : 0 < r) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : 0 < a n := by
  induction n <;> simp [*, mul_pos]

theorem geometric_sequence_step_le (a : ℕ → ℝ) (r : ℝ) (h0 : 0 ≤ a 0) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : a (n + 1) ≤ a n := by
  have hn : ∀ m, 0 ≤ a m := fun m => by induction m <;> simp [h, mul_nonneg, *]
  rw [h n]
  exact mul_le_of_le_one_left (hn n) hr1

theorem tendsto_geometric_recurrence_zero (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ n, a (n + 1) = r * a n) : Filter.Tendsto a Filter.atTop (nhds 0) := by
  have h1 : ∀ n, a n = a 0 * r ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [h, ih]; ring
  rw [funext h1]
  simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).const_mul (a 0)

theorem tsum_geometric_neg_half : ∑' n : ℕ, (-1 / 2 : ℝ) ^ n = 2 / 3 := by
  rw [tsum_geometric_of_abs_lt_one (by norm_num [abs_lt] : |(-1 / 2 : ℝ)| < 1)]
  norm_num

theorem fib_lt_two_pow (n : ℕ) : Nat.fib n < 2 ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · have := ih n (by omega)
      have := ih (n+1) (by omega)
      rw [Nat.fib_add_two]
      simp only [pow_succ] at *
      omega

theorem fib_add_three_eq (n : ℕ) : Nat.fib (n + 3) = 2 * Nat.fib (n + 1) + Nat.fib n := by
  have h : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two (n := n + 1)
  have := @Nat.fib_add_two n
  omega

theorem fib_add_four_add_fib (n : ℕ) : Nat.fib (n + 4) + Nat.fib n = 3 * Nat.fib (n + 2) := by simp [Nat.fib_add_two]; omega

theorem fib_two_mul_add_two_add_sq (n : ℕ) : Nat.fib (2 * n + 2) + Nat.fib n ^ 2 = Nat.fib (n + 2) ^ 2 := by rw [Nat.fib_two_mul_add_two, Nat.fib_add_two]; ring

theorem three_dvd_four_pow_add_two (n : ℕ) : (3 : ℤ) ∣ 4 ^ n + 2 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

theorem four_dvd_five_pow_sub_one (n : ℕ) : (4 : ℤ) ∣ 5 ^ n - 1 := by simpa using sub_dvd_pow_sub_pow (5:ℤ) 1 n

theorem seven_dvd_eight_pow_sub_one (n : ℕ) : (7 : ℤ) ∣ 8 ^ n - 1 := by simpa using sub_dvd_pow_sub_pow (8:ℤ) 1 n

theorem two_dvd_int_mul_succ (n : ℤ) : (2 : ℤ) ∣ n * (n + 1) := (Int.even_mul_succ_self n).two_dvd

theorem sum_choose_mul_three_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), Nat.choose n i * 3 ^ i = 4 ^ n := by simpa [mul_comm] using (add_pow (3:ℕ) 1 n).symm

theorem sum_two_pow_succ_add_two (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ (i + 1) + 2 = 2 ^ (n + 1) := by
  induction n <;> simp_all [Finset.sum_range_succ, pow_succ] <;> omega

theorem sum_range_id_real (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem sum_four_mul_add_three (n : ℕ) : ∑ i ∈ Finset.range n, (4 * i + 3) = n * (2 * n + 1) := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> ring

theorem sum_sq_real_closed_form (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (i : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> ring

theorem sum_Icc_id_mul_two (n : ℕ) : 2 * ∑ i ∈ Finset.Icc 1 n, i = n * (n + 1) := by
  induction n <;> simp [Finset.sum_Icc_succ_top, mul_add, *] <;> ring

theorem sum_Icc_sq_closed_form (n : ℕ) : 6 * ∑ i ∈ Finset.Icc 1 n, i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

theorem sum_Icc_cubes_closed_form (n : ℕ) : 4 * ∑ i ∈ Finset.Icc 1 n, i ^ 3 = n ^ 2 * (n + 1) ^ 2 := by
  induction n <;> simp_all [Finset.sum_Icc_succ_top, mul_add]
  ring

theorem sum_Ico_odd_add_sq (a b : ℕ) (h : a ≤ b) : (∑ i ∈ Finset.Ico a b, (2 * i + 1)) + a ^ 2 = b ^ 2 := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn]
    nlinarith

theorem sum_range_sq_real_pred (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem sum_range_cubes_real_pred (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) ^ 3 = ((n : ℝ) * ((n : ℝ) - 1) / 2) ^ 2 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem sum_range_mul_succ_add_cube (n : ℕ) : 3 * (∑ i ∈ Finset.range n, i * (i + 1)) + n = n ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ]; nlinarith

theorem sum_range_mul_two_pow_nat (n : ℕ) : (∑ i ∈ Finset.range n, i * 2 ^ i) + 2 ^ (n + 1) = n * 2 ^ n + 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ, pow_succ] at *
    nlinarith

theorem sum_int_mul_three_pow (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i : ℤ) * 3 ^ i = 3 + (2 * (n : ℤ) - 3) * 3 ^ n := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem geom_sum_three_real (n : ℕ) : ∑ i ∈ Finset.range n, (3 : ℝ) ^ i = (3 ^ n - 1) / 2 := by
  rw [geom_sum_eq] <;> norm_num

theorem geom_sum_neg_half_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, (-1 / 2 : ℝ) ^ i = 2 / 3 * (1 - (-1 / 2 : ℝ) ^ n) := by
  rw [geom_sum_eq (by norm_num)]
  ring

theorem card_le_geom_sum_of_one_le (x : ℝ) (h : 1 ≤ x) (n : ℕ) : (n : ℝ) ≤ ∑ i ∈ Finset.range n, x ^ i := by
  simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) => one_le_pow₀ (n := i) h

theorem sum_fourth_power_telescope_nat (n : ℕ) : ∑ i ∈ Finset.range n, (4 * i ^ 3 + 6 * i ^ 2 + 4 * i + 1) = n ^ 4 := by
  induction n <;> simp [Finset.sum_range_succ, *]
  ring

theorem sum_inv_sqrt_add_sqrt (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (Real.sqrt ((i : ℝ) + 1) + Real.sqrt (i : ℝ)) = Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [← eq_sub_iff_add_eq', div_eq_iff (by positivity)]
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg k : (0:ℝ) ≤ k), Real.sq_sqrt (by positivity : (0:ℝ) ≤ k+1)]

theorem prod_add_three_div_add_one (n : ℕ) : ∏ i ∈ Finset.range n, (((i : ℝ) + 3) / ((i : ℝ) + 1)) = ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp <;> ring

theorem sum_arithmetic_int_two_mul (a d : ℤ) (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (a + d * (i : ℤ)) = (n : ℤ) * (2 * a + d * ((n : ℤ) - 1)) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem two_mul_add_one_le_three_pow (n : ℕ) : 2 * n + 1 ≤ 3 ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

theorem fib_add_five_eq (n : ℕ) : Nat.fib (n + 5) = 5 * Nat.fib (n + 1) + 3 * Nat.fib n := by simp only [Nat.fib_add_two]; ring

theorem fib_add_four_eq (n : ℕ) : Nat.fib (n + 4) = 3 * Nat.fib (n + 1) + 2 * Nat.fib n := by
  simp only [Nat.fib_add_two]
  omega

theorem recurrence_triangular_numbers (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n + 1)) (n : ℕ) : 2 * a n = n * (n + 1) := by
  induction n <;> simp_all <;> nlinarith

theorem recurrence_two_mul_sub_one (a : ℕ → ℝ) (h0 : a 0 = 2) (h : ∀ n, a (n + 1) = 2 * a n - 1) (n : ℕ) : a n = 2 ^ n + 1 := by
  induction n <;> simp [*] <;> ring

theorem recurrence_second_order_three_pow_sub_neg_two_pow (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + 6 * a n) (n : ℕ) : 5 * a n = 3 ^ n - (-2) ^ n := by
  refine Nat.twoStepInduction ?_ ?_ (fun k h1' h2' => ?_) n
  · norm_num [h0]
  · norm_num [h1]
  · linear_combination 5 * h k + h2' + 6 * h1'

theorem recurrence_second_order_three_pow_sub_one (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 2) (h : ∀ n, a (n + 2) = 4 * a (n + 1) - 3 * a n) (n : ℕ) : a n = 3 ^ n - 1 := by
  have key : ∀ n, a n = 3 ^ n - 1 ∧ a (n+1) = 3 ^ (n+1) - 1 := fun n => by
    induction n with
    | zero => norm_num [h0, h1]
    | succ k ih => exact ⟨ih.2, by rw [h k, ih.1, ih.2]; ring⟩
  exact (key n).1

theorem recurrence_fibonacci_ones (a : ℕ → ℕ) (h0 : a 0 = 1) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) (n : ℕ) : a n = Nat.fib (n + 1) := by
  match n with
  | 0 => simp [h0]
  | 1 => simp [h1]
  | n+2 =>
    rw [h, recurrence_fibonacci_ones a h0 h1 h (n+1), recurrence_fibonacci_ones a h0 h1 h n]
    exact ((Nat.fib_add_two (n := n+1)).trans (add_comm _ _)).symm

theorem recurrence_inv_one_add_two_mul (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n / (1 + 2 * a n)) (n : ℕ) : a n = 1 / (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    push_cast
    field_simp <;> ring

theorem recurrence_add_reciprocal_product (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) (n : ℕ) : a n = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    push_cast
    field_simp
    ring

theorem recurrence_triple_add_four (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 3 * a n + 4) (n : ℕ) : a n + 2 = 3 ^ (n + 1) := by
  induction n with
  | zero => simp [h0]
  | succ k ih => rw [h, pow_succ]; omega

theorem recurrence_add_cube_difference (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 3 * n ^ 2 + 3 * n + 1) (n : ℕ) : a n = n ^ 3 := by induction n <;> simp [*] <;> ring

theorem recurrence_one_sub_period_two (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = 1 - a n) (n : ℕ) : a (n + 2) = a n := (h (n+1)).trans (by rw [h]; ring)

theorem tsum_geometric_two_thirds : ∑' n : ℕ, (2 / 3 : ℝ) ^ n = 3 := by
  rw [tsum_geometric_of_lt_one] <;> norm_num

theorem tsum_geometric_one_tenth : ∑' n : ℕ, (1 / 10 : ℝ) ^ n = 10 / 9 := by
  rw [tsum_geometric_of_lt_one] <;> norm_num

theorem tendsto_geom_sum_of_abs_lt_one (x : ℝ) (hx : |x| < 1) : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, x ^ i) Filter.atTop (nhds (1 / (1 - x))) := by simpa [one_div] using (hasSum_geometric_of_abs_lt_one hx).tendsto_sum_nat

theorem tendsto_sum_reciprocal_product : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2))) Filter.atTop (nhds 1) := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = 1 - 1 / ((n:ℝ)+1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp <;> ring
  simp_rw [h]
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat

theorem three_dvd_two_pow_sub_neg_one_pow (n : ℕ) : (3 : ℤ) ∣ 2 ^ n - (-1) ^ n := by simpa using sub_dvd_pow_sub_pow (2 : ℤ) (-1) n

theorem eleven_dvd_ten_pow_odd_add_one (n : ℕ) : (11 : ℤ) ∣ 10 ^ (2 * n + 1) + 1 := by simpa using Odd.add_dvd_pow_add_pow (10:ℤ) 1 (odd_two_mul_add_one n)

theorem sixty_four_dvd_nine_pow_sub_linear (n : ℕ) : (64 : ℤ) ∣ 9 ^ n - 8 * (n : ℤ) - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨9 * m + k, by push_cast; linear_combination 9 * hm⟩

theorem arithmetic_sequence_symmetric_terms (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n k : ℕ) : a n + a (n + 2 * k) = 2 * a (n + k) := by
  have key : ∀ j : ℕ, a (n + j) = a n + (j : ℝ) * d := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc, h, ih]
      push_cast
      ring
  rw [key (2 * k), key k]
  push_cast
  ring

theorem arithmetic_sequence_block_sum (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (m n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), a (m + i) = ((n : ℝ) + 1) * (a m + a (m + n)) := by
  have hc : ∀ k : ℕ, a (m + k) = a m + k * d := fun k => by
    induction k <;> simp [← add_assoc, h, *] <;> ring
  simp only [hc]
  induction n with
  | zero => simp <;> ring
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem geometric_sequence_block_sum_telescope (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (m n : ℕ) : (r - 1) * ∑ i ∈ Finset.range n, a (m + i) = a (m + n) - a m := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, ← add_assoc, h]
    ring

theorem geometric_sequence_symmetric_sq (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n k : ℕ) : a (n + k) ^ 2 = a n * a (n + 2 * k) := by
  have hp : ∀ m, a (n + m) = r ^ m * a n := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [← add_assoc, h, ih]; ring
  rw [hp, hp]
  ring

theorem geometric_sequence_abs_le_first (a : ℕ → ℝ) (r : ℝ) (hr : |r| ≤ 1) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : |a n| ≤ |a 0| := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [h n, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans ih

theorem six_dvd_triple_consecutive_product (n : ℤ) : (6 : ℤ) ∣ n * (n + 1) * (n + 2) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).1 (by
  push_cast
  generalize (n : ZMod 6) = x
  revert x
  decide)

theorem telescoping_sum_inv_gap_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 3)) = 3 / 2 - 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem fib_add_two_le_two_mul_fib_add_one (n : ℕ) : Nat.fib (n + 2) ≤ 2 * Nat.fib (n + 1) := by
  rw [Nat.fib_add_two]
  linarith [@Nat.fib_le_fib_succ n]

theorem two_mul_sum_range_id_le_sq (n : ℕ) : 2 * ∑ i ∈ Finset.range n, i ≤ n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ]; nlinarith

theorem two_pow_mul_factorial_le_factorial_two_mul (n : ℕ) : 2 ^ n * Nat.factorial n ≤ Nat.factorial (2 * n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by ring]
    simp only [Nat.factorial_succ, pow_succ]
    nlinarith [Nat.mul_le_mul_left (2*k+2) ih, Nat.zero_le (k*k*(2*k).factorial), Nat.zero_le (k*(2*k).factorial)]

theorem sum_sq_gap_two_telescope_int (n : ℕ) : ∑ i ∈ Finset.range n, (((i : ℤ) + 2) ^ 2 - (i : ℤ) ^ 2) = 2 * (n : ℤ) * ((n : ℤ) + 1) := by
  induction n <;> simp_all [Finset.sum_range_succ, -Finset.sum_sub_distrib] <;> ring

theorem sum_succ_mul_succ_add_two (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (i + 1) * (i + 2) = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ]; linarith

theorem two_mul_sum_mul_choose (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i * Nat.choose n i = n * 2 ^ n := by
  have h1 := Finset.sum_range_reflect (fun i => i * Nat.choose n i) (n+1)
  have h2 : ∑ j ∈ Finset.range (n+1), (n+1-1-j) * Nat.choose n (n+1-1-j)
      = ∑ j ∈ Finset.range (n+1), (n-j) * Nat.choose n j :=
    Finset.sum_congr rfl fun j hj => by
      rw [Nat.add_sub_cancel, Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  have h1' : ∑ j ∈ Finset.range (n+1), (n-j) * Nat.choose n j
      = ∑ i ∈ Finset.range (n+1), i * Nat.choose n i := by
    rw [← h2]
    exact h1
  have h3 : ∑ i ∈ Finset.range (n+1), (i * Nat.choose n i + (n-i) * Nat.choose n i)
      = ∑ i ∈ Finset.range (n+1), n * Nat.choose n i :=
    Finset.sum_congr rfl fun i hi => by
      have := Finset.mem_range.mp hi
      rw [← add_mul]
      congr 1
      omega
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Nat.sum_range_choose] at h3
  omega

theorem geom_sum_ten_nat (n : ℕ) : 9 * ∑ i ∈ Finset.range n, 10 ^ i + 1 = 10 ^ n := by simpa [mul_comm] using geom_sum_mul_add (9 : ℕ) n

theorem geom_sum_odd_powers_mul (x : ℝ) (n : ℕ) : (∑ i ∈ Finset.range n, x ^ (2 * i + 1)) * (1 - x ^ 2) = x - x ^ (2 * n + 1) := by
  induction n <;> simp [Finset.sum_range_succ, add_mul, *] <;> ring

theorem prod_pow_sq_eq (x : ℝ) (n : ℕ) : (∏ i ∈ Finset.range n, x ^ i) ^ 2 = x ^ (n * (n - 1)) := by
  rw [Finset.prod_pow_eq_pow_sum, ← pow_mul, Finset.sum_range_id_mul_two]

theorem prod_succ_mul_add_two (n : ℕ) : ∏ i ∈ Finset.range n, (i + 1) * (i + 2) = Nat.factorial n * Nat.factorial (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.prod_range_succ, ih, Nat.factorial_succ]
    ring

theorem sum_mod_two_range (n : ℕ) : ∑ i ∈ Finset.range n, i % 2 = n / 2 := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> omega

theorem sum_arith_nat_two_mul (a d n : ℕ) : 2 * ∑ i ∈ Finset.range n, (a + d * i) + d * n = n * (2 * a + d * n) := by
  induction n <;> simp [Finset.sum_range_succ] <;> nlinarith

theorem cauchy_sum_id_sq (n : ℕ) : (∑ i ∈ Finset.range n, (i : ℝ)) ^ 2 ≤ (n : ℝ) * ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 := by
  first
  | simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := fun i : ℕ => (i:ℝ))
  | simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1:ℝ)) (fun i : ℕ => (i:ℝ))

theorem tsum_nat_mul_geometric_half : ∑' n : ℕ, (n : ℝ) * (1 / 2 : ℝ) ^ n = 2 := by
  rw [tsum_coe_mul_geometric_of_norm_lt_one (r := (1/2:ℝ)) (by norm_num [Real.norm_eq_abs, abs_of_pos])]
  norm_num

theorem tsum_geometric_half_pow_two_mul : ∑' n : ℕ, (1 / 2 : ℝ) ^ (2 * n) = 4 / 3 := by
  simp only [pow_mul]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem three_dvd_fib_four_mul (n : ℕ) : 3 ∣ Nat.fib (4 * n) := Nat.fib_dvd 4 (4 * n) (dvd_mul_right 4 n)

theorem five_dvd_fib_five_mul (n : ℕ) : 5 ∣ Nat.fib (5 * n) := Nat.fib_dvd 5 (5 * n) (dvd_mul_right 5 n)

theorem recurrence_second_order_distinct_roots (a : ℕ → ℝ) (p q : ℝ) (h : ∀ n, a (n + 2) = (p + q) * a (n + 1) - p * q * a n) (n : ℕ) : (p - q) * a n = (a 1 - q * a 0) * p ^ n - (a 1 - p * a 0) * q ^ n := by
  have key : ∀ n : ℕ,
      ((p - q) * a n = (a 1 - q * a 0) * p ^ n - (a 1 - p * a 0) * q ^ n) ∧
      ((p - q) * a (n+1) = (a 1 - q * a 0) * p ^ (n+1) - (a 1 - p * a 0) * q ^ (n+1)) := by
    intro n
    induction n with
    | zero => constructor <;> ring
    | succ k ih => exact ⟨ih.2, by linear_combination (p + q) * ih.2 - p * q * ih.1 + (p - q) * h k⟩
  exact (key n).1

theorem recurrence_double_root_general (a : ℕ → ℝ) (p : ℝ) (h : ∀ n, a (n + 2) = 2 * p * a (n + 1) - p ^ 2 * a n) (n : ℕ) : p * a n = p ^ n * (p * a 0 + (n : ℝ) * (a 1 - p * a 0)) := by
  have key : ∀ n : ℕ, p * a n = p ^ n * (p * a 0 + n * (a 1 - p * a 0)) ∧
      p * a (n + 1) = p ^ (n + 1) * (p * a 0 + (n + 1) * (a 1 - p * a 0)) := by
    intro n
    induction n with
    | zero => constructor <;> simp <;> ring
    | succ k ih =>
      refine ⟨by push_cast; exact ih.2, ?_⟩
      rw [show p * a (k + 1 + 1) = 2 * p * (p * a (k + 1)) - p ^ 2 * (p * a k) by rw [h k]; ring, ih.2, ih.1]
      push_cast
      ring
  exact (key n).1

theorem recurrence_three_pow_sub_two_pow (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 3 ^ n) (n : ℕ) : a n = 3 ^ n - 2 ^ n := by
  induction n <;> simp [*] <;> ring

theorem recurrence_second_order_four_mul (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 2 * a (n + 1) + 3 * a n) (n : ℕ) : 4 * a n = 3 ^ n - (-1) ^ n := by
  have key : ∀ n : ℕ, 4 * a n = 3 ^ n - (-1) ^ n ∧ 4 * a (n+1) = 3 ^ (n+1) - (-1) ^ (n+1) := by
    intro n
    induction n with
    | zero => norm_num [h0, h1]
    | succ k ih =>
      exact ⟨ih.2, by rw [show k + 1 + 1 = k + 2 from rfl, h k]; linear_combination 2 * ih.2 + 3 * ih.1⟩
  exact (key n).1

theorem recurrence_double_add_two_pow (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 2 ^ n) (n : ℕ) : 2 * a n = n * 2 ^ n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, pow_succ]
    linarith

theorem recurrence_ratio_inv_succ (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = ((n : ℝ) + 1) / ((n : ℝ) + 2) * a n) (n : ℕ) : a n = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [h n, ih]; push_cast; field_simp <;> ring

theorem recurrence_add_succ_factorial (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n + 1) * Nat.factorial (n + 1)) (n : ℕ) : a n + 1 = Nat.factorial (n + 1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, Nat.factorial_succ (n+1)]
    nlinarith

theorem tendsto_affine_recurrence (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = a n / 2 + 1) : Filter.Tendsto a Filter.atTop (nhds 2) := by
  have h2 : ∀ n, a n = 2 + (a 0 - 2) * (1/2:ℝ)^n := fun n => by
    induction n with
    | zero => simp
    | succ k ih => rw [h k, ih, pow_succ]; ring
  have h4 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ) < 1)).const_mul (a 0 - 2)).const_add 2
  rw [mul_zero, add_zero] at h4
  exact h4.congr fun n => (h2 n).symm

theorem recurrence_newton_sqrt_two (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = (a n + 2 / a n) / 2) (n : ℕ) : 2 ≤ a (n + 1) ^ 2 := by
  have pos : ∀ n, 0 < a n := fun n => by
    induction n with
    | zero => simp [h0]
    | succ k ih => rw [h k]; positivity
  have hx := (pos n).ne'
  have : a n * (2 / a n) = 2 := by field_simp
  rw [h n]
  nlinarith [sq_nonneg (a n - 2 / a n)]

theorem three_dvd_cube_add_two_mul (n : ℤ) : (3 : ℤ) ∣ n ^ 3 + 2 * n := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rw [Int.dvd_iff_emod_eq_zero, Int.add_emod, pow_succ, pow_two, Int.mul_emod, Int.mul_emod n, Int.mul_emod 2]
  rcases h with h | h | h <;> simp [h]

theorem five_dvd_pow_five_sub_self (n : ℤ) : (5 : ℤ) ∣ n ^ 5 - n := (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 5 - n) 5).mp (by push_cast; generalize (n : ZMod 5) = x; revert x; decide)

theorem eight_dvd_nine_pow_sub_one (n : ℕ) : (8 : ℤ) ∣ 9 ^ n - 1 := by simpa using sub_dvd_pow_sub_pow (9:ℤ) 1 n

theorem sum_inv_sqrt_le_two_sqrt (n : ℕ) : ∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have ha : 0 < Real.sqrt ((k:ℝ)+1) := by positivity
    have ha2 : Real.sqrt ((k:ℝ)+1)^2 = (k:ℝ)+1 := Real.sq_sqrt (by positivity)
    have hb2 : Real.sqrt (k:ℝ)^2 = (k:ℝ) := Real.sq_sqrt (by positivity)
    push_cast
    have key : 1 / Real.sqrt ((k:ℝ)+1) ≤ 2 * Real.sqrt ((k:ℝ)+1) - 2 * Real.sqrt (k:ℝ) := by
      rw [div_le_iff₀ ha]
      nlinarith [sq_nonneg (Real.sqrt ((k:ℝ)+1) - Real.sqrt (k:ℝ))]
    linarith

theorem arithmetic_sequence_monotone (a : ℕ → ℝ) (d : ℝ) (hd : 0 ≤ d) (h : ∀ n, a (n + 1) = a n + d) : Monotone a := monotone_nat_of_le_succ fun n => by linarith [h n]

theorem tsum_geometric_sequence (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ n, a (n + 1) = r * a n) : ∑' n : ℕ, a n = a 0 / (1 - r) := by
  have ha : ∀ n, a n = a 0 * r ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [h n, ih, pow_succ]; ring
  rw [tsum_congr ha, tsum_mul_left, tsum_geometric_of_abs_lt_one hr, div_eq_mul_inv]

theorem sum_succ_mul_three_pow (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i + 1) * 3 ^ i + 3 ^ n = 2 * n * 3 ^ n + 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; nlinarith

theorem alternating_sum_range_two_mul_add_one (n : ℕ) : ∑ i ∈ Finset.range (2 * n + 1), ((-1 : ℤ) ^ i * (i : ℤ)) = (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [pow_succ, pow_mul] <;> ring

theorem geom_sum_mono (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ ∑ i ∈ Finset.range n, y ^ i := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ hx hxy i

theorem sum_fib_three_mul_add_two (n : ℕ) : 2 * ∑ i ∈ Finset.range n, Nat.fib (3 * i + 2) + 1 = Nat.fib (3 * n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, show 3*(k+1)+1 = 3*k+2+2 by ring, Nat.fib_add_two (n := 3*k+2),
      show 3*k+2+1 = 3*k+1+2 by ring, Nat.fib_add_two (n := 3*k+1), show 3*k+1+1 = 3*k+2 by ring]
    omega

theorem fib_add_six_eq (n : ℕ) : Nat.fib (n + 6) = 8 * Nat.fib (n + 1) + 5 * Nat.fib n := by
  simp only [Nat.fib_add_two]; ring

theorem recurrence_pell_ge_index (a : ℕ → ℕ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 2 * a (n + 1) + a n) (n : ℕ) : n ≤ a n := by
  have key : ∀ n, n ≤ a n ∧ n + 1 ≤ a (n + 1) := fun n => by
    induction n with
    | zero => simp [h1]
    | succ n ih =>
      have : a (n + 1 + 1) = 2 * a (n + 1) + a n := h n
      exact ⟨ih.2, by omega⟩
  exact (key n).1

theorem recurrence_add_geometric (a : ℕ → ℝ) (r : ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + r ^ n) (n : ℕ) : (r - 1) * a n = r ^ n - 1 := by
  induction n <;> simp [*, mul_add] <;> ring

theorem recurrence_add_half_pow (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (1 / 2 : ℝ) ^ (n + 1)) (n : ℕ) : a n = 1 - (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih]
    ring

theorem recurrence_double_mul_factorial (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * (n + 1) * a n) (n : ℕ) : a n = 2 ^ n * Nat.factorial n := by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [h, ih, Nat.factorial_succ]; ring

theorem recurrence_weighted_mean_invariant (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = (a (n + 1) + a n) / 2) (n : ℕ) : 2 * a (n + 1) + a n = 2 * a 1 + a 0 := by
  induction n with
  | zero => simp
  | succ n ih => linarith [(h n : a (n+1+1) = _)]

theorem tendsto_arithmetic_sequence_atTop (a : ℕ → ℝ) (d : ℝ) (hd : 0 < d) (h : ∀ n, a (n + 1) = a n + d) : Filter.Tendsto a Filter.atTop Filter.atTop := by
  have h1 : ∀ n : ℕ, a n = a 0 + (n : ℝ) * d := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [h n, ih]
      push_cast
      ring
  rw [funext h1]
  exact Filter.tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hd)

theorem tendsto_geometric_sequence_atTop (a : ℕ → ℝ) (r : ℝ) (hr : 1 < r) (h0 : 0 < a 0) (h : ∀ n, a (n + 1) = r * a n) : Filter.Tendsto a Filter.atTop Filter.atTop := by
  have : a = fun n => a 0 * r ^ n := funext fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [h, ih]; ring
  rw [this]
  exact (tendsto_pow_atTop_atTop_of_one_lt hr).const_mul_atTop h0

theorem sum_two_mul_range_add (n : ℕ) : ∑ i ∈ Finset.range n, 2 * i + n = n ^ 2 := by
  induction n <;> simp [Finset.sum_range_succ] <;> nlinarith

theorem sum_five_mul_add_two (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (5 * i + 2) + n = 5 * n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ]; nlinarith

theorem tendsto_telescoping_inv_sub_inv : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2))) Filter.atTop (nhds 1) := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) = 1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  simp only [h]
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1 : ℝ)

theorem tsum_geometric_sq_pow (x : ℝ) (hx : |x| < 1) : ∑' n : ℕ, x ^ (2 * n) = 1 / (1 - x ^ 2) := by
  simp_rw [pow_mul]
  rw [tsum_geometric_of_lt_one (sq_nonneg x) (by nlinarith [sq_abs x, abs_nonneg x]), one_div]

theorem sum_choose_add_three_three (n : ℕ) : ∑ i ∈ Finset.range n, Nat.choose (i + 3) 3 = Nat.choose (n + 3) 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    exact ((Nat.choose_succ_succ (n+3) 3).trans (add_comm _ _)).symm

theorem partial_sums_monotone (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) : Monotone (fun n : ℕ => ∑ i ∈ Finset.range n, f i) := monotone_nat_of_le_succ fun n => by simp [Finset.sum_range_succ, hf]

theorem geom_sum_neg_mul_one_add (x : ℝ) (n : ℕ) : (∑ i ∈ Finset.range n, (-x) ^ i) * (1 + x) = 1 - (-x) ^ n := by linear_combination -geom_sum_mul (-x) n

theorem recurrence_harmonic_sum (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 1 / ((n : ℝ) + 1)) (n : ℕ) : a n = ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) := by
  induction n <;> simp [*, Finset.sum_range_succ]

theorem recurrence_third_order_two_pow_sub_one (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h2 : a 2 = 3) (h : ∀ n, a (n + 3) = 6 * a (n + 2) - 11 * a (n + 1) + 6 * a n) (n : ℕ) : a n = 2 ^ n - 1 := by
  have key : ∀ n, a n = 2 ^ n - 1 ∧ a (n+1) = 2 ^ (n+1) - 1 ∧ a (n+2) = 2 ^ (n+2) - 1 := by
    intro n
    induction n with
    | zero => norm_num [h0, h1, h2]
    | succ k ih =>
      exact ⟨ih.2.1, ih.2.2, by
        rw [show k + 1 + 2 = k + 3 from rfl, h, ih.1, ih.2.1, ih.2.2]; ring⟩
  exact (key n).1

theorem sum_triple_succ_product_closed_form (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i + 1) * (i + 2) * (i + 3) = n * (n + 1) * (n + 2) * (n + 3) := by
  induction n <;> simp_all [Finset.sum_range_succ, mul_add]
  ring

theorem geom_sum_half_two_mul (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i = 2 * (1 - (1 / 2 : ℝ) ^ n) := by
  rw [geom_sum_eq (by norm_num)]
  ring

theorem geom_sum_seven_nat (n : ℕ) : 6 * ∑ i ∈ Finset.range n, 7 ^ i + 1 = 7 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem fib_add_three_add_fib_eq (n : ℕ) : Nat.fib (n + 3) + Nat.fib n = 2 * Nat.fib (n + 2) := by rw [Nat.fib_add_two, Nat.fib_add_two]; omega

theorem recurrence_add_odd_shift_sq (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n + 2 * n + 3) (n : ℕ) : a n = (n + 1) ^ 2 := by
  induction n <;> simp [*] <;> ring

theorem recurrence_triple_sub_two_real (a : ℕ → ℝ) (h0 : a 0 = 2) (h : ∀ n, a (n + 1) = 3 * a n - 2) (n : ℕ) : a n = 3 ^ n + 1 := by
  induction n <;> norm_num [*, pow_succ] <;> ring

theorem recurrence_half_affine_closed_form (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = a n / 2 + 1) (n : ℕ) : a n = 2 + (a 0 - 2) / 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h, ih, pow_succ]
    ring

theorem recurrence_square_general (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = a n ^ 2) (n : ℕ) : a n = a 0 ^ (2 ^ n) := by
  induction n <;> simp [*, pow_succ, pow_mul]

theorem cube_le_three_mul_sum_sq (n : ℕ) : n ^ 3 ≤ 3 * ∑ i ∈ Finset.range (n + 1), i ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    generalize (∑ i ∈ Finset.range (k + 1), i ^ 2) = S at ih ⊢
    nlinarith

theorem sum_range_reflect_sub_nat (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), (n - i) = n * (n + 1) := by
  rw [show ∑ i ∈ Finset.range (n+1), (n - i) = ∑ i ∈ Finset.range (n+1), i from Finset.sum_range_reflect (fun i => i) (n+1), mul_comm, Finset.sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]

theorem double_sum_mul_range_real (n : ℕ) : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (i : ℝ) * (j : ℝ) = ((n : ℝ) * ((n : ℝ) - 1) / 2) ^ 2 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, (i : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    intro m
    induction m <;> simp [Finset.sum_range_succ, *] <;> ring
  rw [← Finset.sum_mul_sum, h n]
  ring

theorem sum_inner_range_id_eq_choose_three (n : ℕ) : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (i + 1), j = Nat.choose (n + 1) 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_id, ← Nat.choose_two_right, add_comm]
    exact (Nat.choose_succ_succ _ _).symm

theorem seven_dvd_three_pow_add_two_pow (n : ℕ) : (7 : ℤ) ∣ 3 ^ (2 * n + 1) + 2 ^ (n + 2) := by
  rw [pow_succ, pow_mul]
  have := ((sub_dvd_pow_sub_pow (9:ℤ) 2 n).mul_left 3).add (dvd_mul_right 7 (2^n))
  convert this using 1 <;> ring

theorem one_thirty_three_dvd_eleven_pow_add_twelve_pow (n : ℕ) : (133 : ℤ) ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨11*k + 12^(2*n+1), by linear_combination 11*hk⟩

theorem fifteen_dvd_sixteen_pow_sub_one (n : ℕ) : (15 : ℤ) ∣ 16 ^ n - 1 := by simpa using sub_dvd_pow_sub_pow (16 : ℤ) 1 n

theorem three_dvd_seven_pow_add_two (n : ℕ) : (3 : ℤ) ∣ 7 ^ n + 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    omega

theorem prod_one_add_inv_gap_two (n : ℕ) : ∏ i ∈ Finset.range n, (1 + 1 / (((i : ℝ) + 1) * ((i : ℝ) + 3))) = 2 * ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp
    ring

theorem recurrence_sqrt_two_monotone (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = Real.sqrt (2 + a n)) (n : ℕ) : a n ≤ a (n + 1) := by
  induction n with
  | zero => rw [h, h0]; exact Real.sqrt_nonneg _
  | succ n ih => rw [h n, h (n+1)]; exact Real.sqrt_le_sqrt (by linarith)

theorem recurrence_sum_of_previous (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = ∑ i ∈ Finset.range (n + 1), a i) (n : ℕ) : a (n + 1) = 2 ^ n := by
  induction n with
  | zero => rw [h]; simp [h0]
  | succ n ih => rw [h, Finset.sum_range_succ, ← h, ih]; ring

theorem recurrence_period_six (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = a (n + 1) - a n) (n : ℕ) : a (n + 6) = a n := by linarith [h n, h (n+1), h (n+3), h (n+4)]

theorem recurrence_add_sq_real (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n : ℝ) ^ 2) (n : ℕ) : 6 * a n = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h]
    push_cast
    linear_combination ih

theorem recurrence_factorial_affine (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = (n + 1) * a n + n) (n : ℕ) : a n + 1 = Nat.factorial n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, Nat.factorial_succ, ← ih]
    ring

theorem recurrence_ratio_succ_succ (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = ((n : ℝ) + 2) / ((n : ℝ) + 1) * a n) (n : ℕ) : a n = (n : ℝ) + 1 := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih, div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero n)]
    push_cast
    ring

theorem recurrence_fibonacci_partial_sum (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = a (n + 1) + a n) (n : ℕ) : ∑ i ∈ Finset.range n, a i = a (n + 1) - a 1 := by
  induction n with
  | zero => simp
  | succ k ih => linarith [Finset.sum_range_succ a k, h k]

theorem golden_ratio_pow_fib (n : ℕ) : ((1 + Real.sqrt 5) / 2) ^ (n + 1) = (Nat.fib (n + 1) : ℝ) * ((1 + Real.sqrt 5) / 2) + (Nat.fib n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.fib_add_two]; push_cast
    linear_combination (Nat.fib (n+1) : ℝ) / 4 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)

theorem sum_sq_mul_two_pow_int (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℤ) ^ 2 * 2 ^ i = ((n : ℤ) ^ 2 - 4 * (n : ℤ) + 6) * 2 ^ n - 6 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_Ico_id_two_mul_real (m n : ℕ) (h : m ≤ n) : 2 * ∑ i ∈ Finset.Ico m n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) - (m : ℝ) * ((m : ℝ) - 1) := by
  induction n, h using Nat.le_induction <;> simp_all [Finset.sum_Ico_succ_top, mul_add] <;> ring

theorem sum_Icc_mul_succ_closed_form (n : ℕ) : 3 * ∑ i ∈ Finset.Icc 1 n, i * (i + 1) = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

theorem sum_Icc_inv_mul_succ (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / ((i : ℝ) * ((i : ℝ) + 1)) = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    field_simp
    ring

theorem one_add_sum_le_prod_one_add (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) : 1 + ∑ i ∈ Finset.range n, f i ≤ ∏ i ∈ Finset.range n, (1 + f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    nlinarith [mul_nonneg (sub_nonneg.2 ih) (hf n), mul_nonneg (Finset.sum_nonneg (s := Finset.range n) fun i _ => hf i) (hf n)]

theorem geom_sum_two_mul_split (x : ℝ) (n : ℕ) : ∑ i ∈ Finset.range (2 * n), x ^ i = (1 + x) * ∑ i ∈ Finset.range n, x ^ (2 * i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    simp only [Finset.sum_range_succ, ih]
    ring

theorem alternating_sum_succ_range_two_mul (n : ℕ) : ∑ i ∈ Finset.range (2 * n), ((-1 : ℤ) ^ i * ((i : ℤ) + 1)) = -(n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [pow_succ, pow_mul] <;> ring

theorem tendsto_prod_one_sub_inv_add_two : Filter.Tendsto (fun n : ℕ => ∏ i ∈ Finset.range n, (1 - 1 / ((i : ℝ) + 2))) Filter.atTop (nhds 0) := by
  have h : ∀ n : ℕ, ∏ i ∈ Finset.range n, (1 - 1 / ((i : ℝ) + 2)) = 1 / ((n:ℝ)+1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih]
      push_cast
      field_simp <;> ring
  simpa only [h] using tendsto_one_div_add_atTop_nhds_zero_nat

theorem summable_geometric_recurrence (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ n, a (n + 1) = r * a n) : Summable a := by
  rw [funext fun n => show a n = a 0 * r ^ n by induction n with | zero => simp | succ n ih => rw [h, ih]; ring]
  exact (summable_geometric_of_abs_lt_one hr).mul_left (a 0)

theorem one_add_mul_add_choose_le_one_add_pow (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : 1 + (n : ℝ) * x + ((n : ℝ) * ((n : ℝ) - 1) / 2) * x ^ 2 ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : (0:ℝ) ≤ (k:ℝ)*((k:ℝ)-1) := by
      rcases k with _ | m
      · simp
      · push_cast; ring_nf; positivity
    push_cast
    nlinarith [mul_nonneg h1 (pow_nonneg hx 3), mul_le_mul_of_nonneg_left ih (by linarith : (0:ℝ) ≤ 1 + x), pow_succ (1+x) k]

theorem arithmetic_sequence_even_subsequence (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : a (2 * (n + 1)) = a (2 * n) + 2 * d := by
  show a (2 * n + 1 + 1) = _
  rw [h, h]
  ring

theorem arithmetic_sequence_injective (a : ℕ → ℝ) (d : ℝ) (hd : d ≠ 0) (h : ∀ n, a (n + 1) = a n + d) : Function.Injective a := by
  have hf : ∀ n : ℕ, a n = a 0 + n * d := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [h, ih]; push_cast; ring
  intro m n hmn
  rw [hf m, hf n] at hmn
  exact_mod_cast mul_right_cancel₀ hd (add_left_cancel hmn)

theorem geometric_sequence_double_length_sum (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : ∑ i ∈ Finset.range (2 * n), a i = (1 + r ^ n) * ∑ i ∈ Finset.range n, a i := by
  have ha : ∀ k x, a (k + x) = r^k * a x := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih => rw [add_right_comm, h, ih]; ring
  rw [two_mul, Finset.sum_range_add]
  simp only [ha, ← Finset.mul_sum]
  ring

theorem recurrence_second_order_unique (p q : ℝ) (a b : ℕ → ℝ) (ha : ∀ n, a (n + 2) = p * a (n + 1) + q * a n) (hb : ∀ n, b (n + 2) = p * b (n + 1) + q * b n) (h0 : a 0 = b 0) (h1 : a 1 = b 1) (n : ℕ) : a n = b n := by
  induction n using Nat.twoStepInduction <;> simp_all

theorem recurrence_add_succ_cube (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n + 1) ^ 3) (n : ℕ) : 4 * a n = n ^ 2 * (n + 1) ^ 2 := by
  induction n with
  | zero => simp [h0]
  | succ k ih => rw [h]; nlinarith

theorem recurrence_one_add_inv_fib_ratio (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 1 + 1 / a n) (n : ℕ) : a n = (Nat.fib (n + 2) : ℝ) / (Nat.fib (n + 1) : ℝ) := by
  induction n with
  | zero =>
    rw [h0]
    norm_num
  | succ n ih =>
    have hp1 : (0:ℝ) < Nat.fib (n+1) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
    have hp2 : (0:ℝ) < Nat.fib (n+2) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
    have hfib : (Nat.fib (n+3) : ℝ) = Nat.fib (n+1) + Nat.fib (n+2) := by
      exact_mod_cast Nat.fib_add_two (n := n+1)
    rw [h n, ih]
    show 1 + 1 / ((Nat.fib (n+2) : ℝ) / Nat.fib (n+1)) = Nat.fib (n+3) / Nat.fib (n+2)
    rw [hfib]
    field_simp
    try ring

theorem recurrence_div_succ_factorial (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = a n / ((n : ℝ) + 1)) (n : ℕ) : a n * (Nat.factorial n : ℝ) = a 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [h, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, ← ih]
    field_simp

theorem recurrence_sum_increments (a b : ℕ → ℝ) (h : ∀ n, a (n + 1) = a n + b n) (n : ℕ) : a n = a 0 + ∑ i ∈ Finset.range n, b i := by
  induction n <;> simp [*, Finset.sum_range_succ] <;> ring

theorem recurrence_prod_multipliers (a c : ℕ → ℝ) (h : ∀ n, a (n + 1) = c n * a n) (n : ℕ) : a n = a 0 * ∏ i ∈ Finset.range n, c i := by
  induction n <;> simp [*, Finset.prod_range_succ] <;> ring

theorem geometric_sequence_even_subsequence (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : a (2 * (n + 1)) = r ^ 2 * a (2 * n) := by
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, h, h]
  ring

theorem sum_range_two_mul_div_two_add (n : ℕ) : ∑ i ∈ Finset.range (2 * n), i / 2 + n = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, add_sq]
    omega

theorem tsum_succ_mul_geometric_half : ∑' n : ℕ, ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n = 4 := by
  convert ((hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num : ‖(1/2:ℝ)‖ < 1)).add (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))).tsum_eq using 1
  · congr 1; funext n; ring
  · norm_num

theorem tsum_geometric_neg_argument (x : ℝ) (hx : |x| < 1) : ∑' n : ℕ, (-x) ^ n = 1 / (1 + x) := by
  rw [tsum_geometric_of_abs_lt_one (by rwa [abs_neg] : |-x| < 1), sub_neg_eq_add, one_div]

theorem sum_choose_mul_neg_two_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (-2 : ℤ) ^ i * (Nat.choose n i : ℤ) = (-1) ^ n := by
  rw [← (by norm_num : (-2 : ℤ) + 1 = -1), add_pow]
  simp

end FiniteSums
