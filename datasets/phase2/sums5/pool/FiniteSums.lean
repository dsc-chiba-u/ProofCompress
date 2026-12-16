import Mathlib

namespace FiniteSums

theorem sum_range_id_mul_two (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_first_odd_numbers_eq_sq (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem sum_squares_closed_form (n : ℕ) : 6 * ∑ i ∈ Finset.range (n + 1), i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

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
    have h2 : 2 * (∑ i ∈ Finset.range (n + 1), i) * (n + 1) = n * (n + 1) * (n + 1) := by
      rw [h n]
    nlinarith [h2]

theorem geom_sum_real_closed_form (x : ℝ) (hx : x ≠ 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i = (x ^ n - 1) / (x - 1) := by
  exact geom_sum_eq hx n

theorem geom_sum_two_nat (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem geom_sum_three_nat (n : ℕ) : ∑ i ∈ Finset.range n, 2 * 3 ^ i + 1 = 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem telescoping_sum_reciprocal_product (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem telescoping_sum_reciprocal_triple_product (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2) * ((i : ℝ) + 3)) = (n : ℝ) * ((n : ℝ) + 3) / (4 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n : ℝ) + 3 ≠ 0 := by positivity
    push_cast
    have h4 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    have h5 : (n : ℝ) + 1 + 2 ≠ 0 := by positivity
    have h6 : (n : ℝ) + 1 + 3 ≠ 0 := by positivity
    field_simp
    ring

theorem sum_mul_factorial_add_one (n : ℕ) : ∑ i ∈ Finset.range n, i * Nat.factorial i + 1 = Nat.factorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ, Nat.succ_mul]
    linarith

theorem sum_fib_sq_eq_mul (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (i + 1) ^ 2 = Nat.fib n * Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : Nat.fib (n+2) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
    rw [show n + 1 + 1 = n + 2 from rfl, h]
    ring

theorem sum_fib_odd_index (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (2 * i + 1) = Nat.fib (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : 2 * (n + 1) = 2 * n + 2 := by ring
    rw [h, Nat.fib_add_two]

theorem sum_fib_even_index_add_one (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (2 * i + 2) + 1 = Nat.fib (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h : Nat.fib (2*n+1+2) = Nat.fib (2*n+1) + Nat.fib (2*n+1+1) := Nat.fib_add_two
    have e1 : 2*n+1+1 = 2*n+2 := by ring
    have e2 : 2*(n+1)+1 = 2*n+1+2 := by ring
    have e3 : 2*(n+1)+2 = 2*n+4 := by ring
    rw [e1] at h
    rw [e2]
    have e4 : 2 * n + 2 = 2 * n + 2 := rfl
    omega

theorem arithmetic_progression_sum (a d : ℝ) (n : ℕ) : ∑ i ∈ Finset.range n, (a + d * (i : ℝ)) = (n : ℝ) * a + d * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem geom_sum_mul_one_sub (a r : ℝ) (n : ℕ) : (∑ i ∈ Finset.range n, a * r ^ i) * (1 - r) = a * (1 - r ^ n) := by
  rw [← Finset.mul_sum, mul_assoc]
  first
    | rw [geom_sum_mul_neg]
    | (have h := geom_sum_mul r n
       have : (∑ i ∈ Finset.range n, r ^ i) * (1 - r) = 1 - r ^ n := by linarith
       rw [this])

theorem tsum_geometric_mul_const (a r : ℝ) (hr : |r| < 1) : ∑' n : ℕ, a * r ^ n = a / (1 - r) := by
  rw [tsum_mul_left, tsum_geometric_of_abs_lt_one hr, div_eq_mul_inv]

theorem geom_sum_le_inv_one_sub (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ 1 / (1 - x) := by
  have hx : x ≠ 1 := ne_of_lt h1
  have h2 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have h3 : 1 - x ≠ 0 := by
    intro h
    apply hx
    linarith
  have hpos : 0 < 1 - x := by linarith
  rw [geom_sum_eq hx]
  have e : (x ^ n - 1) / (x - 1) = (1 - x ^ n) / (1 - x) := by
    rw [div_eq_div_iff h2 h3]
    ring
  rw [e]
  apply div_le_div_of_nonneg_right _ hpos.le
  linarith [pow_nonneg h0 n]

theorem recurrence_geometric_closed_form (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : a n = a 0 * r ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [h k, ih]
    ring

theorem recurrence_arithmetic_closed_form (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : a n = a 0 + (n : ℝ) * d := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [h k, ih]
    push_cast
    ring

theorem recurrence_affine_closed_form (a : ℕ → ℝ) (r c : ℝ) (hr : r ≠ 1) (h : ∀ n, a (n + 1) = r * a n + c) (n : ℕ) : a n = r ^ n * (a 0 - c / (1 - r)) + c / (1 - r) := by
  have hd : (1 - r) ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n, ih]
    field_simp
    ring

theorem recurrence_second_order_two_pow_add_three_pow (a : ℕ → ℝ) (h0 : a 0 = 2) (h1 : a 1 = 5) (h : ∀ n, a (n + 2) = 5 * a (n + 1) - 6 * a n) (n : ℕ) : a n = 2 ^ n + 3 ^ n := by
  have key : ∀ n, a n = 2 ^ n + 3 ^ n ∧ a (n+1) = 2 ^ (n+1) + 3 ^ (n+1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have h2 := h k
      rw [show k + 1 + 1 = k + 2 from rfl, h2, ih.1, ih.2]
      ring
  exact (key n).1

theorem recurrence_double_add_one (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 1) (n : ℕ) : a n + 1 = 2 ^ n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, pow_succ]
    omega

theorem recurrence_add_odd_eq_sq (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 2 * n + 1) (n : ℕ) : a n = n ^ 2 := by
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, ih]
    ring

theorem recurrence_factorial (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = (n + 1) * a n) (n : ℕ) : a n = Nat.factorial n := by
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, ih, Nat.factorial_succ]

theorem recurrence_fibonacci_eq_fib (a : ℕ → ℕ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) (n : ℕ) : a n = Nat.fib n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [h0]
    | 1, _ => simp [h1]
    | k + 2, ih =>
      have h2 := ih k (by omega)
      have h3 := ih (k + 1) (by omega)
      rw [h k, h2, h3, Nat.fib_add_two]
      omega

theorem recurrence_harmonic_like (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n / (1 + a n)) (n : ℕ) : a n = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    have hn : (n:ℝ) + 1 ≠ 0 := by positivity
    have hn2 : (n:ℝ) + 1 + 1 ≠ 0 := by positivity
    push_cast
    field_simp

theorem recurrence_sqrt_two_bounded (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = Real.sqrt (2 + a n)) (n : ℕ) : a n < 2 := by
  induction n with
  | zero => rw [h0]; norm_num
  | succ k ih =>
    rw [h k]
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith

theorem fib_cassini_int (n : ℕ) : ((Nat.fib (n + 1) : ℤ)) ^ 2 - (Nat.fib (n + 2) : ℤ) * (Nat.fib n : ℤ) = (-1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : (Nat.fib (n+2) : ℤ) = (Nat.fib n : ℤ) + (Nat.fib (n+1) : ℤ) := by
      rw [Nat.fib_add_two]; push_cast; ring
    have h3 : (Nat.fib (n+3) : ℤ) = (Nat.fib (n+1) : ℤ) + (Nat.fib (n+2) : ℤ) := by
      rw [show n + 3 = (n+1) + 2 from rfl, Nat.fib_add_two]; push_cast; ring
    show ((Nat.fib (n+2) : ℤ))^2 - (Nat.fib (n+3) : ℤ) * (Nat.fib (n+1) : ℤ) = (-1)^(n+1)
    rw [h3, h2, pow_succ]
    rw [h2] at ih
    linear_combination (-1) * ih

theorem sum_range_id_eq_choose_two (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i = Nat.choose (n + 1) 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : Nat.choose (n+2) 2 = Nat.choose (n+1) 1 + Nat.choose (n+1) 2 :=
      Nat.choose_succ_succ (n+1) 1
    have h1 : Nat.choose (n+1) 1 = n+1 := by simp
    show _ = Nat.choose (n+2) 2
    omega

theorem sum_mul_succ_closed_form (n : ℕ) : 3 * ∑ i ∈ Finset.range (n + 1), i * (i + 1) = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_succ_mul_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) * 2 ^ i + 2 ^ n = n * 2 ^ n + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith [ih]

theorem sum_sqrt_telescoping (n : ℕ) : ∑ i ∈ Finset.range n, (Real.sqrt ((i : ℝ) + 1) - Real.sqrt (i : ℝ)) = Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_inv_sq_le_two_sub_inv (n : ℕ) (hn : 1 ≤ n) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num
  | succ n hn ih =>
    have hpos : (0:ℝ) < (n:ℝ) := by
      exact_mod_cast hn
    rw [Finset.sum_range_succ]
    push_cast
    have h : 1/(n:ℝ) - 1/((n:ℝ)+1) - 1/((n:ℝ)+1)^2 = 1/((n:ℝ)*((n:ℝ)+1)^2) := by
      field_simp
      ring
    have h2 : 0 ≤ 1/((n:ℝ)*((n:ℝ)+1)^2) := by positivity
    linarith

theorem sum_half_pow_succ (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem alternating_sum_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), ((-1 : ℤ) ^ i) = 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : 2 * (k+1) = 2*k + 1 + 1 := by ring
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h2 : ((-1 : ℤ) ^ (2*k)) = 1 := by
      rw [pow_mul]; simp
    rw [pow_succ, h2]
    simp

theorem alternating_sum_odd_numbers (n : ℕ) : ∑ i ∈ Finset.range n, ((-1 : ℤ) ^ i * (2 * (i : ℤ) + 1)) = (-1) ^ (n + 1) * (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_first_even_numbers (n : ℕ) : ∑ i ∈ Finset.range n, 2 * (i + 1) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem sum_difference_of_squares (n : ℕ) : ∑ i ∈ Finset.range n, (((i : ℤ) + 1) ^ 2 - (i : ℤ) ^ 2) = (n : ℤ) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem prod_one_add_inv_succ (n : ℕ) : ∏ i ∈ Finset.range n, (1 + 1 / ((i : ℝ) + 1)) = (n : ℝ) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have h : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp <;> ring

theorem prod_one_sub_inv_add_two (n : ℕ) : ∏ i ∈ Finset.range n, (1 - 1 / ((i : ℝ) + 2)) = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have h0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (n:ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n:ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n:ℝ) + 1 + 1 ≠ 0 := by positivity
    push_cast
    field_simp <;> ring

theorem sum_odd_squares_closed_form (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * i + 1) ^ 2 + n = 4 * n ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem sum_fourth_powers_rat (n : ℕ) : ∑ i ∈ Finset.range (n + 1), ((i : ℚ) ^ 4) = (n : ℚ) * ((n : ℚ) + 1) * (2 * (n : ℚ) + 1) * (3 * (n : ℚ) ^ 2 + 3 * (n : ℚ) - 1) / 30 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_mul_geometric_closed_form (x : ℝ) (hx : x ≠ 1) (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) * x ^ i = (x - (n : ℝ) * x ^ n + ((n : ℝ) - 1) * x ^ (n + 1)) / (1 - x) ^ 2 := by
  have h : (1 - x) ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  induction n with
  | zero =>
    rw [Finset.sum_range_zero]
    push_cast
    ring
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem arithmetic_sequence_middle_term_mean (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : a (n + 1) = (a n + a (n + 2)) / 2 := by
  have h1 := h n
  have h2 : a (n+2) = a (n+1) + d := h (n+1)
  linarith

theorem geometric_sequence_middle_term_sq (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : a n * a (n + 2) = a (n + 1) ^ 2 := by
  have h2 : a (n+2) = r * a (n+1) := h (n+1)
  rw [h2, h n]
  ring

theorem geometric_sequence_partial_sum_telescope (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : (r - 1) * ∑ i ∈ Finset.range n, a i = a n - a 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, h n]
    ring

theorem sum_cubes_four_mul (n : ℕ) : 4 * ∑ i ∈ Finset.range (n + 1), i ^ 3 = n ^ 2 * (n + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_odd_cubes_add_sq (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) ^ 3 + n ^ 2 = 2 * n ^ 4 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem sum_even_squares_closed_form (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * (i + 1)) ^ 2 = 2 * n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem sum_triple_product_closed_form (n : ℕ) : 4 * ∑ i ∈ Finset.range (n + 1), i * (i + 1) * (i + 2) = n * (n + 1) * (n + 2) * (n + 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_cube_telescope_nat (n : ℕ) : ∑ i ∈ Finset.range n, (3 * i ^ 2 + 3 * i + 1) = n ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem sum_range_two_mul_add_one (n : ℕ) : ∑ i ∈ Finset.range (2 * n + 1), i = n * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by ring
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

theorem sum_arith_three_mul_add_one (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (3 * i + 1) + n = 3 * n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem sum_fib_add_two (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (i + 2) + 2 = Nat.fib (n + 3) := by
  induction n with
  | zero => simp [Nat.fib_add_two]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h2 : Nat.fib (n+4) = Nat.fib (n+2) + Nat.fib (n+3) := Nat.fib_add_two
    show _ = Nat.fib (n+4)
    omega

theorem geom_sum_five_nat (n : ℕ) : 4 * ∑ i ∈ Finset.range n, 5 ^ i + 1 = 5 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem geom_sum_four_nat (n : ℕ) : 3 * ∑ i ∈ Finset.range n, 4 ^ i + 1 = 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    generalize (∑ i ∈ Finset.range n, 4 ^ i) = S at *
    generalize (4 : ℕ) ^ n = x at *
    omega

theorem geom_sum_one_third_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 3 : ℝ) ^ i = 3 / 2 * (1 - (1 / 3 : ℝ) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem geom_sum_even_powers_mul (x : ℝ) (n : ℕ) : (∑ i ∈ Finset.range n, x ^ (2 * i)) * (1 - x ^ 2) = 1 - x ^ (2 * n) := by
  have h := geom_sum_mul_neg (x ^ 2) n
  have e : ∀ i, x ^ (2 * i) = (x ^ 2) ^ i := fun i => pow_mul x 2 i
  simp only [e]
  exact h

theorem alternating_sum_odd_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n + 1), ((-1 : ℤ) ^ i) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 := by ring
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h2 : ((-1 : ℤ) ^ (2 * n)) = 1 := by
      rw [pow_mul]; simp
    have h3 : ((-1 : ℤ) ^ (2 * n + 1)) = -1 := by
      rw [pow_succ, h2]; norm_num
    have h4 : ((-1 : ℤ) ^ (2 * n + 1 + 1)) = 1 := by
      rw [pow_succ, h3]; norm_num
    rw [h3, h4]
    norm_num

theorem geom_sum_half_lt_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i < 2 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h n]
  have : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  linarith

theorem tendsto_geom_sum_half : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i) Filter.atTop (nhds 2) := by
  exact hasSum_geometric_two.tendsto_sum_nat

theorem tsum_geometric_one_third : ∑' n : ℕ, (1 / 3 : ℝ) ^ n = 3 / 2 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem tsum_geometric_shift (x : ℝ) (hx : |x| < 1) : ∑' n : ℕ, x ^ (n + 1) = x / (1 - x) := by
  have h : ∀ n : ℕ, x ^ (n + 1) = x ^ n * x := fun n => pow_succ x n
  simp_rw [h]
  rw [tsum_mul_right, tsum_geometric_of_abs_lt_one hx]
  rw [div_eq_inv_mul]

theorem six_dvd_seven_pow_sub_one (n : ℕ) : (6 : ℤ) ∣ 7 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨7 * k + 1, by rw [pow_succ]; linarith⟩

theorem nine_dvd_four_pow_add_fifteen_mul_sub_one (n : ℕ) : (9 : ℤ) ∣ 4 ^ n + 15 * (n : ℤ) - 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨4 * k - 5 * n + 2, ?_⟩
    push_cast
    rw [pow_succ]
    linarith

theorem recurrence_add_index (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + n) (n : ℕ) : 2 * a n + n = n ^ 2 := by
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k]
    nlinarith [ih]

theorem recurrence_second_order_arithmetic (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = 2 * a (n + 1) - a n) (n : ℕ) : a n = a 0 + (n : ℝ) * (a 1 - a 0) := by
  have key : ∀ n : ℕ, a n = a 0 + (n : ℝ) * (a 1 - a 0) ∧ a (n+1) = a 0 + ((n : ℝ) + 1) * (a 1 - a 0) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp
      · simp
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      constructor
      · rw [h2]
        push_cast
        ring
      · have h3 := h k
        have h4 : a (k + 1 + 1) = 2 * a (k + 1) - a k := h3
        rw [h4, h1, h2]
        push_cast
        ring
  exact (key n).1

theorem recurrence_double_root (a : ℕ → ℝ) (h0 : a 0 = 1) (h1 : a 1 = 4) (h : ∀ n, a (n + 2) = 4 * a (n + 1) - 4 * a n) (n : ℕ) : a n = ((n : ℝ) + 1) * 2 ^ n := by
  have key : ∀ n : ℕ, a n = ((n : ℝ) + 1) * 2 ^ n ∧ a (n+1) = (((n+1 : ℕ) : ℝ) + 1) * 2 ^ (n+1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · norm_num [h0]
      · norm_num [h1]
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨ih2, ?_⟩
      rw [h k, ih1, ih2]
      push_cast
      ring
  exact (key n).1

theorem recurrence_lucas_via_fib (a : ℕ → ℤ) (h0 : a 0 = 2) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) (n : ℕ) : a n = 2 * (Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ) := by
  have key : ∀ n : ℕ, a n = 2 * (Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ) ∧
      a (n+1) = 2 * (Nat.fib (n + 1 + 1) : ℤ) - (Nat.fib (n+1) : ℤ) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [h0]; simp
      · rw [h1]; simp
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have e1 : Nat.fib (k+2) = Nat.fib k + Nat.fib (k+1) := Nat.fib_add_two
      have e2 : Nat.fib (k+2+1) = Nat.fib (k+1) + Nat.fib (k+2) := Nat.fib_add_two
      have e1' : (Nat.fib (k+2) : ℤ) = Nat.fib k + Nat.fib (k+1) := by exact_mod_cast e1
      have e2' : (Nat.fib (k+2+1) : ℤ) = Nat.fib (k+1) + Nat.fib (k+2) := by exact_mod_cast e2
      have h3 := h k
      have i1 := ih.1
      have i2 := ih.2
      show a (k+2) = 2 * (Nat.fib (k+2+1) : ℤ) - (Nat.fib (k+2) : ℤ)
      have i2' : a (k+1) = 2 * (Nat.fib (k+2) : ℤ) - (Nat.fib (k+1) : ℤ) := i2
      rw [h3, i1, i2', e2']
      linarith
  exact (key n).1

theorem recurrence_add_two_pow (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 2 ^ n) (n : ℕ) : a n + 1 = 2 ^ n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, pow_succ]
    omega

theorem recurrence_square_two (a : ℕ → ℕ) (h0 : a 0 = 2) (h : ∀ n, a (n + 1) = a n ^ 2) (n : ℕ) : a n = 2 ^ (2 ^ n) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have h2 : 2^(n+1) = 2^n*2 := pow_succ 2 n
    rw [h, ih, ← pow_mul, h2]

theorem recurrence_geometric_monotone (a : ℕ → ℝ) (r : ℝ) (hr : 1 ≤ r) (ha : 0 ≤ a 0) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : a n ≤ a (n + 1) := by
  have hnn : ∀ n, 0 ≤ a n := by
    intro n
    induction n with
    | zero => exact ha
    | succ k ih =>
      rw [h k]
      have : (0:ℝ) ≤ r := by linarith
      exact mul_nonneg this ih
  rw [h n]
  have := hnn n
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) this]

theorem recurrence_three_mul_add_two_pow (a : ℕ → ℤ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 3 * a n + 2 ^ n) (n : ℕ) : a n = 2 * 3 ^ n - 2 ^ n := by
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, ih]
    ring

theorem recurrence_add_succ_sq (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n + 1) ^ 2) (n : ℕ) : 6 * a n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, mul_add, ih]
    ring

theorem telescoping_sum_reciprocal_gap_two (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 3)) = 3 / 2 - 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    have h1 : (k:ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k:ℝ) + 2 ≠ 0 := by positivity
    have h3 : (k:ℝ) + 3 ≠ 0 := by positivity
    have h4 : (k:ℝ) + 1 + 1 ≠ 0 := by positivity
    have h5 : (k:ℝ) + 1 + 2 ≠ 0 := by positivity
    field_simp
    ring

theorem sum_div_succ_factorial (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) / ((Nat.factorial (i + 1) : ℕ) : ℝ) = 1 - 1 / ((Nat.factorial n : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have ha : (0 : ℝ) < (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.factorial_pos n
    have hb : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

theorem sum_choose_add_diagonal (m n : ℕ) : ∑ i ∈ Finset.range (n + 1), Nat.choose (m + i) i = Nat.choose (m + n + 1) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h2 : m + (n+1) = m+n+1 := by ring
    rw [h2, Nat.choose_succ_succ (m+n+1) n]

theorem prod_odd_mul_two_pow_factorial (n : ℕ) : (∏ i ∈ Finset.range n, (2 * i + 1)) * (2 ^ n * Nat.factorial n) = Nat.factorial (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : Nat.factorial (2*(n+1)) = (2*n+1+1)*((2*n+1)*Nat.factorial (2*n)) := by
      rw [show 2*(n+1) = 2*n+1+1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    rw [Finset.prod_range_succ, h, Nat.factorial_succ n, pow_succ, ← ih]
    ring

theorem prod_one_sub_inv_sq_add_two (n : ℕ) : ∏ i ∈ Finset.range n, (1 - 1 / ((i : ℝ) + 2) ^ 2) = ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    have h1 : (k:ℝ)+1 ≠ 0 := by positivity
    have h2 : (k:ℝ)+2 ≠ 0 := by positivity
    have h3 : (k:ℝ)+1+1 ≠ 0 := by positivity
    field_simp
    ring

theorem prod_succ_div_add_two (n : ℕ) : ∏ i ∈ Finset.range n, (((i : ℝ) + 1) / ((i : ℝ) + 2)) = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have h1 : (n:ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n:ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n:ℝ) + 1 + 1 ≠ 0 := by positivity
    push_cast
    field_simp <;> ring

theorem arithmetic_sequence_add_index (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (m n : ℕ) : a (m + n) + a 0 = a m + a n := by
  have key : ∀ n, a n = a 0 + n * d := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [h k, ih]
      push_cast
      ring
  rw [key (m + n), key m, key n]
  push_cast
  ring

theorem geometric_sequence_mul_index (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (m n : ℕ) : a (m + n) * a 0 = a m * a n := by
  have hform : ∀ n, a n = r^n * a 0 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [h k, ih]
      ring
  have h1 := hform (m+n)
  have h2 := hform m
  have h3 := hform n
  rw [h1, h2, h3]
  ring

theorem sum_choose_mul_two_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), Nat.choose n i * 2 ^ i = 3 ^ n := by
  rw [show (3:ℕ)^n = (2+1)^n by norm_num, add_pow]
  apply Finset.sum_congr rfl
  intro i _
  simp only [one_pow, mul_one, Nat.cast_id]
  ring

theorem alternating_sum_squares (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), ((-1 : ℤ) ^ i * (i : ℤ) ^ 2) = (-1) ^ n * ((n : ℤ) * ((n : ℤ) + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    rw [pow_succ]
    ring

theorem sum_int_mul_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℤ) * 2 ^ i = ((n : ℤ) - 2) * 2 ^ n + 2 := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_succ_div_two_pow_succ (n : ℕ) : ∑ i ∈ Finset.range n, ((i : ℝ) + 1) / 2 ^ (i + 1) + ((n : ℝ) + 2) / 2 ^ n = 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : ((n:ℝ)+1)/2^(n+1) + ((n:ℝ)+1+2)/2^(n+1) = ((n:ℝ)+2)/2^n := by
      rw [pow_succ]
      field_simp
      ring
    rw [Finset.sum_range_succ]
    push_cast
    linarith [ih, h]

theorem two_pow_le_two_mul_factorial (n : ℕ) : 2 ^ n ≤ 2 * Nat.factorial n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [pow_succ, Nat.factorial_succ]
      have h := Nat.mul_le_mul_right (Nat.factorial k) (hk : 1 ≤ k)
      nlinarith

theorem sum_sq_le_cube (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : 0 ≤ n ^ 2 := Nat.zero_le _
    have h2 : 0 ≤ n := Nat.zero_le _
    nlinarith [ih, h1, h2]

theorem fib_sq_add_mul (n : ℕ) : Nat.fib (n + 2) ^ 2 = Nat.fib (n + 1) ^ 2 + Nat.fib n * Nat.fib (n + 3) := by
  have h2 : Nat.fib (n+2) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
  have h3 : Nat.fib (n+3) = Nat.fib (n+1) + Nat.fib (n+2) := Nat.fib_add_two
  rw [h3, h2]
  ring

theorem sum_reciprocal_product_lt_one (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) < 1 := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = 1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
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
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

theorem doubling_sequence_partial_sum (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = 2 * a n) (n : ℕ) : ∑ i ∈ Finset.range n, a i + a 0 = a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, h n]
    linarith

theorem telescoping_sum_reciprocal_odd_product (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 3)) = (n : ℝ) / (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have hn : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    have h1 : (2*(n:ℝ)+1) ≠ 0 := by positivity
    have h2 : (2*(n:ℝ)+3) ≠ 0 := by positivity
    have h3 : (2*((n:ℝ)+1)+1) ≠ 0 := by positivity
    have h4 : (2*((n:ℝ)+1)+3) ≠ 0 := by positivity
    field_simp
    ring

theorem sum_succ_mul_factorial_succ (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) * Nat.factorial (i + 1) + 1 = Nat.factorial (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ (n+1)]
    nlinarith [ih]

theorem sum_succ_sq_closed_form (n : ℕ) : 6 * ∑ i ∈ Finset.range n, (i + 1) ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_succ_cubes_four_mul (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i + 1) ^ 3 = n ^ 2 * (n + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_choose_succ_two_eq_choose_three (n : ℕ) : ∑ i ∈ Finset.range n, Nat.choose (i + 1) 2 = Nat.choose (n + 1) 3 := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    symm
    first
      | exact Nat.choose_eq_zero_of_lt (by norm_num)
      | decide
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : Nat.choose (n + 1 + 1) 3 = Nat.choose (n + 1) 2 + Nat.choose (n + 1) 3 :=
      Nat.choose_succ_succ (n + 1) 2
    omega

theorem sum_four_consecutive_product (n : ℕ) : 5 * ∑ i ∈ Finset.range (n + 1), i * (i + 1) * (i + 2) * (i + 3) = n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_even_cubes_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, (2 * (i + 1)) ^ 3 = 2 * n ^ 2 * (n + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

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
    have h : 2 * (k+1) = 2*k+1+1 := by ring
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h2 : ((-1:ℤ))^(2*k) = 1 := by
      rw [pow_mul]; simp
    have h3 : ((-1:ℤ))^(2*k+1) = -1 := by
      rw [pow_succ, h2]; simp
    rw [h2, h3]
    push_cast
    ring

theorem sum_range_two_mul_split (f : ℕ → ℝ) (n : ℕ) : ∑ i ∈ Finset.range (2 * n), f i = ∑ i ∈ Finset.range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k+1) = 2 * k + 1 + 1 by ring]
    simp only [Finset.sum_range_succ]
    rw [ih]
    ring

theorem geom_sum_neg_two_int (n : ℕ) : (3 : ℤ) * ∑ i ∈ Finset.range n, (-2 : ℤ) ^ i = 1 - (-2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

theorem geom_sum_two_thirds_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, (2 / 3 : ℝ) ^ i = 3 * (1 - (2 / 3 : ℝ) ^ n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem geom_sum_shift_mul_one_sub (x : ℝ) (n k : ℕ) : (∑ i ∈ Finset.range n, x ^ (i + k)) * (1 - x) = x ^ k - x ^ (n + k) := by
  have h : ∑ i ∈ Finset.range n, x ^ (i + k) = (∑ i ∈ Finset.range n, x ^ i) * x ^ k := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add]
  have h2 := geom_sum_mul_neg x n
  rw [h]
  calc (∑ i ∈ Finset.range n, x ^ i) * x ^ k * (1 - x)
      = ((∑ i ∈ Finset.range n, x ^ i) * (1 - x)) * x ^ k := by ring
    _ = x ^ k - x ^ (n + k) := by
      rw [h2, pow_add]; ring

theorem telescoping_sum_inv_sub_inv (n : ℕ) : ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) = 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    first
      | ring
      | (ring_nf)
      | (have h : (n:ℝ)+1+1 = n+2 := by ring
         rw [h]; ring)

theorem telescoping_sum_inv_sq_diff (n : ℕ) : ∑ i ∈ Finset.range n, ((2 * (i : ℝ) + 3) / (((i : ℝ) + 1) ^ 2 * ((i : ℝ) + 2) ^ 2)) = 1 - 1 / ((n : ℝ) + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : ((n:ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((n:ℝ) + 2) ≠ 0 := by positivity
    have h3 : ((n:ℝ) + 1 + 1) ≠ 0 := by positivity
    field_simp
    ring

theorem sum_log_ratio_telescoping (n : ℕ) : ∑ i ∈ Finset.range n, Real.log (((i : ℝ) + 2) / ((i : ℝ) + 1)) = Real.log ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : ((k:ℝ)+1) ≠ 0 := by positivity
    have h2 : (((k:ℝ)+2)/((k:ℝ)+1)) ≠ 0 := by positivity
    rw [← Real.log_mul h1 h2]
    push_cast
    congr 1
    field_simp <;> ring

theorem prod_two_mul_succ_eq_two_pow_mul_factorial (n : ℕ) : ∏ i ∈ Finset.range n, (2 * (i + 1)) = 2 ^ n * Nat.factorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, pow_succ]
    ring

theorem two_pow_le_factorial_succ (n : ℕ) : 2 ^ n ≤ Nat.factorial (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.factorial_succ (n+1)]
    calc 2 ^ n * 2 ≤ Nat.factorial (n+1) * 2 := Nat.mul_le_mul_right 2 ih
      _ ≤ (n + 1 + 1) * Nat.factorial (n+1) := by
        nlinarith [Nat.factorial_pos (n+1), Nat.zero_le n]

theorem sum_cubes_le_pow_four (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 3 ≤ n ^ 4 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have e : (k+1)^4 = k^4 + k^3 + (3*k^3 + 6*k^2 + 4*k + 1) := by ring
    rw [e]
    have h1 : ∑ i ∈ Finset.range k, i ^ 3 + k ^ 3 ≤ k ^ 4 + k ^ 3 := Nat.add_le_add_right ih _
    exact le_trans h1 (Nat.le_add_right _ _)

theorem three_mul_sum_sq_le_cube (n : ℕ) : 3 * ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih, Nat.zero_le k]

theorem geom_sum_le_card_of_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ (n : ℝ) := by
  calc ∑ i ∈ Finset.range n, x ^ i ≤ ∑ i ∈ Finset.range n, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        exact pow_le_one₀ h0 h1
    _ = (n : ℝ) := by simp

theorem recurrence_double_add_index (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + n) (n : ℕ) : a n + n + 1 = 2 ^ n := by
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, pow_succ]
    omega

theorem recurrence_triple_add_two (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 3 * a n + 2) (n : ℕ) : a n + 1 = 3 ^ n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, pow_succ, ← ih]
    ring

theorem recurrence_add_mul_succ_cube (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + n * (n + 1)) (n : ℕ) : 3 * a n + n = n ^ 3 := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h]
    nlinarith [ih]

theorem recurrence_jacobsthal (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + 2 * a n) (n : ℕ) : 3 * a n = 2 ^ n - (-1) ^ n := by
  have key : ∀ n, 3 * a n = 2 ^ n - (-1) ^ n ∧ 3 * a (n+1) = 2 ^ (n+1) - (-1) ^ (n+1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [h0]
      · simp [h1] <;> norm_num
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨ih2, ?_⟩
      have e1 : (2:ℤ)^(k+1+1) = 4 * 2^k := by ring
      have e2 : (-1:ℤ)^(k+1+1) = (-1)^k := by ring
      have e3 : (2:ℤ)^(k+1) = 2 * 2^k := by ring
      have e4 : (-1:ℤ)^(k+1) = -(-1)^k := by ring
      have hk : a (k+1+1) = a (k+1) + 2 * a k := h k
      rw [hk, e1, e2]
      rw [e3, e4] at ih2
      linarith
  exact (key n).1

theorem recurrence_two_pow_sub_one (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 3 * a (n + 1) - 2 * a n) (n : ℕ) : a n = 2 ^ n - 1 := by
  have key : ∀ n : ℕ, a n = 2 ^ n - 1 ∧ a (n+1) = 2 ^ (n+1) - 1 := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [h0]
      · simp [h1]; norm_num
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h2 : a (n+1+1) = 3 * a (n+1) - 2 * a n := h n
      rw [h2, ih.1, ih.2]
      ring
  exact (key n).1

theorem recurrence_neg_geometric (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = -a n) (n : ℕ) : a n = (-1) ^ n * a 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [h k, ih, pow_succ]
    ring

theorem recurrence_inv_two_sub (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 1 / (2 - a n)) (n : ℕ) : a n = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have hn : (n:ℝ) + 1 ≠ 0 := by positivity
    have hx : 2 - a n = ((n:ℝ) + 2) / ((n:ℝ) + 1) := by
      rw [ih]
      field_simp
      ring
    rw [h n, hx, one_div_div]
    push_cast
    have : (n:ℝ) + 1 + 1 = n + 2 := by ring
    rw [this]

theorem arithmetic_sequence_shift (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (m k : ℕ) : a (m + k) = a m + (k : ℝ) * d := by
  induction k with
  | zero => simp
  | succ k ih =>
    show a ((m + k) + 1) = _
    rw [h, ih]
    push_cast
    ring

theorem geometric_sequence_shift (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (m k : ℕ) : a (m + k) = a m * r ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, h, ih]
    ring

theorem geometric_sequence_partial_sum_div (a : ℕ → ℝ) (r : ℝ) (hr : r ≠ 1) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : ∑ i ∈ Finset.range n, a i = a 0 * (r ^ n - 1) / (r - 1) := by
  have ha : ∀ k, a k = a 0 * r ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [h, ih]; ring
  rw [Finset.sum_congr rfl (fun i _ => ha i), ← Finset.mul_sum, geom_sum_eq hr n]
  rw [mul_div_assoc]

theorem arithmetic_sequence_partial_sum_two_mul (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : 2 * ∑ i ∈ Finset.range n, a i = (n : ℝ) * (2 * a 0 + ((n : ℝ) - 1) * d) := by
  have hform : ∀ i : ℕ, a i = a 0 + (i : ℝ) * d := by
    intro i
    induction i with
    | zero => simp
    | succ k ih =>
      rw [h k, ih]
      push_cast
      ring
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, hform k]
    push_cast
    ring

theorem geometric_sequence_pos (a : ℕ → ℝ) (r : ℝ) (h0 : 0 < a 0) (hr : 0 < r) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : 0 < a n := by
  induction n with
  | zero => exact h0
  | succ k ih =>
    rw [h k]
    exact mul_pos hr ih

theorem geometric_sequence_step_le (a : ℕ → ℝ) (r : ℝ) (h0 : 0 ≤ a 0) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : a (n + 1) ≤ a n := by
  have hn : ∀ m, 0 ≤ a m := by
    intro m
    induction m with
    | zero => exact h0
    | succ k ih =>
      rw [h k]
      exact mul_nonneg hr0 ih
  rw [h n]
  exact mul_le_of_le_one_left (hn n) hr1

theorem tendsto_geometric_recurrence_zero (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ n, a (n + 1) = r * a n) : Filter.Tendsto a Filter.atTop (nhds 0) := by
  have h1 : ∀ n, a n = a 0 * r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [h, ih]; ring
  have h2 := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).const_mul (a 0)
  rw [mul_zero] at h2
  exact h2.congr (fun n => (h1 n).symm)

theorem tsum_geometric_neg_half : ∑' n : ℕ, (-1 / 2 : ℝ) ^ n = 2 / 3 := by
  have h : |(-1 / 2 : ℝ)| < 1 := by
    rw [abs_lt]; constructor <;> norm_num
  rw [tsum_geometric_of_abs_lt_one h]
  norm_num

theorem fib_lt_two_pow (n : ℕ) : Nat.fib n < 2 ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [Nat.fib_add_two]
      have h1 := ih n (by omega)
      have h2 := ih (n+1) (by omega)
      have e1 : 2^(n+2) = 4 * 2^n := by ring
      have e2 : 2^(n+1) = 2 * 2^n := by ring
      omega

theorem fib_add_three_eq (n : ℕ) : Nat.fib (n + 3) = 2 * Nat.fib (n + 1) + Nat.fib n := by
  have h1 : Nat.fib (n + 1 + 2) = Nat.fib (n + 1) + Nat.fib (n + 1 + 1) := Nat.fib_add_two
  have h2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have h3 : Nat.fib (n + 3) = Nat.fib (n + 1 + 2) := rfl
  have h4 : Nat.fib (n + 1 + 1) = Nat.fib (n + 2) := rfl
  omega

theorem fib_add_four_add_fib (n : ℕ) : Nat.fib (n + 4) + Nat.fib n = 3 * Nat.fib (n + 2) := by
  have h1 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two (n := n + 2)
  have h2 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two (n := n + 1)
  have h3 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two (n := n)
  omega

theorem fib_two_mul_add_two_add_sq (n : ℕ) : Nat.fib (2 * n + 2) + Nat.fib n ^ 2 = Nat.fib (n + 2) ^ 2 := by
  first
  | (rw [Nat.fib_two_mul_add_two, Nat.fib_add_two]; ring)
  | (have h := Nat.fib_add n (n+1)
     have e : 2*n+2 = n+(n+1)+1 := by ring
     rw [e, h]
     simp only [Nat.fib_add_two]
     ring)

theorem three_dvd_four_pow_add_two (n : ℕ) : (3 : ℤ) ∣ 4 ^ n + 2 := by
  induction n with
  | zero => exact ⟨1, by norm_num⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨4 * k - 2, ?_⟩
    rw [pow_succ]
    linarith

theorem four_dvd_five_pow_sub_one (n : ℕ) : (4 : ℤ) ∣ 5 ^ n - 1 := by
  have h : (5:ℤ) - 1 ∣ 5^n - 1^n := sub_dvd_pow_sub_pow _ _ _
  rw [one_pow] at h
  have h4 : (5:ℤ) - 1 = 4 := by norm_num
  rw [h4] at h
  exact h

theorem seven_dvd_eight_pow_sub_one (n : ℕ) : (7 : ℤ) ∣ 8 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨8 * c + 1, ?_⟩
    rw [pow_succ]
    have : (8:ℤ) ^ k = 7 * c + 1 := by linarith
    rw [this]
    ring

theorem two_dvd_int_mul_succ (n : ℤ) : (2 : ℤ) ∣ n * (n + 1) := by
  rcases Int.emod_two_eq_zero_or_one n with h | h
  · have : (2 : ℤ) ∣ n := Int.dvd_of_emod_eq_zero h
    exact Dvd.dvd.mul_right this _
  · have : (2 : ℤ) ∣ n + 1 := by omega
    exact Dvd.dvd.mul_left this _

theorem sum_choose_mul_three_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), Nat.choose n i * 3 ^ i = 4 ^ n := by
  have h := add_pow (3:ℕ) 1 n
  calc ∑ i ∈ Finset.range (n + 1), Nat.choose n i * 3 ^ i
      = ∑ i ∈ Finset.range (n + 1), (3:ℕ) ^ i * 1 ^ (n - i) * (Nat.choose n i : ℕ) := by
        apply Finset.sum_congr rfl
        intro i _
        simp [mul_comm]
    _ = (3 + 1) ^ n := h.symm
    _ = 4 ^ n := by norm_num

theorem sum_two_pow_succ_add_two (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ (i + 1) + 2 = 2 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ 2 (n+1)]
    omega

theorem sum_range_id_real (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_four_mul_add_three (n : ℕ) : ∑ i ∈ Finset.range n, (4 * i + 3) = n * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem sum_sq_real_closed_form (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (i : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_Icc_id_mul_two (n : ℕ) : 2 * ∑ i ∈ Finset.Icc 1 n, i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

theorem sum_Icc_sq_closed_form (n : ℕ) : 6 * ∑ i ∈ Finset.Icc 1 n, i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    push_cast
    ring

theorem sum_Icc_cubes_closed_form (n : ℕ) : 4 * ∑ i ∈ Finset.Icc 1 n, i ^ 3 = n ^ 2 * (n + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

theorem sum_Ico_odd_add_sq (a b : ℕ) (h : a ≤ b) : (∑ i ∈ Finset.Ico a b, (2 * i + 1)) + a ^ 2 = b ^ 2 := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn]
    have : (n+1)^2 = n^2 + (2*n+1) := by ring
    rw [this]
    omega

theorem sum_range_sq_real_pred (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_range_cubes_real_pred (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) ^ 3 = ((n : ℝ) * ((n : ℝ) - 1) / 2) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_range_mul_succ_add_cube (n : ℕ) : 3 * (∑ i ∈ Finset.range n, i * (i + 1)) + n = n ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem sum_range_mul_two_pow_nat (n : ℕ) : (∑ i ∈ Finset.range n, i * 2 ^ i) + 2 ^ (n + 1) = n * 2 ^ n + 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    simp only [pow_succ] at *
    nlinarith [ih]

theorem sum_int_mul_three_pow (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i : ℤ) * 3 ^ i = 3 + (2 * (n : ℤ) - 3) * 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem geom_sum_three_real (n : ℕ) : ∑ i ∈ Finset.range n, (3 : ℝ) ^ i = (3 ^ n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem geom_sum_neg_half_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, (-1 / 2 : ℝ) ^ i = 2 / 3 * (1 - (-1 / 2 : ℝ) ^ n) := by
  rw [geom_sum_eq (by norm_num)]
  have h : (-1/2 : ℝ) - 1 = -3/2 := by norm_num
  rw [h]
  field_simp <;> ring

theorem card_le_geom_sum_of_one_le (x : ℝ) (h : 1 ≤ x) (n : ℕ) : (n : ℝ) ≤ ∑ i ∈ Finset.range n, x ^ i := by
  have h1 : ∀ i ∈ Finset.range n, (1:ℝ) ≤ x ^ i := by
    intro i _
    first
      | exact one_le_pow₀ h
      | exact one_le_pow_of_one_le' h i
      | exact one_le_pow_of_one_le h i
  have h2 := Finset.sum_le_sum h1
  simpa using h2

theorem sum_fourth_power_telescope_nat (n : ℕ) : ∑ i ∈ Finset.range n, (4 * i ^ 3 + 6 * i ^ 2 + 4 * i + 1) = n ^ 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem sum_inv_sqrt_add_sqrt (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (Real.sqrt ((i : ℝ) + 1) + Real.sqrt (i : ℝ)) = Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have ha : Real.sqrt ((k:ℝ)+1) ^ 2 = (k:ℝ)+1 := Real.sq_sqrt (by positivity)
    have hb : Real.sqrt (k:ℝ) ^ 2 = (k:ℝ) := Real.sq_sqrt (by positivity)
    have hpos : 0 < Real.sqrt ((k:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
    have hb0 : 0 ≤ Real.sqrt (k:ℝ) := Real.sqrt_nonneg _
    push_cast
    rw [show (1:ℝ) / (Real.sqrt ((k:ℝ)+1) + Real.sqrt (k:ℝ)) = Real.sqrt ((k:ℝ)+1) - Real.sqrt (k:ℝ) from ?_]
    · ring
    · rw [div_eq_iff (ne_of_gt (by linarith))]
      nlinarith

theorem prod_add_three_div_add_one (n : ℕ) : ∏ i ∈ Finset.range n, (((i : ℝ) + 3) / ((i : ℝ) + 1)) = ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have h : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp <;> ring

theorem sum_arithmetic_int_two_mul (a d : ℤ) (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (a + d * (i : ℤ)) = (n : ℤ) * (2 * a + d * ((n : ℤ) - 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linear_combination ih

theorem two_mul_add_one_le_three_pow (n : ℕ) : 2 * n + 1 ≤ 3 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : 0 < 3 ^ k := by positivity
    rw [pow_succ]
    omega

theorem fib_add_five_eq (n : ℕ) : Nat.fib (n + 5) = 5 * Nat.fib (n + 1) + 3 * Nat.fib n := by
  have h2 : Nat.fib (n+2) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
  have h3 : Nat.fib (n+3) = Nat.fib (n+1) + Nat.fib (n+2) := Nat.fib_add_two (n := n+1)
  have h4 : Nat.fib (n+4) = Nat.fib (n+2) + Nat.fib (n+3) := Nat.fib_add_two (n := n+2)
  have h5 : Nat.fib (n+5) = Nat.fib (n+3) + Nat.fib (n+4) := Nat.fib_add_two (n := n+3)
  omega

theorem fib_add_four_eq (n : ℕ) : Nat.fib (n + 4) = 3 * Nat.fib (n + 1) + 2 * Nat.fib n := by
  have h2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have h3 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have h4 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
  omega

theorem recurrence_triangular_numbers (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n + 1)) (n : ℕ) : 2 * a n = n * (n + 1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n]
    nlinarith [ih]

theorem recurrence_two_mul_sub_one (a : ℕ → ℝ) (h0 : a 0 = 2) (h : ∀ n, a (n + 1) = 2 * a n - 1) (n : ℕ) : a n = 2 ^ n + 1 := by
  induction n with
  | zero => rw [h0]; norm_num
  | succ k ih => rw [h, ih]; ring

theorem recurrence_second_order_three_pow_sub_neg_two_pow (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + 6 * a n) (n : ℕ) : 5 * a n = 3 ^ n - (-2) ^ n := by
  have key : ∀ n, 5 * a n = 3 ^ n - (-2) ^ n ∧ 5 * a (n+1) = 3 ^ (n+1) - (-2) ^ (n+1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [h0]
      · simp [h1]
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨ih2, ?_⟩
      have e1 : (3:ℤ)^(k+1+1) = 9*3^k := by ring
      have e2 : (-2:ℤ)^(k+1+1) = 4*(-2)^k := by ring
      have e3 : (3:ℤ)^(k+1) = 3*3^k := by ring
      have e4 : (-2:ℤ)^(k+1) = -2*(-2)^k := by ring
      rw [h k]
      rw [e3, e4] at ih2
      rw [e1, e2]
      linarith
  exact (key n).1

theorem recurrence_second_order_three_pow_sub_one (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 2) (h : ∀ n, a (n + 2) = 4 * a (n + 1) - 3 * a n) (n : ℕ) : a n = 3 ^ n - 1 := by
  have key : ∀ n, a n = 3 ^ n - 1 ∧ a (n+1) = 3 ^ (n+1) - 1 := by
    intro n
    induction n with
    | zero =>
      constructor
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨ih2, ?_⟩
      rw [h k, ih1, ih2]
      ring
  exact (key n).1

theorem recurrence_fibonacci_ones (a : ℕ → ℕ) (h0 : a 0 = 1) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) (n : ℕ) : a n = Nat.fib (n + 1) := by
  have key : ∀ n, a n = Nat.fib (n + 1) ∧ a (n + 1) = Nat.fib (n + 2) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [h0]; simp
      · rw [h1]; simp
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨ih2, ?_⟩
      have e : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      have hk : a (k + 2) = a (k + 1) + a k := h k
      show a (k + 2) = Nat.fib (k + 3)
      rw [hk, e, ih1, ih2]
      omega
  exact (key n).1

theorem recurrence_inv_one_add_two_mul (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n / (1 + 2 * a n)) (n : ℕ) : a n = 1 / (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    have hx : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    have h1 : (2 * (n:ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 * (n:ℝ) + 3) ≠ 0 := by positivity
    have e : 1 + 2 * (1 / (2 * (n:ℝ) + 1)) = (2 * (n:ℝ) + 3) / (2 * (n:ℝ) + 1) := by
      field_simp
      ring
    rw [e]
    push_cast
    have h3 : (2 * ((n:ℝ) + 1) + 1) = 2 * (n:ℝ) + 3 := by ring
    rw [h3]
    field_simp

theorem recurrence_add_reciprocal_product (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) (n : ℕ) : a n = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    have h3 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem recurrence_triple_add_four (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 3 * a n + 4) (n : ℕ) : a n + 2 = 3 ^ (n + 1) := by
  induction n with
  | zero => norm_num [h0]
  | succ k ih =>
    rw [h k]
    have h3 : 3 * a k + 4 + 2 = 3 * (a k + 2) := by ring
    rw [h3, ih]
    ring

theorem recurrence_add_cube_difference (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 3 * n ^ 2 + 3 * n + 1) (n : ℕ) : a n = n ^ 3 := by
  induction n with
  | zero => simpa using h0
  | succ k ih =>
    rw [h k, ih]
    ring

theorem recurrence_one_sub_period_two (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = 1 - a n) (n : ℕ) : a (n + 2) = a n := by
  have h1 : a (n + 2) = 1 - a (n + 1) := h (n + 1)
  have h2 : a (n + 1) = 1 - a n := h n
  rw [h1, h2]
  ring

theorem tsum_geometric_two_thirds : ∑' n : ℕ, (2 / 3 : ℝ) ^ n = 3 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem tsum_geometric_one_tenth : ∑' n : ℕ, (1 / 10 : ℝ) ^ n = 10 / 9 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem tendsto_geom_sum_of_abs_lt_one (x : ℝ) (hx : |x| < 1) : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, x ^ i) Filter.atTop (nhds (1 / (1 - x))) := by
  have h := (hasSum_geometric_of_abs_lt_one hx).tendsto_sum_nat
  simpa [one_div] using h

theorem tendsto_sum_reciprocal_product : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2))) Filter.atTop (nhds 1) := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = 1 - 1 / ((n:ℝ)+1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h1 : (k:ℝ) + 1 ≠ 0 := by positivity
      have h2 : (k:ℝ) + 2 ≠ 0 := by positivity
      have h3 : (k:ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp <;> ring
  simp_rw [h]
  have h0 : Filter.Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h5 := (tendsto_const_nhds (x := (1:ℝ))).sub h0
  simpa using h5

theorem three_dvd_two_pow_sub_neg_one_pow (n : ℕ) : (3 : ℤ) ∣ 2 ^ n - (-1) ^ n := by
  have h : (2 : ℤ) - (-1) ∣ 2 ^ n - (-1) ^ n := sub_dvd_pow_sub_pow _ _ _
  have e : (2 : ℤ) - (-1) = 3 := by norm_num
  rw [e] at h
  exact h

theorem eleven_dvd_ten_pow_odd_add_one (n : ℕ) : (11 : ℤ) ∣ 10 ^ (2 * n + 1) + 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    have h : (10:ℤ)^(2*(n+1)+1) = 100 * 10^(2*n+1) := by ring
    refine ⟨100*k - 9, ?_⟩
    rw [h]
    linarith

theorem sixty_four_dvd_nine_pow_sub_linear (n : ℕ) : (64 : ℤ) ∣ 9 ^ n - 8 * (n : ℤ) - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨9*m + k, ?_⟩
    push_cast
    have h : (9:ℤ)^k = 64*m + 8*k + 1 := by linarith
    rw [pow_succ, h]
    ring

theorem arithmetic_sequence_symmetric_terms (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n k : ℕ) : a n + a (n + 2 * k) = 2 * a (n + k) := by
  have key : ∀ m j : ℕ, a (m + j) = a m + (j : ℝ) * d := by
    intro m j
    induction j with
    | zero => simp
    | succ j ih =>
      have : m + (j + 1) = (m + j) + 1 := by omega
      rw [this, h, ih]
      push_cast
      ring
  rw [key n (2 * k), key n k]
  push_cast
  ring

theorem arithmetic_sequence_block_sum (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (m n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), a (m + i) = ((n : ℝ) + 1) * (a m + a (m + n)) := by
  have hc : ∀ k : ℕ, a (m + k) = a m + (k : ℝ) * d := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, h, ih]
      push_cast
      ring
  simp only [hc]
  induction n with
  | zero =>
    simp [Finset.sum_range_one]
    try ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem geometric_sequence_block_sum_telescope (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (m n : ℕ) : (r - 1) * ∑ i ∈ Finset.range n, a (m + i) = a (m + n) - a m := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have e : m + (k+1) = (m+k)+1 := by ring
    rw [e, h (m + k)]
    ring

theorem geometric_sequence_symmetric_sq (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n k : ℕ) : a (n + k) ^ 2 = a n * a (n + 2 * k) := by
  have hp : ∀ m n, a (n + m) = r ^ m * a n := by
    intro m
    induction m with
    | zero => intro n; simp
    | succ m ih =>
      intro n
      show a ((n + m) + 1) = _
      rw [h, ih]
      ring
  rw [hp k n, hp (2 * k) n]
  have : r ^ (2 * k) = (r ^ k) ^ 2 := by ring
  rw [this]
  ring

theorem geometric_sequence_abs_le_first (a : ℕ → ℝ) (r : ℝ) (hr : |r| ≤ 1) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : |a n| ≤ |a 0| := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    rw [h n, abs_mul]
    calc |r| * |a n| ≤ 1 * |a n| := mul_le_mul_of_nonneg_right hr (abs_nonneg _)
      _ = |a n| := one_mul _
      _ ≤ |a 0| := ih

theorem six_dvd_triple_consecutive_product (n : ℤ) : (6 : ℤ) ∣ n * (n + 1) * (n + 2) := by
  apply Int.dvd_of_emod_eq_zero
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;> simp [Int.mul_emod, Int.add_emod, h]

theorem telescoping_sum_inv_gap_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 3)) = 3 / 2 - 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    first
      | ring
      | (have h1 : (n:ℝ) + 1 ≠ 0 := by positivity
         have h2 : (n:ℝ) + 2 ≠ 0 := by positivity
         have h3 : (n:ℝ) + 3 ≠ 0 := by positivity
         have h4 : (n:ℝ) + 1 + 1 ≠ 0 := by positivity
         have h5 : (n:ℝ) + 1 + 2 ≠ 0 := by positivity
         field_simp
         ring)

theorem fib_add_two_le_two_mul_fib_add_one (n : ℕ) : Nat.fib (n + 2) ≤ 2 * Nat.fib (n + 1) := by
  have h : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_mono (Nat.le_succ n)
  rw [Nat.fib_add_two]
  omega

theorem two_mul_sum_range_id_le_sq (n : ℕ) : 2 * ∑ i ∈ Finset.range n, i ≤ n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem two_pow_mul_factorial_le_factorial_two_mul (n : ℕ) : 2 ^ n * Nat.factorial n ≤ Nat.factorial (2 * n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : Nat.factorial (2*(k+1)) = (2*k+1+1)*((2*k+1)*Nat.factorial (2*k)) := by
      rw [show 2*(k+1) = (2*k+1)+1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    rw [h1, pow_succ, Nat.factorial_succ]
    calc 2^k*2*((k+1)*Nat.factorial k) = (2*(k+1))*(2^k*Nat.factorial k) := by ring
      _ ≤ (2*k+1+1)*((2*k+1)*Nat.factorial (2*k)) := by
        apply Nat.mul_le_mul (by omega)
        calc 2^k*Nat.factorial k ≤ Nat.factorial (2*k) := ih
          _ = 1*Nat.factorial (2*k) := by ring
          _ ≤ (2*k+1)*Nat.factorial (2*k) := Nat.mul_le_mul_right _ (by omega)

theorem sum_sq_gap_two_telescope_int (n : ℕ) : ∑ i ∈ Finset.range n, (((i : ℤ) + 2) ^ 2 - (i : ℤ) ^ 2) = 2 * (n : ℤ) * ((n : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_succ_mul_succ_add_two (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (i + 1) * (i + 2) = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem two_mul_sum_mul_choose (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i * Nat.choose n i = n * 2 ^ n := by
  have h1 := Finset.sum_range_reflect (fun i => i * Nat.choose n i) (n+1)
  have h2 : ∑ j ∈ Finset.range (n+1), (n+1-1-j) * Nat.choose n (n+1-1-j)
      = ∑ j ∈ Finset.range (n+1), (n-j) * Nat.choose n j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ n := by
      have := Finset.mem_range.mp hj
      omega
    simp only [Nat.add_sub_cancel]
    rw [Nat.choose_symm hj']
  have h1' : ∑ j ∈ Finset.range (n+1), (n-j) * Nat.choose n j
      = ∑ i ∈ Finset.range (n+1), i * Nat.choose n i := by
    rw [← h2]
    exact h1
  have h3 : ∑ i ∈ Finset.range (n+1), (i * Nat.choose n i + (n-i) * Nat.choose n i)
      = ∑ i ∈ Finset.range (n+1), n * Nat.choose n i := by
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [← add_mul]
    congr 1
    omega
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Nat.sum_range_choose] at h3
  omega

theorem geom_sum_ten_nat (n : ℕ) : 9 * ∑ i ∈ Finset.range n, 10 ^ i + 1 = 10 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    generalize (∑ i ∈ Finset.range n, 10 ^ i) = S at *
    generalize (10 ^ n) = x at *
    omega

theorem geom_sum_odd_powers_mul (x : ℝ) (n : ℕ) : (∑ i ∈ Finset.range n, x ^ (2 * i + 1)) * (1 - x ^ 2) = x - x ^ (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    ring

theorem prod_pow_sq_eq (x : ℝ) (n : ℕ) : (∏ i ∈ Finset.range n, x ^ i) ^ 2 = x ^ (n * (n - 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_pow, ih, ← pow_mul, ← pow_add]
    congr 1
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

theorem prod_succ_mul_add_two (n : ℕ) : ∏ i ∈ Finset.range n, (i + 1) * (i + 2) = Nat.factorial n * Nat.factorial (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    simp only [Nat.factorial_succ]
    ring

theorem sum_mod_two_range (n : ℕ) : ∑ i ∈ Finset.range n, i % 2 = n / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    omega

theorem sum_arith_nat_two_mul (a d n : ℕ) : 2 * ∑ i ∈ Finset.range n, (a + d * i) + d * n = n * (2 * a + d * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem cauchy_sum_id_sq (n : ℕ) : (∑ i ∈ Finset.range n, (i : ℝ)) ^ 2 ≤ (n : ℝ) * ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 := by
  first
  | (have h := sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := fun i : ℕ => (i:ℝ))
     simpa using h)
  | (have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1:ℝ)) (fun i : ℕ => (i:ℝ))
     simpa using h)

theorem tsum_nat_mul_geometric_half : ∑' n : ℕ, (n : ℝ) * (1 / 2 : ℝ) ^ n = 2 := by
  have h : ‖(1/2:ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]
    norm_num
  rw [tsum_coe_mul_geometric_of_norm_lt_one h]
  norm_num

theorem tsum_geometric_half_pow_two_mul : ∑' n : ℕ, (1 / 2 : ℝ) ^ (2 * n) = 4 / 3 := by
  have h : ∀ n : ℕ, (1/2 : ℝ)^(2*n) = (1/4 : ℝ)^n := by
    intro n
    rw [pow_mul]
    norm_num
  rw [tsum_congr h]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem three_dvd_fib_four_mul (n : ℕ) : 3 ∣ Nat.fib (4 * n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have e : 4 * (k + 1) = 4 * k + 4 := by ring
    rw [e]
    have a : Nat.fib (4*k+2) = Nat.fib (4*k) + Nat.fib (4*k+1) := Nat.fib_add_two
    have b : Nat.fib (4*k+3) = Nat.fib (4*k+1) + Nat.fib (4*k+2) := Nat.fib_add_two
    have c : Nat.fib (4*k+4) = Nat.fib (4*k+2) + Nat.fib (4*k+3) := Nat.fib_add_two
    omega

theorem five_dvd_fib_five_mul (n : ℕ) : 5 ∣ Nat.fib (5 * n) := by
  have h : ∀ m : ℕ, Nat.fib (m+5) = 5 * Nat.fib (m+1) + 3 * Nat.fib m := by
    intro m
    have e0 : Nat.fib (m+2) = Nat.fib m + Nat.fib (m+1) := Nat.fib_add_two
    have e1 : Nat.fib (m+3) = Nat.fib (m+1) + Nat.fib (m+2) := Nat.fib_add_two
    have e2 : Nat.fib (m+4) = Nat.fib (m+2) + Nat.fib (m+3) := Nat.fib_add_two
    have e3 : Nat.fib (m+5) = Nat.fib (m+3) + Nat.fib (m+4) := Nat.fib_add_two
    omega
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 5 * (n+1) = 5 * n + 5 by ring, h]
    exact dvd_add (dvd_mul_right 5 _) (Dvd.dvd.mul_left ih 3)

theorem recurrence_second_order_distinct_roots (a : ℕ → ℝ) (p q : ℝ) (h : ∀ n, a (n + 2) = (p + q) * a (n + 1) - p * q * a n) (n : ℕ) : (p - q) * a n = (a 1 - q * a 0) * p ^ n - (a 1 - p * a 0) * q ^ n := by
  have key : ∀ n : ℕ,
      ((p - q) * a n = (a 1 - q * a 0) * p ^ n - (a 1 - p * a 0) * q ^ n) ∧
      ((p - q) * a (n+1) = (a 1 - q * a 0) * p ^ (n+1) - (a 1 - p * a 0) * q ^ (n+1)) := by
    intro n
    induction n with
    | zero =>
      constructor
      · ring
      · ring
    | succ k ih =>
      obtain ⟨h0, h1⟩ := ih
      refine ⟨h1, ?_⟩
      have e : a (k + 1 + 1) = (p + q) * a (k + 1) - p * q * a k := h k
      rw [e]
      linear_combination (p + q) * h1 - p * q * h0
  exact (key n).1

theorem recurrence_double_root_general (a : ℕ → ℝ) (p : ℝ) (h : ∀ n, a (n + 2) = 2 * p * a (n + 1) - p ^ 2 * a n) (n : ℕ) : p * a n = p ^ n * (p * a 0 + (n : ℝ) * (a 1 - p * a 0)) := by
  have key : ∀ n : ℕ, p * a n = p ^ n * (p * a 0 + (n : ℝ) * (a 1 - p * a 0)) ∧
      p * a (n + 1) = p ^ (n + 1) * (p * a 0 + ((n + 1 : ℕ) : ℝ) * (a 1 - p * a 0)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp, ?_⟩
      simp <;> ring
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨h2, ?_⟩
      have e : p * a (k + 1 + 1) = 2 * p * (p * a (k + 1)) - p ^ 2 * (p * a k) := by
        rw [h k]; ring
      rw [e, h2, h1]
      push_cast
      ring
  exact (key n).1

theorem recurrence_three_pow_sub_two_pow (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 3 ^ n) (n : ℕ) : a n = 3 ^ n - 2 ^ n := by
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, ih]
    ring

theorem recurrence_second_order_four_mul (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 2 * a (n + 1) + 3 * a n) (n : ℕ) : 4 * a n = 3 ^ n - (-1) ^ n := by
  have key : ∀ n : ℕ, 4 * a n = 3 ^ n - (-1) ^ n ∧ 4 * a (n+1) = 3 ^ (n+1) - (-1) ^ (n+1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨ih2, ?_⟩
      rw [show k + 1 + 1 = k + 2 from rfl, h k]
      linear_combination 2 * ih2 + 3 * ih1
  exact (key n).1

theorem recurrence_double_add_two_pow (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 2 ^ n) (n : ℕ) : 2 * a n = n * 2 ^ n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, pow_succ]
    nlinarith [ih]

theorem recurrence_ratio_inv_succ (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = ((n : ℝ) + 1) / ((n : ℝ) + 2) * a n) (n : ℕ) : a n = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    push_cast
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

theorem recurrence_add_succ_factorial (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n + 1) * Nat.factorial (n + 1)) (n : ℕ) : a n + 1 = Nat.factorial (n + 1) := by
  induction n with
  | zero =>
    simp [h0]
  | succ n ih =>
    rw [h n, Nat.factorial_succ (n+1)]
    nlinarith [ih]

theorem tendsto_affine_recurrence (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = a n / 2 + 1) : Filter.Tendsto a Filter.atTop (nhds 2) := by
  have h2 : ∀ n, a n = 2 + (a 0 - 2) * (1/2:ℝ)^n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [h k, ih, pow_succ]
      ring
  have h3 : Filter.Tendsto (fun n : ℕ => (1/2:ℝ)^n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h4 := (h3.const_mul (a 0 - 2)).const_add 2
  rw [mul_zero, add_zero] at h4
  exact h4.congr (fun n => (h2 n).symm)

theorem recurrence_newton_sqrt_two (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = (a n + 2 / a n) / 2) (n : ℕ) : 2 ≤ a (n + 1) ^ 2 := by
  have pos : ∀ n, 0 < a n := by
    intro n
    induction n with
    | zero => rw [h0]; norm_num
    | succ k ih =>
      rw [h k]
      have : 0 < 2 / a k := by positivity
      linarith
  have hx := pos n
  rw [h n]
  have key : ((a n + 2 / a n) / 2) ^ 2 - 2 = ((a n - 2 / a n) / 2) ^ 2 := by
    field_simp
    ring
  nlinarith [sq_nonneg ((a n - 2 / a n) / 2)]

theorem three_dvd_cube_add_two_mul (n : ℤ) : (3 : ℤ) ∣ n ^ 3 + 2 * n := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h
  · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    subst hk
    exact ⟨9 * k ^ 3 + 2 * k, by ring⟩
  · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
    subst hk
    exact ⟨9 * k ^ 3 + 9 * k ^ 2 + 5 * k + 1, by ring⟩
  · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
    subst hk
    exact ⟨9 * k ^ 3 + 18 * k ^ 2 + 14 * k + 4, by ring⟩

theorem five_dvd_pow_five_sub_self (n : ℤ) : (5 : ℤ) ∣ n ^ 5 - n := by
  have h : ((n ^ 5 - n : ℤ) : ZMod 5) = 0 := by
    push_cast
    generalize (n : ZMod 5) = x
    revert x
    decide
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 5 - n) 5).mp h
  exact_mod_cast this

theorem eight_dvd_nine_pow_sub_one (n : ℕ) : (8 : ℤ) ∣ 9 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    have h : (9:ℤ)^n = 8*k+1 := by linarith
    refine ⟨9*k+1, ?_⟩
    rw [pow_succ, h]
    ring

theorem sum_inv_sqrt_le_two_sqrt (n : ℕ) : ∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have ha : 0 < Real.sqrt ((k:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
    have hb : 0 ≤ Real.sqrt (k:ℝ) := Real.sqrt_nonneg _
    have hab : Real.sqrt (k:ℝ) ≤ Real.sqrt ((k:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
    have ha2 : Real.sqrt ((k:ℝ)+1)^2 = (k:ℝ)+1 := Real.sq_sqrt (by positivity)
    have hb2 : Real.sqrt (k:ℝ)^2 = (k:ℝ) := Real.sq_sqrt (by positivity)
    push_cast
    have key : 1 / Real.sqrt ((k:ℝ)+1) ≤ 2 * Real.sqrt ((k:ℝ)+1) - 2 * Real.sqrt (k:ℝ) := by
      rw [div_le_iff₀ ha]
      nlinarith [sq_nonneg (Real.sqrt ((k:ℝ)+1) - Real.sqrt (k:ℝ))]
    linarith

theorem arithmetic_sequence_monotone (a : ℕ → ℝ) (d : ℝ) (hd : 0 ≤ d) (h : ∀ n, a (n + 1) = a n + d) : Monotone a := by
  apply monotone_nat_of_le_succ
  intro n
  rw [h n]
  linarith

theorem tsum_geometric_sequence (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ n, a (n + 1) = r * a n) : ∑' n : ℕ, a n = a 0 / (1 - r) := by
  have ha : ∀ n, a n = a 0 * r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [h n, ih, pow_succ]
      ring
  calc ∑' n : ℕ, a n = ∑' n : ℕ, a 0 * r ^ n := tsum_congr ha
    _ = a 0 * ∑' n : ℕ, r ^ n := tsum_mul_left
    _ = a 0 / (1 - r) := by
      rw [tsum_geometric_of_abs_lt_one hr, div_eq_mul_inv]

theorem sum_succ_mul_three_pow (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i + 1) * 3 ^ i + 3 ^ n = 2 * n * 3 ^ n + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith [ih]

theorem alternating_sum_range_two_mul_add_one (n : ℕ) : ∑ i ∈ Finset.range (2 * n + 1), ((-1 : ℤ) ^ i * (i : ℤ)) = (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (-1:ℤ)^(2*n) = 1 := by
      rw [pow_mul]; simp
    have e : 2 * (n+1) + 1 = (2*n+1) + 1 + 1 := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp only [pow_succ, h]
    push_cast
    ring

theorem geom_sum_mono (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ ∑ i ∈ Finset.range n, y ^ i := by
  apply Finset.sum_le_sum
  intro i _
  first
    | exact pow_le_pow_left₀ hx hxy i
    | gcongr

theorem sum_fib_three_mul_add_two (n : ℕ) : 2 * ∑ i ∈ Finset.range n, Nat.fib (3 * i + 2) + 1 = Nat.fib (3 * n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have e1 : 3*(k+1)+1 = (3*k+2)+2 := by ring
    have h2 := Nat.fib_add_two (n := 3*k+2)
    have h3 := Nat.fib_add_two (n := 3*k+1)
    have e2 : 3*k+2+1 = 3*k+1+2 := by ring
    have e3 : 3*k+1+1 = 3*k+2 := by ring
    rw [e1, h2, e2, h3, e3]
    omega

theorem fib_add_six_eq (n : ℕ) : Nat.fib (n + 6) = 8 * Nat.fib (n + 1) + 5 * Nat.fib n := by
  have h2 : Nat.fib (n+2) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
  have h3 : Nat.fib (n+3) = Nat.fib (n+1) + Nat.fib (n+2) := Nat.fib_add_two (n := n+1)
  have h4 : Nat.fib (n+4) = Nat.fib (n+2) + Nat.fib (n+3) := Nat.fib_add_two (n := n+2)
  have h5 : Nat.fib (n+5) = Nat.fib (n+3) + Nat.fib (n+4) := Nat.fib_add_two (n := n+3)
  have h6 : Nat.fib (n+6) = Nat.fib (n+4) + Nat.fib (n+5) := Nat.fib_add_two (n := n+4)
  omega

theorem recurrence_pell_ge_index (a : ℕ → ℕ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 2 * a (n + 1) + a n) (n : ℕ) : n ≤ a n := by
  have key : ∀ n, n ≤ a n ∧ n + 1 ≤ a (n + 1) := by
    intro n
    induction n with
    | zero => simp [h0, h1]
    | succ n ih =>
      obtain ⟨h2, h3⟩ := ih
      have h4 : a (n + 1 + 1) = 2 * a (n + 1) + a n := h n
      exact ⟨h3, by omega⟩
  exact (key n).1

theorem recurrence_add_geometric (a : ℕ → ℝ) (r : ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + r ^ n) (n : ℕ) : (r - 1) * a n = r ^ n - 1 := by
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, mul_add, ih]
    ring

theorem recurrence_add_half_pow (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (1 / 2 : ℝ) ^ (n + 1)) (n : ℕ) : a n = 1 - (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih, pow_succ]
    ring

theorem recurrence_double_mul_factorial (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * (n + 1) * a n) (n : ℕ) : a n = 2 ^ n * Nat.factorial n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih, Nat.factorial_succ, pow_succ]
    ring

theorem recurrence_weighted_mean_invariant (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = (a (n + 1) + a n) / 2) (n : ℕ) : 2 * a (n + 1) + a n = 2 * a 1 + a 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : a (n+1+1) = (a (n+1) + a n)/2 := h n
    linarith

theorem tendsto_arithmetic_sequence_atTop (a : ℕ → ℝ) (d : ℝ) (hd : 0 < d) (h : ∀ n, a (n + 1) = a n + d) : Filter.Tendsto a Filter.atTop Filter.atTop := by
  have h1 : ∀ n : ℕ, a n = a 0 + (n : ℝ) * d := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [h n, ih]
      push_cast
      ring
  have h2 : Filter.Tendsto (fun n : ℕ => (n : ℝ) * d) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_const hd tendsto_natCast_atTop_atTop
  have h3 : Filter.Tendsto (fun n : ℕ => a 0 + (n : ℝ) * d) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ _ h2
  have h4 : a = fun n : ℕ => a 0 + (n : ℝ) * d := funext h1
  rw [h4]
  exact h3

theorem tendsto_geometric_sequence_atTop (a : ℕ → ℝ) (r : ℝ) (hr : 1 < r) (h0 : 0 < a 0) (h : ∀ n, a (n + 1) = r * a n) : Filter.Tendsto a Filter.atTop Filter.atTop := by
  have key : ∀ n, a n = a 0 * r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [h, ih, pow_succ]; ring
  have : a = fun n => a 0 * r ^ n := funext key
  rw [this]
  exact Filter.Tendsto.const_mul_atTop h0 (tendsto_pow_atTop_atTop_of_one_lt hr)

theorem sum_two_mul_range_add (n : ℕ) : ∑ i ∈ Finset.range n, 2 * i + n = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem sum_five_mul_add_two (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (5 * i + 2) + n = 5 * n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem tendsto_telescoping_inv_sub_inv : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2))) Filter.atTop (nhds 1) := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) = 1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
      rw [this]
      ring
  have h2 : Filter.Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at h2
  exact h2.congr (fun n => (h n).symm)

theorem tsum_geometric_sq_pow (x : ℝ) (hx : |x| < 1) : ∑' n : ℕ, x ^ (2 * n) = 1 / (1 - x ^ 2) := by
  have h0 : 0 ≤ x ^ 2 := sq_nonneg x
  have h1 : x ^ 2 < 1 := by
    obtain ⟨a, b⟩ := abs_lt.mp hx
    nlinarith
  have : ∀ n : ℕ, x ^ (2 * n) = (x ^ 2) ^ n := fun n => pow_mul x 2 n
  simp_rw [this]
  rw [tsum_geometric_of_lt_one h0 h1, one_div]

theorem sum_choose_add_three_three (n : ℕ) : ∑ i ∈ Finset.range n, Nat.choose (i + 3) 3 = Nat.choose (n + 3) 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : Nat.choose (n+1+3) 4 = Nat.choose (n+3) 3 + Nat.choose (n+3) 4 :=
      Nat.choose_succ_succ (n+3) 3
    rw [h]
    omega

theorem partial_sums_monotone (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) : Monotone (fun n : ℕ => ∑ i ∈ Finset.range n, f i) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [Finset.sum_range_succ]
  linarith [hf n]

theorem geom_sum_neg_mul_one_add (x : ℝ) (n : ℕ) : (∑ i ∈ Finset.range n, (-x) ^ i) * (1 + x) = 1 - (-x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    ring

theorem recurrence_harmonic_sum (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 1 / ((n : ℝ) + 1)) (n : ℕ) : a n = ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [h n, ih, Finset.sum_range_succ]

theorem recurrence_third_order_two_pow_sub_one (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h2 : a 2 = 3) (h : ∀ n, a (n + 3) = 6 * a (n + 2) - 11 * a (n + 1) + 6 * a n) (n : ℕ) : a n = 2 ^ n - 1 := by
  have key : ∀ n, a n = 2 ^ n - 1 ∧ a (n+1) = 2 ^ (n+1) - 1 ∧ a (n+2) = 2 ^ (n+2) - 1 := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · rw [h0]; norm_num
      · rw [h1]; norm_num
      · rw [h2]; norm_num
    | succ k ih =>
      obtain ⟨e0, e1, e2⟩ := ih
      refine ⟨e1, e2, ?_⟩
      have := h k
      rw [show k + 1 + 2 = k + 3 by ring, this, e0, e1, e2]
      ring
  exact (key n).1

theorem sum_triple_succ_product_closed_form (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i + 1) * (i + 2) * (i + 3) = n * (n + 1) * (n + 2) * (n + 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem geom_sum_half_two_mul (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i = 2 * (1 - (1 / 2 : ℝ) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem geom_sum_seven_nat (n : ℕ) : 6 * ∑ i ∈ Finset.range n, 7 ^ i + 1 = 7 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    first
      | omega
      | linarith
      | nlinarith [ih]

theorem fib_add_three_add_fib_eq (n : ℕ) : Nat.fib (n + 3) + Nat.fib n = 2 * Nat.fib (n + 2) := by
  have h1 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := by
    rw [show n + 3 = (n + 1) + 2 from rfl, Nat.fib_add_two]
  have h2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  omega

theorem recurrence_add_odd_shift_sq (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n + 2 * n + 3) (n : ℕ) : a n = (n + 1) ^ 2 := by
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, ih]
    ring

theorem recurrence_triple_sub_two_real (a : ℕ → ℝ) (h0 : a 0 = 2) (h : ∀ n, a (n + 1) = 3 * a n - 2) (n : ℕ) : a n = 3 ^ n + 1 := by
  induction n with
  | zero => rw [h0]; norm_num
  | succ k ih =>
    rw [h k, ih]
    ring

theorem recurrence_half_affine_closed_form (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = a n / 2 + 1) (n : ℕ) : a n = 2 + (a 0 - 2) / 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n, ih, pow_succ]
    field_simp
    ring

theorem recurrence_square_general (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = a n ^ 2) (n : ℕ) : a n = a 0 ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h, ih, pow_succ (2:ℕ) n, pow_mul]

theorem cube_le_three_mul_sum_sq (n : ℕ) : n ^ 3 ≤ 3 * ∑ i ∈ Finset.range (n + 1), i ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    generalize (∑ i ∈ Finset.range (k + 1), i ^ 2) = S at ih ⊢
    have hk : 0 ≤ k := Nat.zero_le k
    nlinarith [ih, hk, sq_nonneg k]

theorem sum_range_reflect_sub_nat (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), (n - i) = n * (n + 1) := by
  have h := Finset.sum_range_reflect (fun i => i) (n+1)
  have h2 := Finset.sum_range_id_mul_two (n+1)
  have h' : ∑ i ∈ Finset.range (n+1), (n - i) = ∑ i ∈ Finset.range (n+1), i := by
    calc ∑ i ∈ Finset.range (n+1), (n - i)
        = ∑ j ∈ Finset.range (n+1), (fun i => i) (n+1-1-j) :=
          Finset.sum_congr rfl (fun i _ => by simp)
      _ = _ := h
  rw [h', mul_comm, h2, Nat.add_sub_cancel, mul_comm]

theorem double_sum_mul_range_real (n : ℕ) : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (i : ℝ) * (j : ℝ) = ((n : ℝ) * ((n : ℝ) - 1) / 2) ^ 2 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, (i : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [← Finset.sum_mul_sum, h n]
  ring

theorem sum_inner_range_id_eq_choose_three (n : ℕ) : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (i + 1), j = Nat.choose (n + 1) 3 := by
  induction n with
  | zero => simp <;> decide
  | succ n ih =>
    have h : Nat.choose (n+1+1) 3 = Nat.choose (n+1) 2 + Nat.choose (n+1) 3 :=
      Nat.choose_succ_succ _ _
    have h2 : ∑ j ∈ Finset.range (n+1), j = Nat.choose (n+1) 2 := by
      rw [Finset.sum_range_id, Nat.choose_two_right]
    rw [Finset.sum_range_succ, ih, h2]
    omega

theorem seven_dvd_three_pow_add_two_pow (n : ℕ) : (7 : ℤ) ∣ 3 ^ (2 * n + 1) + 2 ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    have h1 : (3:ℤ)^(2*(n+1)+1) = 3^(2*n+1)*9 := by
      rw [show 2*(n+1)+1 = (2*n+1)+2 by ring, pow_add]
      norm_num
    have h2 : (2:ℤ)^(n+1+2) = 2^(n+2)*2 := by
      rw [show n+1+2 = (n+2)+1 by ring, pow_succ]
    rw [h1, h2]
    exact ⟨2*k + 3^(2*n+1), by linarith⟩

theorem one_thirty_three_dvd_eleven_pow_add_twelve_pow (n : ℕ) : (133 : ℤ) ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : (11:ℤ)^(n+1+2) + 12^(2*(n+1)+1) = 11*(11^(n+2) + 12^(2*n+1)) + 133*12^(2*n+1) := by
      ring
    rw [h]
    exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_right _ _)

theorem fifteen_dvd_sixteen_pow_sub_one (n : ℕ) : (15 : ℤ) ∣ 16 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨16 * k + 1, by rw [pow_succ]; linarith⟩

theorem three_dvd_seven_pow_add_two (n : ℕ) : (3 : ℤ) ∣ 7 ^ n + 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨7 * k - 4, by rw [pow_succ]; linarith⟩

theorem prod_one_add_inv_gap_two (n : ℕ) : ∏ i ∈ Finset.range n, (1 + 1 / (((i : ℝ) + 1) * ((i : ℝ) + 3))) = 2 * ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (k : ℝ) + 3 ≠ 0 := by positivity
    have h4 : (k : ℝ) + 1 + 2 ≠ 0 := by positivity
    field_simp
    ring

theorem recurrence_sqrt_two_monotone (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = Real.sqrt (2 + a n)) (n : ℕ) : a n ≤ a (n + 1) := by
  induction n with
  | zero =>
    have h1 : a 1 = Real.sqrt (2 + a 0) := h 0
    rw [h0]
    show (0:ℝ) ≤ a 1
    rw [h1]
    exact Real.sqrt_nonneg _
  | succ n ih =>
    calc a (n+1) = Real.sqrt (2 + a n) := h n
      _ ≤ Real.sqrt (2 + a (n+1)) := Real.sqrt_le_sqrt (by linarith)
      _ = a (n+1+1) := (h (n+1)).symm

theorem recurrence_sum_of_previous (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = ∑ i ∈ Finset.range (n + 1), a i) (n : ℕ) : a (n + 1) = 2 ^ n := by
  induction n with
  | zero =>
    rw [h 0]
    simp [h0]
  | succ n ih =>
    rw [h (n+1), Finset.sum_range_succ, ← h n, ih]
    ring

theorem recurrence_period_six (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = a (n + 1) - a n) (n : ℕ) : a (n + 6) = a n := by
  have h3 : ∀ m, a (m+3) = -a m := by
    intro m
    have h1 : a (m+3) = a (m+2) - a (m+1) := h (m+1)
    have h2 : a (m+2) = a (m+1) - a m := h m
    linarith
  have h4 : a (n+6) = -a (n+3) := h3 (n+3)
  have h5 := h3 n
  linarith

theorem recurrence_add_sq_real (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n : ℝ) ^ 2) (n : ℕ) : 6 * a n = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n]
    push_cast
    linear_combination 6 * ih / 6 * 1

theorem recurrence_factorial_affine (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = (n + 1) * a n + n) (n : ℕ) : a n + 1 = Nat.factorial n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, Nat.factorial_succ, ← ih]
    ring

theorem recurrence_ratio_succ_succ (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = ((n : ℝ) + 2) / ((n : ℝ) + 1) * a n) (n : ℕ) : a n = (n : ℝ) + 1 := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((n : ℝ) + 2) / ((n : ℝ) + 1) * ((n : ℝ) + 1) = (n : ℝ) + 2 := by
      field_simp
    rw [h n, ih, h2]
    push_cast
    ring

theorem recurrence_fibonacci_partial_sum (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = a (n + 1) + a n) (n : ℕ) : ∑ i ∈ Finset.range n, a i = a (n + 1) - a 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have := h k
    linarith

theorem golden_ratio_pow_fib (n : ℕ) : ((1 + Real.sqrt 5) / 2) ^ (n + 1) = (Nat.fib (n + 1) : ℝ) * ((1 + Real.sqrt 5) / 2) + (Nat.fib n : ℝ) := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h : ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + Real.sqrt 5) / 2 + 1 := by
    linear_combination (1/4) * hs
  induction n with
  | zero => simp
  | succ n ih =>
    have hf : (Nat.fib (n+2) : ℝ) = Nat.fib n + Nat.fib (n+1) := by
      rw [Nat.fib_add_two]; push_cast; ring
    rw [pow_succ, ih, hf]
    linear_combination (Nat.fib (n+1) : ℝ) * h

theorem sum_sq_mul_two_pow_int (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℤ) ^ 2 * 2 ^ i = ((n : ℤ) ^ 2 - 4 * (n : ℤ) + 6) * 2 ^ n - 6 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [pow_succ]
    ring

theorem sum_Ico_id_two_mul_real (m n : ℕ) (h : m ≤ n) : 2 * ∑ i ∈ Finset.Ico m n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) - (m : ℝ) * ((m : ℝ) - 1) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn, mul_add, ih]
    push_cast
    ring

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
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

theorem one_add_sum_le_prod_one_add (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) : 1 + ∑ i ∈ Finset.range n, f i ≤ ∏ i ∈ Finset.range n, (1 + f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hS : 0 ≤ ∑ i ∈ Finset.range n, f i := Finset.sum_nonneg (fun i _ => hf i)
    have h1 := hf n
    have h2 : 0 ≤ (∏ i ∈ Finset.range n, (1 + f i)) - 1 := by linarith
    have h3 := mul_nonneg h2 h1
    nlinarith

theorem geom_sum_two_mul_split (x : ℝ) (n : ℕ) : ∑ i ∈ Finset.range (2 * n), x ^ i = (1 + x) * ∑ i ∈ Finset.range n, x ^ (2 * i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    rw [h]
    simp only [Finset.sum_range_succ]
    rw [ih]
    ring

theorem alternating_sum_succ_range_two_mul (n : ℕ) : ∑ i ∈ Finset.range (2 * n), ((-1 : ℤ) ^ i * ((i : ℤ) + 1)) = -(n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 2*(n+1) = 2*n+1+1 := by ring
    have h2 : ((-1:ℤ)^(2*n)) = 1 := by
      rw [pow_mul]; simp
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih, pow_succ, h2]
    push_cast
    ring

theorem tendsto_prod_one_sub_inv_add_two : Filter.Tendsto (fun n : ℕ => ∏ i ∈ Finset.range n, (1 - 1 / ((i : ℝ) + 2))) Filter.atTop (nhds 0) := by
  have h : ∀ n : ℕ, ∏ i ∈ Finset.range n, (1 - 1 / ((i : ℝ) + 2)) = 1 / ((n:ℝ)+1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih]
      push_cast
      have h1 : (k:ℝ)+1 ≠ 0 := by positivity
      have h2 : (k:ℝ)+2 ≠ 0 := by positivity
      have h3 : (k:ℝ)+1+1 ≠ 0 := by positivity
      field_simp <;> ring
  rw [show (fun n : ℕ => ∏ i ∈ Finset.range n, (1 - 1 / ((i : ℝ) + 2))) = fun n : ℕ => 1 / ((n:ℝ)+1) from funext h]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

theorem summable_geometric_recurrence (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ n, a (n + 1) = r * a n) : Summable a := by
  have key : ∀ n, a n = a 0 * r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [h, ih]; ring
  have : a = fun n => a 0 * r ^ n := funext key
  rw [this]
  exact (summable_geometric_of_abs_lt_one hr).mul_left (a 0)

theorem one_add_mul_add_choose_le_one_add_pow (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : 1 + (n : ℝ) * x + ((n : ℝ) * ((n : ℝ) - 1) / 2) * x ^ 2 ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : (0:ℝ) ≤ (k:ℝ)*((k:ℝ)-1) := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp
      · have : (1:ℝ) ≤ k := by exact_mod_cast h
        nlinarith
    have h2 : 0 ≤ (k:ℝ)*((k:ℝ)-1)/2 * x^3 :=
      mul_nonneg (div_nonneg h1 (by norm_num)) (pow_nonneg hx 3)
    push_cast
    calc 1 + ((k:ℝ)+1) * x + (((k:ℝ)+1) * (((k:ℝ)+1) - 1) / 2) * x ^ 2
        ≤ (1 + x) * (1 + (k:ℝ) * x + ((k:ℝ) * ((k:ℝ) - 1) / 2) * x ^ 2) := by
          nlinarith [h2]
      _ ≤ (1 + x) * (1 + x) ^ k :=
          mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (1 + x) ^ (k + 1) := by ring

theorem arithmetic_sequence_even_subsequence (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : a (2 * (n + 1)) = a (2 * n) + 2 * d := by
  have e : 2 * (n + 1) = (2 * n + 1) + 1 := by ring
  rw [e, h (2*n+1), h (2*n)]
  ring

theorem arithmetic_sequence_injective (a : ℕ → ℝ) (d : ℝ) (hd : d ≠ 0) (h : ∀ n, a (n + 1) = a n + d) : Function.Injective a := by
  have hf : ∀ n : ℕ, a n = a 0 + n * d := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [h n, ih]
      push_cast
      ring
  intro m n hmn
  rw [hf m, hf n] at hmn
  have h1 : (m : ℝ) * d = n * d := by linarith
  have h2 : (m : ℝ) = n := mul_right_cancel₀ hd h1
  exact_mod_cast h2

theorem geometric_sequence_double_length_sum (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : ∑ i ∈ Finset.range (2 * n), a i = (1 + r ^ n) * ∑ i ∈ Finset.range n, a i := by
  have ha : ∀ k x, a (k + x) = r^k * a x := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show k + 1 + x = (k + x) + 1 by omega, h, ih]
      ring
  have hs : ∑ x ∈ Finset.range n, a (n + x) = r^n * ∑ x ∈ Finset.range n, a x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _ => ha n x)
  rw [two_mul, Finset.sum_range_add, hs]
  ring

theorem recurrence_second_order_unique (p q : ℝ) (a b : ℕ → ℝ) (ha : ∀ n, a (n + 2) = p * a (n + 1) + q * a n) (hb : ∀ n, b (n + 2) = p * b (n + 1) + q * b n) (h0 : a 0 = b 0) (h1 : a 1 = b 1) (n : ℕ) : a n = b n := by
  have key : ∀ n, a n = b n ∧ a (n+1) = b (n+1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [ha k, hb k, ih.1, ih.2]
  exact (key n).1

theorem recurrence_add_succ_cube (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n + 1) ^ 3) (n : ℕ) : 4 * a n = n ^ 2 * (n + 1) ^ 2 := by
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k]
    nlinarith [ih]

theorem recurrence_one_add_inv_fib_ratio (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 1 + 1 / a n) (n : ℕ) : a n = (Nat.fib (n + 2) : ℝ) / (Nat.fib (n + 1) : ℝ) := by
  induction n with
  | zero =>
    rw [h0]
    norm_num
  | succ n ih =>
    have hp1 : (0:ℝ) < (Nat.fib (n+1) : ℝ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
    have hp2 : (0:ℝ) < (Nat.fib (n+2) : ℝ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
    have hn : Nat.fib (n+3) = Nat.fib (n+1) + Nat.fib (n+2) := by
      rw [show n+3 = (n+1)+2 from rfl, Nat.fib_add_two]
    have hfib : (Nat.fib (n+3) : ℝ) = (Nat.fib (n+1) : ℝ) + (Nat.fib (n+2) : ℝ) := by
      exact_mod_cast hn
    rw [h n, ih]
    show 1 + 1 / ((Nat.fib (n+2) : ℝ) / (Nat.fib (n+1) : ℝ)) = (Nat.fib (n+3) : ℝ) / (Nat.fib (n+2) : ℝ)
    rw [one_div_div, hfib]
    field_simp
    try ring

theorem recurrence_div_succ_factorial (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = a n / ((n : ℝ) + 1)) (n : ℕ) : a n * (Nat.factorial n : ℝ) = a 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    calc a (n + 1) * ((n + 1).factorial : ℝ)
        = (a n / ((n : ℝ) + 1)) * (((n : ℝ) + 1) * (n.factorial : ℝ)) := by
          rw [h n, Nat.factorial_succ]
          push_cast
          ring
      _ = a n * (n.factorial : ℝ) := by
          field_simp
      _ = a 0 := ih

theorem recurrence_sum_increments (a b : ℕ → ℝ) (h : ∀ n, a (n + 1) = a n + b n) (n : ℕ) : a n = a 0 + ∑ i ∈ Finset.range n, b i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [h k, ih, Finset.sum_range_succ]
    ring

theorem recurrence_prod_multipliers (a c : ℕ → ℝ) (h : ∀ n, a (n + 1) = c n * a n) (n : ℕ) : a n = a 0 * ∏ i ∈ Finset.range n, c i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n, Finset.prod_range_succ, ih]
    ring

theorem geometric_sequence_even_subsequence (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : a (2 * (n + 1)) = r ^ 2 * a (2 * n) := by
  have e : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
  rw [e, h, h]
  ring

theorem sum_range_two_mul_div_two_add (n : ℕ) : ∑ i ∈ Finset.range (2 * n), i / 2 + n = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : (2 * k) / 2 = k := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    rw [h1, h2]
    nlinarith [ih]

theorem tsum_succ_mul_geometric_half : ∑' n : ℕ, ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n = 4 := by
  have h1 : HasSum (fun n : ℕ => (n : ℝ) * (1/2 : ℝ)^n) ((1/2 : ℝ) / (1 - 1/2)^2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num)
  have h2 : HasSum (fun n : ℕ => (1/2 : ℝ)^n) (1 - 1/2 : ℝ)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have h4 : HasSum (fun n : ℕ => ((n : ℝ) + 1) * (1/2 : ℝ)^n) 4 := by
    have := h1.add h2
    convert this using 1
    · funext n; ring
    · norm_num
  exact h4.tsum_eq

theorem tsum_geometric_neg_argument (x : ℝ) (hx : |x| < 1) : ∑' n : ℕ, (-x) ^ n = 1 / (1 + x) := by
  have h : |(-x)| < 1 := by rwa [abs_neg]
  rw [tsum_geometric_of_abs_lt_one h, sub_neg_eq_add, one_div]

theorem sum_choose_mul_neg_two_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (-2 : ℤ) ^ i * (Nat.choose n i : ℤ) = (-1) ^ n := by
  rw [show (-1 : ℤ) ^ n = (-2 + 1) ^ n by norm_num, add_pow]
  apply Finset.sum_congr rfl
  intro i _
  simp

end FiniteSums
