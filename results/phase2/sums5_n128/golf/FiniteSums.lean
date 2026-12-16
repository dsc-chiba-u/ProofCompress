import Mathlib

namespace FiniteSums

theorem sum_range_id_mul_two (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by rw [mul_comm, Finset.sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]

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

theorem geom_sum_two_nat (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n := by
  induction n <;> simp [Finset.sum_range_succ, pow_succ] <;> omega

theorem geom_sum_three_nat (n : ℕ) : ∑ i ∈ Finset.range n, 2 * 3 ^ i + 1 = 3 ^ n := by
  induction n <;> simp_all [Finset.sum_range_succ, pow_succ] <;> omega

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

theorem recurrence_arithmetic_closed_form (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : a n = a 0 + (n : ℝ) * d := by
  induction n <;> simp [*, add_mul, add_assoc]

theorem recurrence_affine_closed_form (a : ℕ → ℝ) (r c : ℝ) (hr : r ≠ 1) (h : ∀ n, a (n + 1) = r * a n + c) (n : ℕ) : a n = r ^ n * (a 0 - c / (1 - r)) + c / (1 - r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h, ih]
    field_simp [sub_ne_zero.2 hr.symm]
    ring

theorem recurrence_factorial (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = (n + 1) * a n) (n : ℕ) : a n = Nat.factorial n := by
  induction n <;> simp [*, Nat.factorial_succ]

theorem sum_succ_mul_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) * 2 ^ i + 2 ^ n = n * 2 ^ n + 1 := by
  induction n <;> simp [Finset.sum_range_succ, pow_succ] at * <;> nlinarith

theorem sum_sqrt_telescoping (n : ℕ) : ∑ i ∈ Finset.range n, (Real.sqrt ((i : ℝ) + 1) - Real.sqrt (i : ℝ)) = Real.sqrt (n : ℝ) := by simpa using Finset.sum_range_sub (fun i : ℕ => Real.sqrt i) n

theorem alternating_sum_odd_numbers (n : ℕ) : ∑ i ∈ Finset.range n, ((-1 : ℤ) ^ i * (2 * (i : ℤ) + 1)) = (-1) ^ (n + 1) * (n : ℤ) := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> ring

theorem prod_one_add_inv_succ (n : ℕ) : ∏ i ∈ Finset.range n, (1 + 1 / ((i : ℝ) + 1)) = (n : ℝ) + 1 := by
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

theorem geom_sum_four_nat (n : ℕ) : 3 * ∑ i ∈ Finset.range n, 4 ^ i + 1 = 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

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

theorem recurrence_three_mul_add_two_pow (a : ℕ → ℤ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 3 * a n + 2 ^ n) (n : ℕ) : a n = 2 * 3 ^ n - 2 ^ n := by
  induction n <;> simp [*, pow_succ] <;> ring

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

theorem sum_succ_mul_factorial_succ (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) * Nat.factorial (i + 1) + 1 = Nat.factorial (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ (n+1)]
    nlinarith

theorem sum_succ_cubes_four_mul (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i + 1) ^ 3 = n ^ 2 * (n + 1) ^ 2 := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem sum_choose_succ_two_eq_choose_three (n : ℕ) : ∑ i ∈ Finset.range n, Nat.choose (i + 1) 2 = Nat.choose (n + 1) 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : (n+1+1).choose 3 = (n+1).choose 2 + (n+1).choose 3 := Nat.choose_succ_succ _ _
    omega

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

theorem prod_two_mul_succ_eq_two_pow_mul_factorial (n : ℕ) : ∏ i ∈ Finset.range n, (2 * (i + 1)) = 2 ^ n * Nat.factorial n := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_range_add_one_eq_factorial]

theorem recurrence_triple_add_two (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 3 * a n + 2) (n : ℕ) : a n + 1 = 3 ^ n := by
  induction n <;> simp [*, pow_succ] <;> omega

theorem recurrence_add_mul_succ_cube (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + n * (n + 1)) (n : ℕ) : 3 * a n + n = n ^ 3 := by
  induction n <;> simp [h, h0] <;> nlinarith

theorem recurrence_two_pow_sub_one (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 3 * a (n + 1) - 2 * a n) (n : ℕ) : a n = 2 ^ n - 1 := by
  have key : ∀ n : ℕ, a n = 2 ^ n - 1 ∧ a (n+1) = 2 ^ (n+1) - 1 := fun n => by
    induction n with
    | zero => norm_num [h0, h1]
    | succ n ih =>
      exact ⟨ih.2, by linear_combination (h n : a (n+1+1) = 3 * a (n+1) - 2 * a n) + 3 * ih.2 - 2 * ih.1⟩
  exact (key n).1

theorem recurrence_inv_two_sub (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 1 / (2 - a n)) (n : ℕ) : a n = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have hn : (n:ℝ) + 1 ≠ 0 := by positivity
    rw [h, ih, show (2:ℝ) - n/(n+1) = (n+2)/(n+1) by field_simp; ring, one_div_div]
    push_cast
    ring

theorem arithmetic_sequence_partial_sum_two_mul (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : 2 * ∑ i ∈ Finset.range n, a i = (n : ℝ) * (2 * a 0 + ((n : ℝ) - 1) * d) := by
  have hform : ∀ i : ℕ, a i = a 0 + (i : ℝ) * d := fun i => by
    induction i <;> simp [h, *] <;> ring
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, hform k]
    push_cast
    ring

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

theorem fib_add_four_add_fib (n : ℕ) : Nat.fib (n + 4) + Nat.fib n = 3 * Nat.fib (n + 2) := by simp [Nat.fib_add_two]; omega

theorem fib_two_mul_add_two_add_sq (n : ℕ) : Nat.fib (2 * n + 2) + Nat.fib n ^ 2 = Nat.fib (n + 2) ^ 2 := by rw [Nat.fib_two_mul_add_two, Nat.fib_add_two]; ring

theorem four_dvd_five_pow_sub_one (n : ℕ) : (4 : ℤ) ∣ 5 ^ n - 1 := by simpa using sub_dvd_pow_sub_pow (5:ℤ) 1 n

theorem seven_dvd_eight_pow_sub_one (n : ℕ) : (7 : ℤ) ∣ 8 ^ n - 1 := by simpa using sub_dvd_pow_sub_pow (8:ℤ) 1 n

theorem two_dvd_int_mul_succ (n : ℤ) : (2 : ℤ) ∣ n * (n + 1) := (Int.even_mul_succ_self n).two_dvd

theorem sum_choose_mul_three_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), Nat.choose n i * 3 ^ i = 4 ^ n := by simpa [mul_comm] using (add_pow (3:ℕ) 1 n).symm

theorem sum_Icc_cubes_closed_form (n : ℕ) : 4 * ∑ i ∈ Finset.Icc 1 n, i ^ 3 = n ^ 2 * (n + 1) ^ 2 := by
  induction n <;> simp_all [Finset.sum_Icc_succ_top, mul_add]
  ring

theorem sum_range_sq_real_pred (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem sum_range_cubes_real_pred (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) ^ 3 = ((n : ℝ) * ((n : ℝ) - 1) / 2) ^ 2 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem card_le_geom_sum_of_one_le (x : ℝ) (h : 1 ≤ x) (n : ℕ) : (n : ℝ) ≤ ∑ i ∈ Finset.range n, x ^ i := by
  simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) => one_le_pow₀ (n := i) h

theorem sum_inv_sqrt_add_sqrt (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (Real.sqrt ((i : ℝ) + 1) + Real.sqrt (i : ℝ)) = Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [← eq_sub_iff_add_eq', div_eq_iff (by positivity)]
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg k : (0:ℝ) ≤ k), Real.sq_sqrt (by positivity : (0:ℝ) ≤ k+1)]

theorem sum_arithmetic_int_two_mul (a d : ℤ) (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (a + d * (i : ℤ)) = (n : ℤ) * (2 * a + d * ((n : ℤ) - 1)) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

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

theorem recurrence_inv_one_add_two_mul (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n / (1 + 2 * a n)) (n : ℕ) : a n = 1 / (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    push_cast
    field_simp <;> ring

theorem recurrence_add_cube_difference (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 3 * n ^ 2 + 3 * n + 1) (n : ℕ) : a n = n ^ 3 := by induction n <;> simp [*] <;> ring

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

theorem sixty_four_dvd_nine_pow_sub_linear (n : ℕ) : (64 : ℤ) ∣ 9 ^ n - 8 * (n : ℤ) - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨9 * m + k, by push_cast; linear_combination 9 * hm⟩

theorem arithmetic_sequence_block_sum (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (m n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), a (m + i) = ((n : ℝ) + 1) * (a m + a (m + n)) := by
  have hc : ∀ k : ℕ, a (m + k) = a m + k * d := fun k => by
    induction k <;> simp [← add_assoc, h, *] <;> ring
  simp only [hc]
  induction n with
  | zero => simp <;> ring
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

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

theorem two_pow_mul_factorial_le_factorial_two_mul (n : ℕ) : 2 ^ n * Nat.factorial n ≤ Nat.factorial (2 * n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by ring]
    simp only [Nat.factorial_succ, pow_succ]
    nlinarith [Nat.mul_le_mul_left (2*k+2) ih, Nat.zero_le (k*k*(2*k).factorial), Nat.zero_le (k*(2*k).factorial)]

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

theorem tsum_nat_mul_geometric_half : ∑' n : ℕ, (n : ℝ) * (1 / 2 : ℝ) ^ n = 2 := by
  rw [tsum_coe_mul_geometric_of_norm_lt_one (r := (1/2:ℝ)) (by norm_num [Real.norm_eq_abs, abs_of_pos])]
  norm_num

theorem three_dvd_fib_four_mul (n : ℕ) : 3 ∣ Nat.fib (4 * n) := Nat.fib_dvd 4 (4 * n) (dvd_mul_right 4 n)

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

theorem recurrence_second_order_four_mul (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 2 * a (n + 1) + 3 * a n) (n : ℕ) : 4 * a n = 3 ^ n - (-1) ^ n := by
  have key : ∀ n : ℕ, 4 * a n = 3 ^ n - (-1) ^ n ∧ 4 * a (n+1) = 3 ^ (n+1) - (-1) ^ (n+1) := by
    intro n
    induction n with
    | zero => norm_num [h0, h1]
    | succ k ih =>
      exact ⟨ih.2, by rw [show k + 1 + 1 = k + 2 from rfl, h k]; linear_combination 2 * ih.2 + 3 * ih.1⟩
  exact (key n).1

theorem recurrence_ratio_inv_succ (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = ((n : ℝ) + 1) / ((n : ℝ) + 2) * a n) (n : ℕ) : a n = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [h n, ih]; push_cast; field_simp <;> ring

theorem three_dvd_cube_add_two_mul (n : ℤ) : (3 : ℤ) ∣ n ^ 3 + 2 * n := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rw [Int.dvd_iff_emod_eq_zero, Int.add_emod, pow_succ, pow_two, Int.mul_emod, Int.mul_emod n, Int.mul_emod 2]
  rcases h with h | h | h <;> simp [h]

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

theorem alternating_sum_range_two_mul_add_one (n : ℕ) : ∑ i ∈ Finset.range (2 * n + 1), ((-1 : ℤ) ^ i * (i : ℤ)) = (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [pow_succ, pow_mul] <;> ring

theorem geom_sum_mono (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ ∑ i ∈ Finset.range n, y ^ i := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ hx hxy i

theorem fib_add_six_eq (n : ℕ) : Nat.fib (n + 6) = 8 * Nat.fib (n + 1) + 5 * Nat.fib n := by
  simp only [Nat.fib_add_two]; ring

theorem recurrence_add_half_pow (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (1 / 2 : ℝ) ^ (n + 1)) (n : ℕ) : a n = 1 - (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih]
    ring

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

theorem recurrence_harmonic_sum (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 1 / ((n : ℝ) + 1)) (n : ℕ) : a n = ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) := by
  induction n <;> simp [*, Finset.sum_range_succ]

theorem geom_sum_seven_nat (n : ℕ) : 6 * ∑ i ∈ Finset.range n, 7 ^ i + 1 = 7 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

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

theorem prod_one_add_inv_gap_two (n : ℕ) : ∏ i ∈ Finset.range n, (1 + 1 / (((i : ℝ) + 1) * ((i : ℝ) + 3))) = 2 * ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp
    ring

theorem recurrence_sum_of_previous (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = ∑ i ∈ Finset.range (n + 1), a i) (n : ℕ) : a (n + 1) = 2 ^ n := by
  induction n with
  | zero => rw [h]; simp [h0]
  | succ n ih => rw [h, Finset.sum_range_succ, ← h, ih]; ring

theorem recurrence_factorial_affine (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = (n + 1) * a n + n) (n : ℕ) : a n + 1 = Nat.factorial n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, Nat.factorial_succ, ← ih]
    ring

theorem recurrence_fibonacci_partial_sum (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = a (n + 1) + a n) (n : ℕ) : ∑ i ∈ Finset.range n, a i = a (n + 1) - a 1 := by
  induction n with
  | zero => simp
  | succ k ih => linarith [Finset.sum_range_succ a k, h k]

theorem sum_Icc_inv_mul_succ (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / ((i : ℝ) * ((i : ℝ) + 1)) = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    field_simp
    ring

theorem alternating_sum_succ_range_two_mul (n : ℕ) : ∑ i ∈ Finset.range (2 * n), ((-1 : ℤ) ^ i * ((i : ℤ) + 1)) = -(n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [pow_succ, pow_mul] <;> ring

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

theorem arithmetic_sequence_injective (a : ℕ → ℝ) (d : ℝ) (hd : d ≠ 0) (h : ∀ n, a (n + 1) = a n + d) : Function.Injective a := by
  have hf : ∀ n : ℕ, a n = a 0 + n * d := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [h, ih]; push_cast; ring
  intro m n hmn
  rw [hf m, hf n] at hmn
  exact_mod_cast mul_right_cancel₀ hd (add_left_cancel hmn)

theorem recurrence_second_order_unique (p q : ℝ) (a b : ℕ → ℝ) (ha : ∀ n, a (n + 2) = p * a (n + 1) + q * a n) (hb : ∀ n, b (n + 2) = p * b (n + 1) + q * b n) (h0 : a 0 = b 0) (h1 : a 1 = b 1) (n : ℕ) : a n = b n := by
  induction n using Nat.twoStepInduction <;> simp_all

theorem recurrence_add_succ_cube (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n + 1) ^ 3) (n : ℕ) : 4 * a n = n ^ 2 * (n + 1) ^ 2 := by
  induction n with
  | zero => simp [h0]
  | succ k ih => rw [h]; nlinarith

theorem recurrence_div_succ_factorial (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = a n / ((n : ℝ) + 1)) (n : ℕ) : a n * (Nat.factorial n : ℝ) = a 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [h, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, ← ih]
    field_simp

theorem recurrence_sum_increments (a b : ℕ → ℝ) (h : ∀ n, a (n + 1) = a n + b n) (n : ℕ) : a n = a 0 + ∑ i ∈ Finset.range n, b i := by
  induction n <;> simp [*, Finset.sum_range_succ] <;> ring

theorem tsum_succ_mul_geometric_half : ∑' n : ℕ, ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n = 4 := by
  convert ((hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num : ‖(1/2:ℝ)‖ < 1)).add (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))).tsum_eq using 1
  · congr 1; funext n; ring
  · norm_num

theorem sum_choose_mul_neg_two_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (-2 : ℤ) ^ i * (Nat.choose n i : ℤ) = (-1) ^ n := by
  rw [← (by norm_num : (-2 : ℤ) + 1 = -1), add_pow]
  simp

end FiniteSums
