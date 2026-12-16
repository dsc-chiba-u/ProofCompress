import Mathlib

namespace FiniteSums

theorem sum_range_id_double (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
  rw [mul_comm, Finset.sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]

theorem sum_first_odd_numbers_eq_square (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem six_mul_sum_squares (n : ℕ) : 6 * ∑ i ∈ Finset.range (n + 1), i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem four_mul_sum_cubes (n : ℕ) : 4 * ∑ i ∈ Finset.range (n + 1), i ^ 3 = n ^ 2 * (n + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem geom_sum_two_pow_add_one (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n := by
  induction n <;> simp_all [Finset.sum_range_succ, pow_succ] <;> omega

theorem two_mul_geom_sum_three_add_one (n : ℕ) : 2 * ∑ i ∈ Finset.range n, 3 ^ i + 1 = 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem sum_inv_consecutive_products (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = (n : ℝ) / ((n : ℝ) + 1) := by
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
    nlinarith

theorem sum_fib_sq_eq_mul (n : ℕ) : ∑ i ∈ Finset.range (n + 1), Nat.fib i ^ 2 = Nat.fib n * Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.fib_add_two]
    ring

theorem sum_fib_odd_index (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (2 * i + 1) = Nat.fib (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, mul_add, mul_one, Nat.fib_add_two]

theorem sum_fib_even_index_add_one (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (2 * i + 2) + 1 = Nat.fib (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, show 2*(n+1)+1 = 2*n+1+2 by ring, Nat.fib_add_two (n := 2*n+1),
      show 2*n+1+1 = 2*n+2 by ring]
    omega

theorem fib_cassini_int (n : ℕ) : (Nat.fib (n + 2) : ℤ) * Nat.fib n - (Nat.fib (n + 1) : ℤ) ^ 2 = (-1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [Nat.fib_add_two, Nat.cast_add] at *
    linear_combination -ih

theorem arithmetic_progression_sum_closed_form (a d : ℝ) (n : ℕ) : ∑ i ∈ Finset.range n, (a + i * d) = n * a + d * (n * (n - 1) / 2) := by
  induction n <;> simp [Finset.sum_range_succ, *]
  ring

theorem geometric_progression_sum_mul (a r : ℝ) (n : ℕ) : (r - 1) * ∑ i ∈ Finset.range n, a * r ^ i = a * (r ^ n - 1) := by rw [← Finset.mul_sum, mul_left_comm, mul_geom_sum]

theorem tsum_half_pow_succ_eq_one : ∑' n : ℕ, ((1 : ℝ) / 2) ^ (n + 1) = 1 := by
  simp only [pow_succ, tsum_mul_right, tsum_geometric_two]
  norm_num

theorem tendsto_partial_sums_half_pow : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ i) Filter.atTop (nhds 2) := hasSum_geometric_two.tendsto_sum_nat

theorem recurrence_doubling_closed_form (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * a n) (n : ℕ) : a n = 2 ^ n := by induction n <;> simp [*, pow_succ']

theorem recurrence_arithmetic_closed_form (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : a n = a 0 + n * d := by
  induction n <;> simp [*] <;> ring

theorem recurrence_affine_closed_form (a : ℕ → ℝ) (r c : ℝ) (hr : r ≠ 1) (h : ∀ n, a (n + 1) = r * a n + c) (n : ℕ) : a n = r ^ n * (a 0 - c / (1 - r)) + c / (1 - r) := by
  have h1 : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  induction n with
  | zero => simp
  | succ m ih =>
    rw [h m, ih]
    field_simp
    ring

theorem recurrence_halving_closed_form (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = a n / 2) (n : ℕ) : a n = a 0 / 2 ^ n := by
  induction n <;> simp_all [pow_succ, div_div]

theorem recurrence_two_pow_sub_one (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 1) (n : ℕ) : a n + 1 = 2 ^ n := by
  induction n <;> simp_all [pow_succ] <;> omega

theorem recurrence_odd_increments_square (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 2 * n + 1) (n : ℕ) : a n = n ^ 2 := by
  induction n <;> simp [*] <;> ring

theorem recurrence_factorial_closed_form (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = (n + 1) * a n) (n : ℕ) : a n = Nat.factorial n := by
  induction n <;> simp [*, Nat.factorial_succ]

theorem recurrence_triangular_closed_form (a : ℕ → ℕ) (h : ∀ n, a (n + 1) = a n + (n + 1)) (n : ℕ) : 2 * a n = 2 * a 0 + n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [h]; nlinarith

theorem recurrence_fibonacci_eq_fib (a : ℕ → ℕ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) (n : ℕ) : a n = Nat.fib n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [h0]
    | 1 => simp [h1]
    | k+2 => rw [h, ih k (by omega), ih (k+1) (by omega), Nat.fib_add_two, add_comm]

theorem recurrence_three_pow_sub_two_pow (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 5 * a (n + 1) - 6 * a n) (n : ℕ) : a n = 3 ^ n - 2 ^ n := by
  have key : ∀ n : ℕ, a n = 3 ^ n - 2 ^ n ∧ a (n+1) = 3 ^ (n+1) - 2 ^ (n+1) := fun n => by
    induction n with
    | zero => norm_num [h0, h1]
    | succ k ih => exact ⟨ih.2, by rw [h k, ih.1, ih.2]; ring⟩
  exact (key n).1

theorem recurrence_second_order_arithmetic (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = 2 * a (n + 1) - a n) (n : ℕ) : a n = a 0 + n * (a 1 - a 0) := by
  have key : ∀ n : ℕ, a n = a 0 + n * (a 1 - a 0) ∧ a (n+1) = a 0 + ((n:ℝ)+1) * (a 1 - a 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      exact ⟨by push_cast; exact ih.2, by
        show a (n+2) = _
        rw [h, ih.1, ih.2]
        push_cast
        ring⟩
  exact (key n).1

theorem arithmetic_sequence_sum_formula (a : ℕ → ℝ) (d : ℝ) (h : ∀ k, a (k + 1) = a k + d) (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), a i = ((n : ℝ) + 1) * (a 0 + a n) := by
  have closed : ∀ k : ℕ, a k = a 0 + (k : ℝ) * d := fun k => by
    induction k <;> simp [h, *] <;> ring
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, closed n, closed (n+1)]
    push_cast
    ring

theorem geometric_sequence_sum_formula (a : ℕ → ℝ) (r : ℝ) (h : ∀ k, a (k + 1) = r * a k) (n : ℕ) : (r - 1) * ∑ i ∈ Finset.range n, a i = a n - a 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, h n, mul_add, ih]
    ring

theorem sum_choose_hockey_stick (n k : ℕ) : ∑ i ∈ Finset.range (n + 1), i.choose k = (n + 1).choose (k + 1) := by
  induction n with
  | zero => cases k <;> simp [Nat.choose_succ_succ]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ (n + 1) k]
    ring

theorem sum_mul_choose_eq (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i * n.choose i = n * 2 ^ (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ', Finset.sum_congr rfl fun i _ => (by linarith [Nat.add_one_mul_choose_eq m i] : (i+1) * (m+1).choose (i+1) = (m+1) * m.choose i)]
    simp [← Finset.mul_sum, Nat.sum_range_choose]

theorem sum_mul_two_pow_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℤ) * 2 ^ i = ((n : ℤ) - 2) * 2 ^ n + 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem three_mul_sum_odd_squares (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * (i : ℤ) + 1) ^ 2 = n * (4 * (n : ℤ) ^ 2 - 1) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem three_mul_sum_even_squares (n : ℕ) : 3 * ∑ i ∈ Finset.range (n + 1), (2 * i) ^ 2 = 2 * n * (n + 1) * (2 * n + 1) := by
  induction n <;> simp_all [Finset.sum_range_succ, mul_add] <;> ring

theorem sum_first_even_numbers (n : ℕ) : ∑ i ∈ Finset.range (n + 1), 2 * i = n * (n + 1) := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem sum_square_differences_telescope (n : ℕ) : ∑ i ∈ Finset.range n, (((i : ℤ) + 1) ^ 2 - (i : ℤ) ^ 2) = (n : ℤ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem two_mul_sum_Icc_id (n : ℕ) : 2 * ∑ i ∈ Finset.Icc 1 n, i = n * (n + 1) := by
  induction n <;> simp [Finset.sum_Icc_succ_top, mul_add, *] <;> ring

theorem three_dvd_four_pow_sub_one (n : ℕ) : (3 : ℤ) ∣ 4 ^ n - 1 := by simpa using sub_one_dvd_pow_sub_one (4 : ℤ) n

theorem prod_one_add_inv_succ (n : ℕ) : ∏ i ∈ Finset.range n, (1 + 1 / ((i : ℝ) + 1)) = (n : ℝ) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp
    <;> ring

theorem prod_one_sub_inv_add_two (n : ℕ) : ∏ i ∈ Finset.range n, (1 - 1 / ((i : ℝ) + 2)) = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp
    ring

theorem three_mul_sum_pronic (n : ℕ) : 3 * ∑ i ∈ Finset.range (n + 1), i * (i + 1) = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem four_mul_sum_triple_products (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i + 1) * (i + 2) * (i + 3) = n * (n + 1) * (n + 2) * (n + 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem geom_sum_half_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ i = 2 - 2 * ((1 : ℝ) / 2) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

theorem alternating_sum_even_length_zero (n : ℕ) : ∑ i ∈ Finset.range (2 * n), (-1 : ℤ) ^ i = 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [pow_succ, pow_mul]

theorem alternating_sum_id_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), (-1 : ℤ) ^ i * (i : ℤ) = -(n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n+1) = 2*n+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, pow_succ, pow_mul]
    push_cast
    ring

theorem double_sum_triangular (n : ℕ) : 2 * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (i + 1), (1 : ℕ) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    ring

theorem sum_inv_odd_consecutive_products (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 3)) = (n : ℝ) / (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem sum_cubes_eq_sq_sum (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i ^ 3 = (∑ i ∈ Finset.range (n + 1), i) ^ 2 := by
  have h : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ _ (n + 1), ih]
    have h2 : 2 * (∑ i ∈ Finset.range (n + 1), i) * (n + 1) = n * (n + 1) * (n + 1) := by
      rw [h n]
    nlinarith [h2]

theorem sum_range_id_nat_div (n : ℕ) : ∑ i ∈ Finset.range n, i = n * (n - 1) / 2 := Finset.sum_range_id n

theorem thirty_mul_sum_fourth_powers (n : ℕ) : 30 * ∑ i ∈ Finset.range (n + 1), (i : ℤ) ^ 4 = (n : ℤ) * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) * (3 * (n : ℤ) ^ 2 + 3 * (n : ℤ) - 1) := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> linarith

theorem sum_succ_mul_two_pow_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, ((i : ℤ) + 1) * 2 ^ i = ((n : ℤ) - 1) * 2 ^ n + 1 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem sum_inv_triple_consecutive_products (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2) * ((i : ℝ) + 3)) = (n : ℝ) * ((n : ℝ) + 3) / (4 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem sum_sqrt_telescope (n : ℕ) : ∑ i ∈ Finset.range n, (Real.sqrt ((i : ℝ) + 1) - Real.sqrt (i : ℝ)) = Real.sqrt (n : ℝ) := by simpa using Finset.sum_range_sub (fun i : ℕ => Real.sqrt i) n

theorem sq_sum_range_le_mul_sum_sq (n : ℕ) : (∑ i ∈ Finset.range n, (i : ℝ)) ^ 2 ≤ (n : ℝ) * ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 := by simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1:ℝ)) (fun i => (i:ℝ))

theorem sum_odd_cubes_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, (2 * (i : ℤ) + 1) ^ 3 = (n : ℤ) ^ 2 * (2 * (n : ℤ) ^ 2 - 1) := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem sum_div_factorial_succ_telescope (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) / ((Nat.factorial (i + 1) : ℕ) : ℝ) = 1 - 1 / ((Nat.factorial n : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ]
    push_cast
    field_simp
    ring

theorem recurrence_add_two_pow (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 2 ^ n) (n : ℕ) : a n + 1 = 2 ^ n := by
  induction n <;> simp_all [pow_succ] <;> omega

theorem recurrence_geometric_closed_form (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : a n = a 0 * r ^ n := by
  induction n <;> simp [*, pow_succ] <;> ring

theorem recurrence_two_pow_minus_neg_one_pow (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + 2 * a n) (n : ℕ) : 3 * a n = 2 ^ n - (-1) ^ n := by
  have key : ∀ n : ℕ, 3 * a n = 2 ^ n - (-1) ^ n ∧ 3 * a (n+1) = 2 ^ (n+1) - (-1) ^ (n+1) := by
    intro n
    induction n with
    | zero => norm_num [h0, h1]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [h k]
      linarith [ih.1, ih.2, pow_succ (2:ℤ) k, pow_succ (-1:ℤ) k, pow_succ (2:ℤ) (k+1), pow_succ (-1:ℤ) (k+1)]
  exact (key n).1

theorem recurrence_lucas_closed_form (a : ℕ → ℕ) (h0 : a 0 = 2) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) (n : ℕ) : (a n : ℤ) = 2 * (Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ) := by
  induction n using Nat.twoStepInduction
  · simp [h0]
  · simp [h1, Nat.fib_add_two]
  next n h2 h3 =>
    have e0 : (Nat.fib (n+2) : ℤ) = Nat.fib n + Nat.fib (n+1) := by
      exact_mod_cast Nat.fib_add_two
    have e1 : (Nat.fib (n+1+1) : ℤ) = Nat.fib n + Nat.fib (n+1) := by
      exact_mod_cast Nat.fib_add_two
    have e2 : (Nat.fib (n+2+1) : ℤ) = Nat.fib (n+1) + Nat.fib (n+2) := by
      exact_mod_cast Nat.fib_add_two
    have e3 : (a (n+2) : ℤ) = a (n+1) + a n := by exact_mod_cast h n
    linarith

theorem recurrence_cube_increments (a : ℕ → ℤ) (h : ∀ n, a (n + 1) = a n + 3 * (n : ℤ) ^ 2 + 3 * (n : ℤ) + 1) (n : ℕ) : a n = a 0 + (n : ℤ) ^ 3 := by
  induction n <;> simp [h, *] <;> ring

theorem recurrence_inv_add_one (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n / (1 + a n)) (n : ℕ) : a n = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih]
    push_cast
    field_simp
    <;> ring

theorem recurrence_squaring_double_exponential (a : ℕ → ℕ) (h0 : a 0 = 2) (h : ∀ n, a (n + 1) = a n ^ 2) (n : ℕ) : a n = 2 ^ (2 ^ n) := by
  induction n <;> simp [*, pow_succ, pow_mul]

theorem arithmetic_sequence_mean (a : ℕ → ℝ) (d : ℝ) (h : ∀ k, a (k + 1) = a k + d) (k : ℕ) : a k + a (k + 2) = 2 * a (k + 1) := by linarith [h k, (h (k+1) : a (k+2) = _)]

theorem geometric_sequence_mean_sq (a : ℕ → ℝ) (r : ℝ) (h : ∀ k, a (k + 1) = r * a k) (k : ℕ) : a k * a (k + 2) = a (k + 1) ^ 2 := by
  rw [(h (k+1) : a (k+2) = _), h k]
  ring

theorem prod_one_sub_inv_sq_add_two (n : ℕ) : ∏ i ∈ Finset.range n, (1 - 1 / ((i : ℝ) + 2) ^ 2) = ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp
    ring

theorem sum_choose_diagonal_hockey_stick (n m : ℕ) : ∑ i ∈ Finset.range (m + 1), (n + i).choose i = (n + m + 1).choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    exact (Nat.choose_succ_succ _ _).symm

theorem sum_choose_mul_two_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), n.choose i * 2 ^ i = 3 ^ n := by
  rw [show (3:ℕ)^n = (2+1)^n by norm_num, add_pow]
  simp [mul_comm]

theorem sum_range_choose_two (n : ℕ) : ∑ i ∈ Finset.range n, i.choose 2 = n.choose 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    exact (add_comm _ _).trans (Nat.choose_succ_succ n 2).symm

theorem nine_dvd_four_pow_add_six_mul_sub_one (n : ℕ) : (9 : ℤ) ∣ 4 ^ n + 6 * (n : ℤ) - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

theorem two_pow_le_factorial_succ (n : ℕ) : 2 ^ n ≤ Nat.factorial (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul (by omega) ih

theorem sum_half_pow_succ_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ (i + 1) = 1 - ((1 : ℝ) / 2) ^ n := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> ring

theorem tsum_geometric_third : ∑' n : ℕ, ((1 : ℝ) / 3) ^ n = 3 / 2 := by
  rw [tsum_geometric_of_lt_one] <;> norm_num

theorem tsum_mul_half_pow : ∑' n : ℕ, (n : ℝ) * ((1 : ℝ) / 2) ^ n = 2 := by
  rw [tsum_coe_mul_geometric_of_norm_lt_one (r := (1/2:ℝ)) (by norm_num)]; norm_num

theorem tsum_inv_consecutive_products : ∑' n : ℕ, (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) = 1 := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1:ℝ)/(((i:ℝ)+1)*((i:ℝ)+2)) = 1 - 1/((n:ℝ)+1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  refine ((hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity) 1).mpr ?_).tsum_eq
  have h3 := (tendsto_const_nhds (x := (1:ℝ)) (f := Filter.atTop (α := ℕ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [sub_zero] at h3
  exact h3.congr fun n => (h n).symm

theorem two_mul_alternating_sum_sq (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (i : ℤ) ^ 2 = (-1) ^ n * ((n : ℤ) * ((n : ℤ) + 1)) := by
  induction n <;> simp_all [Finset.sum_range_succ, mul_add] <;> ring

theorem sum_range_two_mul_split (f : ℕ → ℝ) (n : ℕ) : ∑ i ∈ Finset.range (2 * n), f i = ∑ i ∈ Finset.range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [show 2*(k+1) = 2*k+1+1 by ring, Finset.sum_range_succ, ih]
    ring

theorem three_mul_sum_neg_two_pow (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (-2 : ℤ) ^ i = 1 - (-2) ^ n := by simpa using mul_neg_geom_sum (-2 : ℤ) n

theorem geom_sum_le_inv_one_sub (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (sub_pos.2 h1), geom_sum_mul_neg]
  linarith [pow_nonneg h0 n]

theorem strictMono_of_arithmetic_pos_diff (a : ℕ → ℝ) (d : ℝ) (hd : 0 < d) (h : ∀ k, a (k + 1) = a k + d) : StrictMono a := strictMono_nat_of_lt_succ fun n => by linarith [h n]

theorem strictMono_of_geometric_gt_one (a : ℕ → ℝ) (r : ℝ) (hr : 1 < r) (h0 : 0 < a 0) (h : ∀ k, a (k + 1) = r * a k) : StrictMono a := by
  have hpos : ∀ k, 0 < a k := fun k => by
    induction k with
    | zero => exact h0
    | succ k ih => rw [h k]; nlinarith
  exact strictMono_nat_of_lt_succ fun k => by rw [h k]; nlinarith [hpos k]

theorem two_mul_sum_three_mul_add_two (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (3 * i + 2) = n * (3 * n + 1) := by
  induction n <;> simp_all [Finset.sum_range_succ, mul_add] <;> ring

theorem six_mul_sum_Icc_sq (n : ℕ) : 6 * ∑ i ∈ Finset.Icc 1 n, i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n <;> simp [Finset.sum_Icc_succ_top, mul_add, *]
  ring

theorem six_mul_sum_mul_sub_self (n : ℕ) : 6 * ∑ i ∈ Finset.range n, (i : ℤ) * ((n : ℤ) - (i : ℤ)) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) + 1) := by
  have h : ∀ m : ℕ, 6 * ∑ i ∈ Finset.range m, (i : ℤ) * ((n : ℤ) - i) = 3 * n * m * (m - 1) - m * (m - 1) * (2 * m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  rw [h]
  ring

theorem two_dvd_fib_three_mul (n : ℕ) : 2 ∣ Nat.fib (3 * n) := Nat.fib_dvd 3 _ (dvd_mul_right 3 n)

theorem fib_sq_succ_succ_eq (n : ℕ) : Nat.fib (n + 2) ^ 2 = Nat.fib (n + 1) ^ 2 + Nat.fib n * Nat.fib (n + 3) := by
  simp only [Nat.fib_add_two]
  ring

theorem fib_le_two_pow (n : ℕ) : Nat.fib n ≤ 2 ^ n := by
  have h : ∀ n : ℕ, Nat.fib n ≤ 2 ^ n ∧ Nat.fib (n+1) ≤ 2 ^ (n+1) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      show Nat.fib (n+2) ≤ 2^(n+2)
      have : 2^(n+1) = 2*2^n ∧ 2^(n+2) = 4*2^n := ⟨by ring, by ring⟩
      rw [Nat.fib_add_two]
      omega
  exact (h n).1

theorem int_sub_one_dvd_pow_sub_one (a : ℤ) (n : ℕ) : a - 1 ∣ a ^ n - 1 := by simpa using sub_dvd_pow_sub_pow a 1 n

theorem sum_cube_differences_telescope (n : ℕ) : ∑ i ∈ Finset.range n, (((i : ℤ) + 1) ^ 3 - (i : ℤ) ^ 3) = (n : ℤ) ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem mul_prod_one_add_pow_two_pow (x : ℝ) (n : ℕ) : (1 - x) * ∏ i ∈ Finset.range n, (1 + x ^ (2 ^ i)) = 1 - x ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, pow_succ, pow_mul]; ring

theorem sum_succ_mul_factorial_succ_add_one (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) * Nat.factorial (i + 1) + 1 = Nat.factorial (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ (n+1)]
    nlinarith

theorem double_sum_mul_eq_sq_sum (n : ℕ) : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, i * j = (∑ i ∈ Finset.range n, i) ^ 2 := by rw [sq, Finset.sum_mul_sum]

theorem recurrence_double_root_closed_form (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 2) (h : ∀ n, a (n + 2) = 4 * a (n + 1) - 4 * a n) (n : ℕ) : a n = (n : ℝ) * 2 ^ n := by
  have key : ∀ n : ℕ, a n = (n : ℝ) * 2 ^ n ∧ a (n+1) = ((n+1 : ℕ) : ℝ) * 2 ^ (n+1) := fun n => by
    induction n with
    | zero => simp [h0, h1]
    | succ k ih => exact ⟨ih.2, by rw [h k, ih.1, ih.2]; push_cast; ring⟩
  exact (key n).1

theorem triangular_consecutive_sum_sq (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i + ∑ i ∈ Finset.range n, i = n ^ 2 := by
  induction n <;> simp [Finset.sum_range_succ] at * <;> nlinarith

theorem sum_mul_three_pow_closed_form (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i : ℤ) * 3 ^ i = (2 * (n : ℤ) - 3) * 3 ^ n + 3 := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem sum_sq_mul_two_pow_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℤ) ^ 2 * 2 ^ i = ((n : ℤ) ^ 2 - 4 * (n : ℤ) + 6) * 2 ^ n - 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem three_mul_geom_sum_four_add_one (n : ℕ) : 3 * (∑ i ∈ Finset.range n, 4 ^ i) + 1 = 4 ^ n := by
  induction n <;> simp [Finset.sum_range_succ, pow_succ] at * <;> omega

theorem alternating_sum_odd_numbers (n : ℕ) : ∑ i ∈ Finset.range n, (-1 : ℤ) ^ i * (2 * (i : ℤ) + 1) = (-1) ^ (n + 1) * (n : ℤ) := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> ring

theorem sum_succ_div_two_pow_succ (n : ℕ) : ∑ i ∈ Finset.range n, ((i : ℝ) + 1) / 2 ^ (i + 1) = 2 - ((n : ℝ) + 2) / 2 ^ n := by
  induction n <;> simp_all [Finset.sum_range_succ]
  field_simp
  ring

theorem sum_inv_sq_difference_telescope (n : ℕ) : ∑ i ∈ Finset.range n, (2 * (i : ℝ) + 3) / (((i : ℝ) + 1) ^ 2 * ((i : ℝ) + 2) ^ 2) = 1 - 1 / ((n : ℝ) + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem six_mul_sum_range_sq_real (n : ℕ) : 6 * ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast [Finset.sum_range_succ]
    linear_combination ih

theorem sum_even_cubes_closed_form (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (2 * i) ^ 3 = 2 * n ^ 2 * (n + 1) ^ 2 := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> ring

theorem four_mul_sum_Icc_cubes (n : ℕ) : 4 * ∑ i ∈ Finset.Icc 1 n, i ^ 3 = n ^ 2 * (n + 1) ^ 2 := by
  induction n <;> simp [Finset.sum_Icc_succ_top, mul_add, *] <;> ring

theorem three_mul_sum_Icc_pronic (n : ℕ) : 3 * ∑ i ∈ Finset.Icc 1 n, i * (i + 1) = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

theorem sum_Icc_odd_numbers (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (2 * i - 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
    ring

theorem two_mul_sum_range_add_offset (a : ℤ) (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (a + (i : ℤ)) = (n : ℤ) * (2 * a + (n : ℤ) - 1) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *]
  ring

theorem sum_four_mul_add_one (n : ℕ) : ∑ i ∈ Finset.range n, (4 * (i : ℤ) + 1) = (n : ℤ) * (2 * (n : ℤ) - 1) := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem sum_choose_mul_three_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), n.choose i * 3 ^ i = 4 ^ n := by simpa [mul_comm] using (add_pow (3:ℕ) 1 n).symm

theorem seven_dvd_eight_pow_sub_one (n : ℕ) : (7 : ℤ) ∣ 8 ^ n - 1 := by simpa using sub_dvd_pow_sub_pow (8:ℤ) 1 n

theorem dvd_133_eleven_twelve_pow (n : ℕ) : (133 : ℤ) ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨11 * k + 12 ^ (2 * n + 1), by linear_combination 11 * hk⟩

theorem six_dvd_triple_consecutive_product (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  apply Nat.dvd_of_mod_eq_zero
  have : n % 6 < 6 := by omega
  interval_cases h : n % 6 <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem recurrence_three_mul_add_two_pow (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 3 * a n + 2 ^ n) (n : ℕ) : a n = 3 ^ n - 2 ^ n := by
  induction n <;> simp [*] <;> ring

theorem recurrence_two_mul_add_three_pow (a : ℕ → ℤ) (h0 : a 0 = 2) (h : ∀ n, a (n + 1) = 2 * a n + 3 ^ n) (n : ℕ) : a n = 2 ^ n + 3 ^ n := by
  induction n <;> simp [*, pow_succ] <;> ring

theorem recurrence_two_mul_add_index (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + (n : ℤ)) (n : ℕ) : a n = 2 ^ n - (n : ℤ) - 1 := by
  induction n <;> simp_all <;> ring

theorem recurrence_roots_one_three (a : ℕ → ℝ) (h0 : a 0 = 2) (h1 : a 1 = 4) (h : ∀ n, a (n + 2) = 4 * a (n + 1) - 3 * a n) (n : ℕ) : a n = 3 ^ n + 1 := by
  have key : ∀ n, a n = 3 ^ n + 1 ∧ a (n + 1) = 3 ^ (n + 1) + 1 := fun n => by
    induction n with
    | zero => norm_num [h0, h1]
    | succ k ih => exact ⟨ih.2, by rw [h k, ih.1, ih.2]; ring⟩
  exact (key n).1

theorem recurrence_roots_three_neg_two (a : ℕ → ℤ) (h0 : a 0 = 2) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + 6 * a n) (n : ℕ) : a n = 3 ^ n + (-2) ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => norm_num [h0]
    | 1 => norm_num [h1]
    | n + 2 =>
      rw [h, ih n (by omega), ih (n + 1) (by omega)]
      ring

theorem recurrence_square_increments_closed_form (a : ℕ → ℕ) (h : ∀ n, a (n + 1) = a n + (n + 1) ^ 2) (n : ℕ) : 6 * a n = 6 * a 0 + n * (n + 1) * (2 * n + 1) := by
  induction n <;> simp [h] <;> nlinarith

theorem recurrence_even_increments_closed_form (a : ℕ → ℤ) (h : ∀ n, a (n + 1) = a n + 2 * (n : ℤ)) (n : ℕ) : a n = a 0 + (n : ℤ) * ((n : ℤ) - 1) := by
  induction n <;> simp [*] <;> ring

theorem recurrence_sum_of_previous_terms (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = ∑ i ∈ Finset.range (n + 1), a i) (n : ℕ) : a (n + 1) = 2 ^ n := by
  induction n with
  | zero => rw [h]; simp [h0]
  | succ n ih => rw [h, Finset.sum_range_succ, ← h, ih]; ring

theorem recurrence_inv_odd_numbers (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n / (1 + 2 * a n)) (n : ℕ) : a n = 1 / (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih]
    push_cast
    field_simp <;> ring

theorem arithmetic_sequence_add_index (a : ℕ → ℝ) (d : ℝ) (h : ∀ k, a (k + 1) = a k + d) (m k : ℕ) : a (m + k) = a m + (k : ℝ) * d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, h, ih]
    push_cast
    ring

theorem geometric_sequence_add_index (a : ℕ → ℝ) (r : ℝ) (h : ∀ k, a (k + 1) = r * a k) (m k : ℕ) : a (m + k) = a m * r ^ k := by
  induction k <;> simp [← add_assoc, h, *] <;> ring

theorem arithmetic_sequence_index_sum_eq (a : ℕ → ℝ) (d : ℝ) (h : ∀ k, a (k + 1) = a k + d) (m n p q : ℕ) (hmn : m + n = p + q) : a m + a n = a p + a q := by
  have key : ∀ k : ℕ, a k = a 0 + k * d := fun k => by
    induction k <;> simp [h, *] <;> ring
  linear_combination key m + key n - key p - key q + d * (by exact_mod_cast hmn : (m:ℝ) + n = p + q)

theorem geometric_sequence_index_prod_eq (a : ℕ → ℝ) (r : ℝ) (h : ∀ k, a (k + 1) = r * a k) (m n p q : ℕ) (hmn : m + n = p + q) : a m * a n = a p * a q := by
  have hk : ∀ k, a k = a 0 * r ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [h, ih]; ring
  rw [hk m, hk n, hk p, hk q, mul_mul_mul_comm, ← pow_add, hmn, mul_mul_mul_comm, ← pow_add]

theorem prod_odd_mul_even_eq_factorial (n : ℕ) : ∏ i ∈ Finset.range n, ((2 * i + 1) * (2 * i + 2)) = Nat.factorial (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    ring

theorem prod_two_mul_succ_eq_two_pow_mul_factorial (n : ℕ) : ∏ i ∈ Finset.range n, (2 * (i + 1)) = 2 ^ n * Nat.factorial n := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_range_add_one_eq_factorial]

theorem prod_fermat_numbers_add_one (n : ℕ) : (∏ i ∈ Finset.range n, (2 ^ (2 ^ i) + 1)) + 1 = 2 ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, pow_succ 2 n, pow_mul, ← ih]
    ring

theorem prod_two_pow_range_eq (n : ℕ) : ∏ i ∈ Finset.range n, (2 : ℕ) ^ i = 2 ^ (n * (n - 1) / 2) := by rw [Finset.prod_pow_eq_pow_sum, Finset.sum_range_id]

theorem fib_add_three_eq (n : ℕ) : Nat.fib (n + 3) = 2 * Nat.fib (n + 1) + Nat.fib n := by simp [Nat.fib_add_two]; ring

theorem five_dvd_fib_five_mul (n : ℕ) : 5 ∣ Nat.fib (5 * n) := Nat.fib_dvd 5 _ (dvd_mul_right 5 n)

theorem fib_add_two_le_two_mul_fib_succ (n : ℕ) : Nat.fib (n + 2) ≤ 2 * Nat.fib (n + 1) := by
  have := Nat.fib_mono (n.le_add_right 1)
  rw [Nat.fib_add_two]
  omega

theorem tendsto_partial_sums_third_pow : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, ((1 : ℝ) / 3) ^ i) Filter.atTop (nhds (3 / 2)) := by
  convert (hasSum_geometric_of_lt_one (r := 1 / 3) (by norm_num) (by norm_num)).tendsto_sum_nat using 2
  norm_num

theorem tendsto_div_succ_nat : Filter.Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 1) := tendsto_natCast_div_add_atTop 1

theorem tsum_neg_half_pow : ∑' n : ℕ, ((-1 : ℝ) / 2) ^ n = 2 / 3 := by
  rw [tsum_geometric_of_abs_lt_one] <;> norm_num [abs_div]

theorem tsum_mul_third_pow : ∑' n : ℕ, (n : ℝ) * ((1 : ℝ) / 3) ^ n = 3 / 4 := by
  rw [tsum_coe_mul_geometric_of_norm_lt_one (r := (1/3:ℝ)) (by norm_num)]
  norm_num

theorem monotone_partial_sums_of_nonneg (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) : Monotone (fun n : ℕ => ∑ i ∈ Finset.range n, f i) := fun a b hab => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun i _ _ => hf i

theorem sum_range_sq_le_cube (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ]; nlinarith [Nat.zero_le (n^2), Nat.zero_le n]

theorem geom_sum_half_lt_two (n : ℕ) : ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ i < 2 := by
  rw [geom_sum_eq (by norm_num), div_lt_iff_of_neg (by norm_num)]
  linarith [pow_pos (by norm_num : (0:ℝ) < 1/2) n]

theorem two_mul_add_one_le_two_pow (n : ℕ) (h : 3 ≤ n) : 2 * n + 1 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction <;> norm_num [pow_succ] at * <;> omega

theorem two_pow_le_factorial_of_four_le (n : ℕ) (h : 4 ≤ n) : 2 ^ n ≤ Nat.factorial n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ, pow_succ, mul_comm (n + 1)]
    exact Nat.mul_le_mul ih (by omega)

theorem one_sub_sq_mul_geom_sum_sq (x : ℝ) (n : ℕ) : (1 - x ^ 2) * ∑ i ∈ Finset.range n, x ^ (2 * i) = 1 - x ^ (2 * n) := by
  simp_rw [pow_mul]
  exact mul_neg_geom_sum _ _

theorem geom_sum_neg_one_parity (n : ℕ) : ∑ i ∈ Finset.range n, (-1 : ℤ) ^ i = if Even n then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : Even n
    · simp [h, h.neg_one_pow, Nat.even_add_one]
    · simp [h, (Nat.not_even_iff_odd.1 h).neg_one_pow, Nat.even_add_one]

theorem sum_geom_sum_two (n : ℕ) : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (i + 1), (2 : ℤ) ^ j = 2 ^ (n + 1) - (n : ℤ) - 2 := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have := geom_sum_mul (2:ℤ) (k+1)
    push_cast
    linear_combination this

theorem one_sub_sq_mul_sum_mul_pow (x : ℝ) (n : ℕ) : (1 - x) ^ 2 * ∑ i ∈ Finset.range n, (i : ℝ) * x ^ i = x - (n : ℝ) * x ^ n + ((n : ℝ) - 1) * x ^ (n + 1) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem fib_add_four_eq (n : ℕ) : (Nat.fib (n + 4) : ℤ) = 3 * (Nat.fib (n + 2) : ℤ) - (Nat.fib n : ℤ) := by
  have h1 := @Nat.fib_add_two n
  have h2 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have h3 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
  omega

theorem fib_add_six_eq (n : ℕ) : Nat.fib (n + 6) = 4 * Nat.fib (n + 3) + Nat.fib n := by
  simp only [Nat.fib_add_two]
  ring

theorem dvd_sixty_four_nine_pow_sub_eight_mul_sub_one (n : ℕ) : (64 : ℤ) ∣ 9 ^ n - 8 * (n : ℤ) - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨9 * c + k, by push_cast; linear_combination 9 * hc⟩

theorem dvd_twenty_five_six_pow_sub_five_mul_sub_one (n : ℕ) : (25 : ℤ) ∣ 6 ^ n - 5 * (n : ℤ) - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    exact ih.elim fun c hc => ⟨6*c + k, by push_cast [pow_succ]; linarith⟩

theorem seven_dvd_three_pow_add_two_pow (n : ℕ) : (7 : ℤ) ∣ 3 ^ (2 * n + 1) + 2 ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨2*k + 3^(2*n+1), by linear_combination 2 * hk⟩

theorem thirty_dvd_fifth_power_sub_self (n : ℤ) : (30 : ℤ) ∣ n ^ 5 - n := by
  apply Int.dvd_of_emod_eq_zero
  have : 0 ≤ n % 30 := by omega
  have : n % 30 < 30 := by omega
  interval_cases h : n % 30 <;> simp [pow_succ, Int.sub_emod, Int.mul_emod, h]

theorem recurrence_add_three_pow (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 3 ^ n) (n : ℕ) : 2 * a n = 3 ^ n - 1 := by
  induction n <;> simp [*, pow_succ] <;> linarith

theorem recurrence_double_minus_one (a : ℕ → ℤ) (h0 : a 0 = 3) (h : ∀ n, a (n + 1) = 2 * a n - 1) (n : ℕ) : a n = 2 ^ (n + 1) + 1 := by
  induction n <;> simp [*] <;> ring

theorem recurrence_double_root_three (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 3) (h : ∀ n, a (n + 2) = 6 * a (n + 1) - 9 * a n) (n : ℕ) : a n = (n : ℝ) * 3 ^ n := by
  have key : ∀ n : ℕ, a n = (n : ℝ) * 3 ^ n ∧ a (n+1) = ((n+1 : ℕ) : ℝ) * 3 ^ (n+1) := fun n => by
    induction n with
    | zero => simp [h0, h1]
    | succ k ih => exact ⟨ih.2, by rw [show a (k+1+1) = _ from h k, ih.1, ih.2]; push_cast; ring⟩
  exact (key n).1

theorem recurrence_ratio_succ_closed_form (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = ((n : ℝ) + 2) / ((n : ℝ) + 1) * a n) (n : ℕ) : a n = (n : ℝ) + 1 := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih]
    push_cast
    field_simp <;> ring

theorem recurrence_double_add_two_pow_closed (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 2 ^ n) (n : ℕ) : 2 * a n = n * 2 ^ n := by
  induction n <;> simp [*, pow_succ] <;> linarith

theorem recurrence_triple_add_two (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 3 * a n + 2) (n : ℕ) : a n + 1 = 3 ^ n := by
  induction n <;> simp_all [pow_succ] <;> omega

theorem recurrence_cube_increments_succ (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n + 1) ^ 3) (n : ℕ) : 4 * a n = n ^ 2 * (n + 1) ^ 2 := by
  induction n <;> simp [h0, h] <;> nlinarith

theorem tendsto_partial_sums_geometric (r : ℝ) (hr : |r| < 1) : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, r ^ i) Filter.atTop (nhds (1 / (1 - r))) := one_div (1 - r) ▸ (hasSum_geometric_of_abs_lt_one hr).tendsto_sum_nat

theorem tendsto_partial_sums_inv_consecutive_products : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2))) Filter.atTop (nhds 1) := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1:ℝ)/(((i:ℝ)+1)*((i:ℝ)+2)) = 1 - 1/((n:ℝ)+1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  refine (Filter.tendsto_congr h).mpr ?_
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat

theorem tendsto_arithmetic_progression_atTop (a d : ℝ) (hd : 0 < d) : Filter.Tendsto (fun n : ℕ => a + (n : ℝ) * d) Filter.atTop Filter.atTop := Filter.tendsto_atTop_add_const_left _ a (tendsto_natCast_atTop_atTop.atTop_mul_const hd)

theorem prod_odd_mul_two_pow_factorial (n : ℕ) : (∏ i ∈ Finset.range n, (2 * i + 1)) * (2 ^ n * Nat.factorial n) = Nat.factorial (2 * n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, show 2*(k+1) = 2*k+1+1 by ring, Nat.factorial_succ,
      Nat.factorial_succ, Nat.factorial_succ, pow_succ, ← ih]; ring

theorem sum_range_id_eq_choose_two (n : ℕ) : ∑ i ∈ Finset.range n, i = n.choose 2 := by rw [Finset.sum_range_id, Nat.choose_two_right]

theorem choose_two_add_choose_two_succ (n : ℕ) : n.choose 2 + (n + 1).choose 2 = n ^ 2 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [Nat.choose_succ_succ'] at *
    nlinarith

theorem sum_range_id_two_mul_succ (n : ℕ) : ∑ i ∈ Finset.range (2 * n + 1), i = n * (2 * n + 1) := by
  rw [Finset.sum_range_id, Nat.add_sub_cancel, mul_comm (2 * n + 1), mul_assoc, Nat.mul_div_cancel_left _ two_pos]

theorem sum_range_mod_two (n : ℕ) : ∑ i ∈ Finset.range n, i % 2 = n / 2 := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> omega

theorem sum_range_two_mul_div_two_add (n : ℕ) : ∑ i ∈ Finset.range (2 * n), i / 2 + n = n * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
    nlinarith [show (2*n)/2 = n by omega, show (2*n+1)/2 = n by omega]

theorem sum_log_ratio_telescope (n : ℕ) : ∑ i ∈ Finset.range n, Real.log (((i : ℝ) + 2) / ((i : ℝ) + 1)) = Real.log ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, ← Real.log_mul]
    · push_cast
      congr 1
      field_simp <;> ring
    all_goals positivity

theorem sum_two_pow_div_telescope (n : ℕ) : ∑ i ∈ Finset.range n, (2 : ℝ) ^ i / ((1 + 2 ^ i) * (1 + 2 ^ (i + 1))) = 1 / 2 - 1 / (1 + 2 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    field_simp
    ring

theorem two_mul_sum_range_id_le_sq (n : ℕ) : 2 * ∑ i ∈ Finset.range n, i ≤ n ^ 2 := by
  rw [mul_comm, Finset.sum_range_id_mul_two, sq]
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

theorem four_mul_sum_range_cubes_le (n : ℕ) : 4 * ∑ i ∈ Finset.range n, i ^ 3 ≤ n ^ 4 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [sq_nonneg k]

theorem arithmetic_sequence_partial_sum_from_start (a : ℕ → ℝ) (d : ℝ) (h : ∀ k, a (k + 1) = a k + d) (n : ℕ) : 2 * ∑ i ∈ Finset.range n, a i = (n : ℝ) * (2 * a 0 + ((n : ℝ) - 1) * d) := by
  have h2 : ∀ n : ℕ, a n = a 0 + (n : ℝ) * d := fun n => by
    induction n <;> simp [h, *] <;> ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, h2 n]
    push_cast
    ring

theorem arithmetic_sequence_injective (a : ℕ → ℝ) (d : ℝ) (hd : d ≠ 0) (h : ∀ k, a (k + 1) = a k + d) : Function.Injective a := by
  have key : ∀ n : ℕ, a n = a 0 + n * d := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [h n, ih]; push_cast; ring
  intro m n hmn
  exact_mod_cast mul_right_cancel₀ hd (by linarith [key m, key n] : (m : ℝ) * d = n * d)

theorem geometric_sequence_sum_div (a : ℕ → ℝ) (r : ℝ) (hr : r ≠ 1) (h : ∀ k, a (k + 1) = r * a k) (n : ℕ) : ∑ i ∈ Finset.range n, a i = (a n - a 0) / (r - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, h n, div_add' _ _ _ (sub_ne_zero.mpr hr)]
    ring

theorem geometric_sequence_tendsto_zero (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ k, a (k + 1) = r * a k) : Filter.Tendsto a Filter.atTop (nhds 0) := by
  have key : a = fun n => a 0 * r ^ n := funext fun n => by
    induction n <;> simp [h, *, pow_succ] <;> ring
  rw [key]
  simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).const_mul (a 0)

theorem geometric_sequence_prod_range (a : ℕ → ℝ) (r : ℝ) (h : ∀ k, a (k + 1) = r * a k) (n : ℕ) : ∏ i ∈ Finset.range n, a i = a 0 ^ n * r ^ (∑ i ∈ Finset.range n, i) := by
  have hk : ∀ k, a k = a 0 * r ^ k := fun k => by
    induction k <;> simp [*, pow_succ] <;> ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Finset.sum_range_succ, hk n]
    ring

theorem sum_three_sq_add_three_add_one (n : ℕ) : ∑ i ∈ Finset.range n, (3 * i ^ 2 + 3 * i + 1) = n ^ 3 := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> ring

theorem six_mul_sum_mul_add_two (n : ℕ) : 6 * ∑ i ∈ Finset.range n, (i : ℤ) * ((i : ℤ) + 2) = (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) + 5) := by
  induction n <;> simp_all [Finset.sum_range_succ, mul_add] <;> ring

theorem sum_even_odd_square_differences (n : ℕ) : ∑ i ∈ Finset.range n, ((2 * (i : ℤ) + 2) ^ 2 - (2 * (i : ℤ) + 1) ^ 2) = (n : ℤ) * (2 * (n : ℤ) + 1) := by
  induction n <;> simp [Finset.sum_range_succ, *, -Finset.sum_sub_distrib] <;> ring

theorem sum_ite_even_count (n : ℕ) : ∑ i ∈ Finset.range n, (if Even i then (1 : ℕ) else 0) = (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs with h <;> rw [Nat.even_iff] at h <;> omega

theorem two_pow_le_two_mul_factorial (n : ℕ) : 2 ^ n ≤ 2 * Nat.factorial n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases k with _ | m
    · simp
    rw [pow_succ, Nat.factorial_succ (m+1)]
    nlinarith [Nat.zero_le (m * (m+1).factorial)]

theorem sum_two_pow_lt_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := Nat.geomSum_lt le_rfl (by simp)

theorem alternating_sum_succ_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), (-1 : ℤ) ^ i * ((i : ℤ) + 1) = -(n : ℤ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, pow_succ, pow_mul]
    push_cast
    ring

theorem alternating_sum_sq_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), (-1 : ℤ) ^ i * (i : ℤ) ^ 2 = -((n : ℤ) * (2 * (n : ℤ) - 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [pow_succ, pow_mul]
    ring

theorem double_sum_add_range (n : ℕ) : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ((i : ℤ) + (j : ℤ)) = (n : ℤ) ^ 2 * ((n : ℤ) - 1) := by
  have h : ∀ m : ℕ, 2 * ∑ i ∈ Finset.range m, (i:ℤ) = (m:ℤ) * ((m:ℤ) - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      push_cast
      linear_combination ih
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
  linear_combination (n:ℤ) * h n

theorem two_mul_sum_fib_three_mul_add_one (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), Nat.fib (3 * i) + 1 = Nat.fib (3 * n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : Nat.fib (3 * (n + 1) + 2) = Nat.fib (3 * (n + 1)) + Nat.fib (3 * n + 4) :=
      Nat.fib_add_two
    have h2 : Nat.fib (3 * n + 4) = Nat.fib (3 * n + 2) + Nat.fib (3 * (n + 1)) :=
      Nat.fib_add_two
    rw [Finset.sum_range_succ]
    omega

theorem self_le_fib_succ (n : ℕ) : n ≤ Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : Nat.fib (k+2) = Nat.fib k + Nat.fib (k+1) := Nat.fib_add_two
    show k + 1 ≤ Nat.fib (k+2)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have := Nat.fib_pos.mpr hk
      omega

theorem recurrence_four_mul_add_one_closed (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 4 * n + 1) (n : ℕ) : a n + n = 2 * n ^ 2 := by
  induction n with
  | zero => simp [h0]
  | succ k ih => rw [h]; nlinarith

theorem tsum_geometric_quarter : ∑' n : ℕ, ((1 : ℝ) / 4) ^ n = 4 / 3 := by
  rw [tsum_geometric_of_lt_one] <;> norm_num

theorem two_mul_sum_arith_int (a d : ℤ) (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (a + d * (i : ℤ)) = (n : ℤ) * (2 * a + ((n : ℤ) - 1) * d) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem three_mul_sum_mul_pred_int (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (i : ℤ) * ((i : ℤ) - 1) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linear_combination ih

theorem twelve_mul_sum_fifth_powers (n : ℕ) : 12 * ∑ i ∈ Finset.range (n + 1), (i : ℤ) ^ 5 = (n : ℤ) ^ 2 * ((n : ℤ) + 1) ^ 2 * (2 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem two_mul_sum_Ico_id (m n : ℕ) (h : m ≤ n) : 2 * ∑ i ∈ Finset.Ico m n, (i : ℤ) = ((n : ℤ) - (m : ℤ)) * ((n : ℤ) + (m : ℤ) - 1) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn]
    push_cast
    linarith

theorem sum_Ico_odd_numbers (m n : ℕ) (h : m ≤ n) : ∑ i ∈ Finset.Ico m n, (2 * (i : ℤ) + 1) = (n : ℤ) ^ 2 - (m : ℤ) ^ 2 := by
  induction n, h using Nat.le_induction <;> simp [Finset.sum_Ico_succ_top, *] <;> ring

theorem sum_inv_step_two_products (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 3)) = 3 / 4 - (2 * (n : ℝ) + 3) / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem tendsto_partial_sums_inv_odd_consecutive_products : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 : ℝ) / ((2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 3))) Filter.atTop (nhds (1 / 2)) := by
  have key : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 : ℝ) / ((2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 3)) = (1/2) * (1 - 1 / (2 * (n:ℝ) + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  simp only [key]
  have h1 : Filter.Tendsto (fun n : ℕ => 2 * (n:ℝ) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ _
      (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
  simpa using (h1.inv_tendsto_atTop.const_sub 1).const_mul (1/2:ℝ)

theorem recurrence_add_inv_consecutive_products (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n + 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) (n : ℕ) : a n = 2 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num [h0]
  | succ n ih =>
    rw [h, ih]
    push_cast
    field_simp
    ring

theorem recurrence_roots_one_two (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 3 * a (n + 1) - 2 * a n) (n : ℕ) : a n = 2 ^ n - 1 := by
  have key : ∀ n : ℕ, a n = 2 ^ n - 1 ∧ a (n+1) = 2 ^ (n+1) - 1 := fun n => by
    induction n with
    | zero => norm_num [h0, h1]
    | succ k ih => exact ⟨ih.2, by rw [h k, ih.1, ih.2]; ring⟩
  exact (key n).1

theorem recurrence_roots_three_four (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 7 * a (n + 1) - 12 * a n) (n : ℕ) : a n = 4 ^ n - 3 ^ n := by
  have key : ∀ n, a n = 4 ^ n - 3 ^ n ∧ a (n + 1) = 4 ^ (n + 1) - 3 ^ (n + 1) := fun n => by
    induction n with
    | zero => norm_num [h0, h1]
    | succ k ih => exact ⟨ih.2, by rw [h, ih.1, ih.2]; ring⟩
  exact (key n).1

theorem recurrence_period_four (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = - a n) (n : ℕ) : a (n + 4) = a n := by rw [show n + 4 = n + 2 + 2 from rfl, h, h, neg_neg]

theorem recurrence_double_plus_one_from_one (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * a n + 1) (n : ℕ) : a n + 1 = 2 ^ (n + 1) := by
  induction n <;> simp_all [pow_succ] <;> omega

theorem recurrence_odd_shift_square (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n + 2 * n + 3) (n : ℕ) : a n = (n + 1) ^ 2 := by induction n <;> simp [*] <;> ring

theorem recurrence_half_add_one_tendsto (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = a n / 2 + 1) : Filter.Tendsto a Filter.atTop (nhds 2) := by
  have hb : ∀ n, a n = 2 + (a 0 - 2) * (1/2:ℝ)^n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [h k, ih, pow_succ]; ring
  have h2 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ) < 1)).const_mul (a 0 - 2)).const_add 2
  rw [mul_zero, add_zero] at h2
  exact h2.congr fun n => (hb n).symm

theorem recurrence_index_increments_closed_form (a : ℕ → ℤ) (h : ∀ n, a (n + 1) = a n + (n : ℤ)) (n : ℕ) : 2 * a n = 2 * a 0 + (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [h]
    push_cast
    linear_combination ih

theorem strictAnti_of_geometric_lt_one (a : ℕ → ℝ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (h0 : 0 < a 0) (h : ∀ k, a (k + 1) = r * a k) : StrictAnti a := strictAnti_nat_of_succ_lt fun k => by
  have : 0 < a k := by induction k <;> simp_all [mul_pos]
  rw [h k]; nlinarith

theorem strictAnti_of_arithmetic_neg_diff (a : ℕ → ℝ) (d : ℝ) (hd : d < 0) (h : ∀ k, a (k + 1) = a k + d) : StrictAnti a := strictAnti_nat_of_succ_lt fun n => by linarith [h n]

theorem arithmetic_sequence_mul_le_sq (a : ℕ → ℝ) (d : ℝ) (h : ∀ k, a (k + 1) = a k + d) (k : ℕ) : a k * a (k + 2) ≤ a (k + 1) ^ 2 := by
  rw [show k + 2 = k + 1 + 1 from rfl, h, h]
  nlinarith [sq_nonneg d]

theorem geometric_sequence_sq_sum (a : ℕ → ℝ) (r : ℝ) (h : ∀ k, a (k + 1) = r * a k) (n : ℕ) : (r ^ 2 - 1) * ∑ i ∈ Finset.range n, a i ^ 2 = a n ^ 2 - a 0 ^ 2 := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem term_eq_of_partial_sums_sq (a : ℕ → ℕ) (h : ∀ n, ∑ i ∈ Finset.range n, a i = n ^ 2) (n : ℕ) : a n = 2 * n + 1 := by
  have := h (n+1)
  rw [Finset.sum_range_succ, h] at this
  nlinarith

theorem term_eq_of_partial_sums_two_pow (a : ℕ → ℕ) (h : ∀ n, ∑ i ∈ Finset.range n, a i + 1 = 2 ^ n) (n : ℕ) : a n = 2 ^ n := by linarith [h n, Finset.sum_range_succ a n, h (n+1), pow_succ 2 n]

theorem one_add_mul_geom_sum_neg (x : ℝ) (n : ℕ) : (1 + x) * ∑ i ∈ Finset.range n, (-x) ^ i = 1 - (-x) ^ n := by
  rw [← sub_neg_eq_add, mul_neg_geom_sum]

theorem one_sub_sq_mul_geom_sum_odd_pow (x : ℝ) (n : ℕ) : (1 - x ^ 2) * ∑ i ∈ Finset.range n, x ^ (2 * i + 1) = x - x ^ (2 * n + 1) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem exp_sub_one_mul_sum_exp (n : ℕ) : (Real.exp 1 - 1) * ∑ i ∈ Finset.range n, Real.exp (i : ℝ) = Real.exp (n : ℝ) - 1 := by rw [mul_comm]; simp only [← Real.exp_one_pow, geom_sum_mul]

theorem two_mul_sqrt_sub_one_le_sum_inv_sqrt (n : ℕ) : 2 * (Real.sqrt ((n : ℝ) + 1) - 1) ≤ ∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have ha : 0 < Real.sqrt ((k:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
    have key : 2*(Real.sqrt (((k+1:ℕ):ℝ)+1) - Real.sqrt ((k:ℝ)+1)) ≤ 1/Real.sqrt ((k:ℝ)+1) := by
      rw [le_div_iff₀ ha]
      push_cast
      nlinarith [sq_nonneg (Real.sqrt ((k:ℝ)+1+1) - Real.sqrt ((k:ℝ)+1)), Real.sq_sqrt (by positivity : (0:ℝ) ≤ k+1), Real.sq_sqrt (by positivity : (0:ℝ) ≤ k+1+1)]
    linarith

theorem pow_three_le_three_pow (n : ℕ) : n ^ 3 ≤ 3 ^ n := by
  rcases lt_or_ge n 3 with h | h
  · interval_cases n <;> norm_num
  · induction n, h using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have h1 : (k+1)^3 ≤ 3*k^3 := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
        ring_nf
        nlinarith [Nat.zero_le (m^2), Nat.zero_le (m^3), Nat.zero_le m]
      linarith [pow_succ 3 k]

theorem three_dvd_fib_four_mul (n : ℕ) : 3 ∣ Nat.fib (4 * n) := Nat.fib_dvd 4 _ (dvd_mul_right 4 n)

theorem fib_add_five_eq (n : ℕ) : Nat.fib (n + 5) = 5 * Nat.fib (n + 1) + 3 * Nat.fib n := by
  simp only [Nat.fib_add_two]
  ring

theorem fib_add_four_nat_eq (n : ℕ) : Nat.fib (n + 4) = 3 * Nat.fib (n + 1) + 2 * Nat.fib n := by simp [Nat.fib_add_two]; omega

theorem prod_succ_mul_succ_succ_eq_factorial (n : ℕ) : ∏ i ∈ Finset.range n, ((i + 1) * (i + 2)) = Nat.factorial n * Nat.factorial (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.prod_range_succ, ih, Nat.factorial_succ]
    ring

theorem prod_succ_sq_eq_factorial_sq (n : ℕ) : ∏ i ∈ Finset.range n, (i + 1) ^ 2 = (Nat.factorial n) ^ 2 := by rw [Finset.prod_pow, Finset.prod_range_add_one_eq_factorial]

theorem tsum_two_div_three_pow : ∑' n : ℕ, (2 : ℝ) / 3 ^ n = 3 := by
  simp_rw [div_eq_mul_inv, ← inv_pow]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem three_dvd_two_pow_sub_neg_one_pow (n : ℕ) : (3 : ℤ) ∣ 2 ^ n - (-1) ^ n := by simpa using sub_dvd_pow_sub_pow (2 : ℤ) (-1) n

theorem seven_dvd_three_add_four_odd_pow (n : ℕ) : (7 : ℤ) ∣ 3 ^ (2 * n + 1) + 4 ^ (2 * n + 1) := by simpa using Odd.add_dvd_pow_add_pow (3:ℤ) 4 (odd_two_mul_add_one n)

theorem eight_dvd_odd_sq_sub_one (n : ℤ) : (8 : ℤ) ∣ (2 * n + 1) ^ 2 - 1 := let ⟨k, hk⟩ := Int.even_mul_succ_self n; ⟨k, by nlinarith⟩

theorem six_dvd_cube_add_five_mul (n : ℤ) : (6 : ℤ) ∣ n ^ 3 + 5 * n := by
  rw [Int.dvd_iff_emod_eq_zero]
  have : 0 ≤ n % 6 := by omega
  have : n % 6 < 6 := by omega
  interval_cases h : n % 6 <;> simp [h, pow_succ, Int.add_emod, Int.mul_emod]

theorem sum_fib_succ_add_one (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (i + 1) + 1 = Nat.fib (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.fib_add_two, ← ih]
    omega

theorem twelve_mul_sum_mul_succ_sq (n : ℕ) : 12 * ∑ i ∈ Finset.range (n + 1), i * (i + 1) ^ 2 = n * (n + 1) * (n + 2) * (3 * n + 5) := by
  induction n
  · simp
  next n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_Icc_two_pow_add_two (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, 2 ^ i + 2 = 2 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), pow_succ 2 (k+1)]
    omega

theorem one_sub_sq_mul_sum_succ_mul_pow (x : ℝ) (n : ℕ) : (1 - x) ^ 2 * ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * x ^ i = 1 - ((n : ℝ) + 1) * x ^ n + (n : ℝ) * x ^ (n + 1) := by
  induction n <;> simp_all [Finset.sum_range_succ, mul_add]; ring

theorem two_mul_sum_Icc_three_pow_add_three (n : ℕ) : 2 * ∑ i ∈ Finset.Icc 1 n, 3 ^ i + 3 = 3 ^ (n + 1) := by
  induction n <;> simp_all [Finset.sum_Icc_succ_top, pow_succ] <;> omega

theorem alternating_sum_succ_sq_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), (-1 : ℤ) ^ i * ((i : ℤ) + 1) ^ 2 = -((n : ℤ) * (2 * (n : ℤ) + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [pow_succ, pow_mul] <;> ring

theorem arithmetic_sequence_sq_diff (a : ℕ → ℝ) (d : ℝ) (h : ∀ k, a (k + 1) = a k + d) (k : ℕ) : a (k + 1) ^ 2 - a k ^ 2 = d * (a k + a (k + 1)) := by
  rw [h]
  ring

theorem geometric_sequence_tendsto_partial_sums (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ k, a (k + 1) = r * a k) : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, a i) Filter.atTop (nhds (a 0 / (1 - r))) := by
  have ha : ∀ k, a k = a 0 * r ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [h, ih]; ring
  rw [div_eq_mul_inv]
  convert ((hasSum_geometric_of_abs_lt_one hr).mul_left (a 0)).tendsto_sum_nat using 2 with n
  exact Finset.sum_congr rfl fun i _ => ha i

theorem geometric_sequence_summable (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ k, a (k + 1) = r * a k) : Summable a := by
  have hform : ∀ n, a n = a 0 * r ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [h n, ih]; ring
  rw [funext hform]
  exact (summable_geometric_of_abs_lt_one hr).mul_left _

theorem recurrence_factorial_minus_one (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = (n + 1) * a n + n) (n : ℕ) : a n + 1 = Nat.factorial n := by
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h, Nat.factorial_succ, ← ih]
    ring

theorem recurrence_second_difference_two (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 2 * a (n + 1) - a n + 2) (n : ℕ) : a n = (n : ℤ) ^ 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [h0]
    | 1 => simp [h1]
    | k + 2 => rw [h, ih k (by omega), ih (k + 1) (by omega)]; push_cast; ring

theorem recurrence_alternating_sign (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = - a n) (n : ℕ) : a n = (-1) ^ n * a 0 := by
  induction n <;> simp_all [pow_succ]

theorem six_mul_sum_range_succ_sq (n : ℕ) : 6 * ∑ i ∈ Finset.range n, (i + 1) ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem two_mul_sum_five_mul_add_three (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (5 * i + 3) = n * (5 * n + 1) := by
  induction n <;> simp_all [Finset.sum_range_succ, mul_add] <;> ring

theorem two_mul_sum_Icc_three_mul_sub_two (n : ℕ) : 2 * ∑ i ∈ Finset.Icc 1 n, (3 * (i : ℤ) - 2) = (n : ℤ) * (3 * (n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    linear_combination ih

theorem sum_Icc_inv_mul_succ (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / ((i : ℝ) * ((i : ℝ) + 1)) = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    field_simp
    ring

theorem sum_inv_three_step_products (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((3 * (i : ℝ) + 1) * (3 * (i : ℝ) + 4)) = (n : ℝ) / (3 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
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

theorem sum_Ico_two_pow (m n : ℕ) (h : m ≤ n) : ∑ i ∈ Finset.Ico m n, (2 : ℤ) ^ i = 2 ^ n - 2 ^ m := by simpa using geom_sum_Ico_mul (2 : ℤ) h

theorem sum_fib_even_index_range_succ (n : ℕ) : ∑ i ∈ Finset.range (n + 1), Nat.fib (2 * i) + 1 = Nat.fib (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, show 2*(k+1)+1 = 2*k+1+2 by ring, Nat.fib_add_two,
      show 2*(k+1) = 2*k+1+1 by ring]
    omega

theorem sum_choose_mul_neg_two_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℤ) * (-2) ^ i = (-1) ^ n := by
  rw [show (-1 : ℤ)^n = (-2 + 1)^n by norm_num, add_pow]
  simp [mul_comm]

theorem dvd_eleven_nine_pow_two_pow (n : ℕ) : (11 : ℤ) ∣ 3 ^ (2 * n + 2) + 2 ^ (6 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨9*m+5*2^(6*k+1), by linear_combination 9*hm⟩

theorem recurrence_double_add_three (a : ℕ → ℤ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * a n + 3) (n : ℕ) : a n = 2 ^ (n + 2) - 3 := by
  induction n with
  | zero => simp [h0]
  | succ k ih => rw [h, ih]; ring

theorem recurrence_triple_sub_two (a : ℕ → ℤ) (h0 : a 0 = 2) (h : ∀ n, a (n + 1) = 3 * a n - 2) (n : ℕ) : a n = 3 ^ n + 1 := by
  induction n <;> simp [*] <;> ring

theorem recurrence_roots_two_four (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 2) (h : ∀ n, a (n + 2) = 6 * a (n + 1) - 8 * a n) (n : ℕ) : a n = 4 ^ n - 2 ^ n := by
  induction n using Nat.twoStepInduction
  · simp [h0]
  · norm_num [h1]
  next k ih1 ih2 => rw [h, ih1, ih2]; ring

theorem recurrence_roots_four_neg_two (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 6) (h : ∀ n, a (n + 2) = 2 * a (n + 1) + 8 * a n) (n : ℕ) : a n = 4 ^ n - (-2) ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [h0]
    | 1 => norm_num [h1]
    | n+2 => rw [h, ih n (by omega), ih (n+1) (by omega)]; ring

theorem recurrence_fib_shift (a : ℕ → ℕ) (h0 : a 0 = 1) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) (n : ℕ) : a n = Nat.fib (n + 1) := by
  match n with
  | 0 => simp [h0]
  | 1 => simp [h1]
  | n + 2 =>
    rw [h, recurrence_fib_shift a h0 h1 h n, recurrence_fib_shift a h0 h1 h (n+1)]
    exact (Nat.fib_add_two.trans (add_comm _ _)).symm

theorem recurrence_square_increments_int (a : ℕ → ℤ) (h : ∀ n, a (n + 1) = a n + (n : ℤ) ^ 2) (n : ℕ) : 6 * a n = 6 * a 0 + (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast [h]
    linear_combination ih

theorem recurrence_one_sub (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 1 - a n) (n : ℕ) : 2 * a n = 1 - (-1) ^ n := by
  induction n <;> simp_all [pow_succ] <;> linarith

theorem recurrence_harmonic_two (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * a n / (2 + a n)) (n : ℕ) : a n = 2 / ((n : ℝ) + 2) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih]
    push_cast
    field_simp
    ring

theorem recurrence_double_mul_factorial (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * (n + 1) * a n) (n : ℕ) : a n = 2 ^ n * Nat.factorial n := by
  induction n with
  | zero => simp [h0]
  | succ k ih => rw [h, ih, Nat.factorial_succ]; ring

theorem recurrence_factorial_sub_one_mul (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + n * Nat.factorial n) (n : ℕ) : a n + 1 = Nat.factorial n := by
  induction n <;> simp_all [Nat.factorial_succ] <;> linarith

theorem recurrence_three_mul_add_three_pow (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 3 * a n + 3 ^ n) (n : ℕ) : 3 * a n = n * 3 ^ n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, pow_succ]
    nlinarith

theorem recurrence_le_geometric_bound (a : ℕ → ℝ) (r : ℝ) (hr : 0 ≤ r) (h : ∀ n, a (n + 1) ≤ r * a n) (n : ℕ) : a n ≤ a 0 * r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    nlinarith [h n, mul_le_mul_of_nonneg_left ih hr]

theorem recurrence_ge_arithmetic_bound (a : ℕ → ℝ) (h : ∀ n, a n + 1 ≤ a (n + 1)) (n : ℕ) : a 0 + (n : ℝ) ≤ a n := by
  induction n <;> simp at * <;> linarith [h ‹ℕ›]

theorem arithmetic_sequence_three_sum (a : ℕ → ℝ) (d : ℝ) (h : ∀ k, a (k + 1) = a k + d) (k : ℕ) : a k + a (k + 1) + a (k + 2) = 3 * a (k + 1) := by simp only [show k+2 = k+1+1 from rfl, h]; ring

theorem arithmetic_sequence_even_subsequence (a : ℕ → ℝ) (d : ℝ) (h : ∀ k, a (k + 1) = a k + d) (k : ℕ) : a (2 * (k + 1)) = a (2 * k) + 2 * d := by
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, h, h]
  ring

theorem geometric_sequence_even_subsequence (a : ℕ → ℝ) (r : ℝ) (h : ∀ k, a (k + 1) = r * a k) (k : ℕ) : a (2 * (k + 1)) = r ^ 2 * a (2 * k) := by
  rw [show 2*(k+1) = 2*k+1+1 by ring, h, h]
  ring

theorem geometric_sequence_mul_symmetric (a : ℕ → ℝ) (r : ℝ) (h : ∀ k, a (k + 1) = r * a k) (k : ℕ) : a k * a (k + 3) = a (k + 1) * a (k + 2) := by
  simp only [h]
  ring

theorem arithmetic_sequence_partial_sum_second_difference (a : ℕ → ℝ) (d : ℝ) (h : ∀ k, a (k + 1) = a k + d) (n : ℕ) : ∑ i ∈ Finset.range (n + 2), a i - 2 * ∑ i ∈ Finset.range (n + 1), a i + ∑ i ∈ Finset.range n, a i = d := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, h]
  ring

theorem arithmetic_sequence_sum_inv_telescope (a : ℕ → ℝ) (d : ℝ) (h : ∀ k, a (k + 1) = a k + d) (hne : ∀ k, a k ≠ 0) (n : ℕ) : ∑ i ∈ Finset.range n, d / (a i * a (i + 1)) = 1 / a 0 - 1 / a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show d = a (n+1) - a n by rw [h]; ring]
    field_simp [hne]
    ring

theorem geometric_sequence_tendsto_atTop (a : ℕ → ℝ) (r : ℝ) (hr : 1 < r) (h0 : 0 < a 0) (h : ∀ k, a (k + 1) = r * a k) : Filter.Tendsto a Filter.atTop Filter.atTop := by
  rw [show a = fun n => a 0 * r ^ n from funext fun n => by induction n <;> simp [h, *, pow_succ] <;> ring]
  exact (tendsto_pow_atTop_atTop_of_one_lt hr).const_mul_atTop h0

theorem tsum_succ_mul_half_pow : ∑' n : ℕ, ((n : ℝ) + 1) * ((1 : ℝ) / 2) ^ n = 4 := by
  simp_rw [add_one_mul]
  rw [((hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1/2) (by rw [Real.norm_eq_abs, abs_of_pos] <;> norm_num)).add hasSum_geometric_two).tsum_eq]
  norm_num

theorem tsum_half_pow_two_mul : ∑' n : ℕ, ((1 : ℝ) / 2) ^ (2 * n) = 4 / 3 := by
  simp_rw [pow_mul]
  rw [tsum_geometric_of_lt_one] <;> norm_num

theorem geom_sum_ge_card (x : ℝ) (hx : 1 ≤ x) (n : ℕ) : (n : ℝ) ≤ ∑ i ∈ Finset.range n, x ^ i := by
  simpa using Finset.card_nsmul_le_sum (Finset.range n) (fun i => x ^ i) 1 fun i _ => one_le_pow₀ hx

theorem geom_sum_le_card (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ (n : ℝ) := by
  simpa using Finset.sum_le_card_nsmul (Finset.range n) (fun i => x ^ i) 1 fun i _ => pow_le_one₀ h0 h1

theorem five_mul_sum_quad_products (n : ℕ) : 5 * ∑ i ∈ Finset.range n, (i + 1) * (i + 2) * (i + 3) * (i + 4) = n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem two_mul_sum_succ_mul_choose (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), (i + 1) * n.choose i = (n + 2) * 2 ^ n := by
  rw [two_mul]
  nth_rw 1 [← Finset.sum_range_reflect]
  rw [← Finset.sum_add_distrib, ← Nat.sum_range_choose, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp at hj
  simp only [Nat.add_sub_cancel]
  rw [Nat.choose_symm hj, ← add_mul]
  congr 1
  omega

theorem fib_sq_add_two_sub_sq (n : ℕ) : (Nat.fib (n + 2) : ℤ) ^ 2 - (Nat.fib n : ℤ) ^ 2 = (Nat.fib (2 * n + 2) : ℤ) := by
  have h : Nat.fib (2 * n + 2) = Nat.fib (n + 1) * Nat.fib n + Nat.fib (n + 2) * Nat.fib (n + 1) := by
    rw [show 2 * n + 2 = n + 1 + n + 1 by ring]
    exact Nat.fib_add _ _
  rw [h, Nat.fib_add_two]
  push_cast
  ring

theorem two_mul_fib_le_fib_add_two (n : ℕ) : 2 * Nat.fib n ≤ Nat.fib (n + 2) := by
  have := @Nat.fib_le_fib_succ n
  rw [Nat.fib_add_two]
  omega

theorem sum_range_succ_div_two_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (i : ℝ) / 2 ^ i = 2 - ((n : ℝ) + 2) / 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    push_cast
    field_simp
    ring

theorem geom_sum_third_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, ((1 : ℝ) / 3) ^ i = 3 / 2 * (1 - ((1 : ℝ) / 3) ^ n) := by
  rw [geom_sum_eq (by norm_num)]
  ring

theorem sum_inv_sqrt_add_telescope (n : ℕ) : ∑ i ∈ Finset.range n, 1 / (Real.sqrt ((i : ℝ) + 1) + Real.sqrt ((i : ℝ) + 2)) = Real.sqrt ((n : ℝ) + 1) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [show (n:ℝ) + 1 + 1 = n + 2 by ring]
    have ha := Real.sq_sqrt (by positivity : (0:ℝ) ≤ n + 1)
    have hb := Real.sq_sqrt (by positivity : (0:ℝ) ≤ n + 2)
    rw [show 1 / (Real.sqrt ((n:ℝ) + 1) + Real.sqrt ((n:ℝ) + 2)) = Real.sqrt ((n:ℝ) + 2) - Real.sqrt ((n:ℝ) + 1) by
      rw [div_eq_iff (by positivity)]
      nlinarith]
    ring

theorem two_mul_double_sum_add_rect (m n : ℕ) : 2 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, ((i : ℤ) + (j : ℤ)) = (m : ℤ) * (n : ℤ) * ((m : ℤ) + (n : ℤ) - 2) := by
  have h1 : ∀ n : ℕ, 2 * ∑ j ∈ Finset.range n, (j:ℤ) = (n:ℤ) * ((n:ℤ) - 1) := fun n => by
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_add_distrib, mul_add, h1]
    push_cast [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring

theorem recurrence_sqrt_two_bound (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = Real.sqrt (2 + a n)) (n : ℕ) : a n ≤ 2 := by
  induction n with
  | zero => norm_num [h0]
  | succ k ih =>
    rw [h, Real.sqrt_le_iff]
    constructor <;> nlinarith

theorem tendsto_partial_sums_half_pow_succ : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ (i + 1)) Filter.atTop (nhds 1) := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ (i + 1) = 1 - ((1 : ℝ) / 2) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  simp only [h]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ) < 1)).const_sub 1

theorem four_mul_sum_triple_products_range (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i : ℤ) * ((i : ℤ) + 1) * ((i : ℤ) + 2) = ((n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) + 1) * ((n : ℤ) + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem three_mul_sum_neg_half_pow (n : ℕ) : 3 * ∑ i ∈ Finset.range n, ((-1 : ℝ) / 2) ^ i = 2 * (1 - ((-1 : ℝ) / 2) ^ n) := by
  rw [geom_sum_eq (by norm_num)]
  ring

theorem two_pow_mul_factorial_le_factorial_two_mul (n : ℕ) : 2 ^ n * Nat.factorial n ≤ Nat.factorial (2 * n) := Nat.two_pow_mul_factorial_le_factorial_two_mul n

end FiniteSums
