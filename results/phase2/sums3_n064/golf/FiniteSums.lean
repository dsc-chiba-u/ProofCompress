import Mathlib

namespace FiniteSums

theorem gauss_sum_range (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by rw [mul_comm, Finset.sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]

theorem geom_sum_mul_ratio_sub_one (a r : ℝ) (n : ℕ) : ∑ i ∈ Finset.range n, a * r ^ i * (r - 1) = a * (r ^ n - 1) := by
  rw [← geom_sum_mul, Finset.sum_mul, Finset.mul_sum]
  simp [mul_assoc]

theorem sum_fib_range (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib i + 1 = Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.fib_add_two]
    omega

theorem sum_fib_odd_indices (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (2 * i + 1) = Nat.fib (2 * n) := by
  induction n <;> simp_all [Finset.sum_range_succ, mul_add, Nat.fib_add_two]

theorem sum_fib_even_indices (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (2 * i + 2) + 1 = Nat.fib (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, show 2*(n+1)+1 = 2*n+3 by ring]
    have h : Nat.fib (2*n+3) = Nat.fib (2*n+1) + Nat.fib (2*n+2) := Nat.fib_add_two
    omega

theorem recurrence_second_order_five_six (a : ℕ → ℝ) (h0 : a 0 = 2) (h1 : a 1 = 5) (h : ∀ n, a (n + 2) = 5 * a (n + 1) - 6 * a n) : ∀ n, a n = 2 ^ n + 3 ^ n := by
  have key : ∀ n, a n = 2 ^ n + 3 ^ n ∧ a (n+1) = 2 ^ (n+1) + 3 ^ (n+1) := fun n => by
    induction n with
    | zero => norm_num [h0, h1]
    | succ k ih => exact ⟨ih.2, by rw [h k, ih.2, ih.1]; ring⟩
  exact fun n => (key n).1

theorem sum_odd_squares (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * i + 1) ^ 2 + n = 4 * n ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ]; nlinarith

theorem arithmetic_sequence_middle_term (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : 2 * a (n + 1) = a n + a (n + 2) := by linarith [h n, (h (n+1) : a (n+2) = _)]

theorem sum_Icc_squares_real (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n <;> simp [Finset.sum_Icc_succ_top, *] <;> ring

theorem recurrence_affine_closed_form (a : ℕ → ℝ) (r c : ℝ) (hr : r ≠ 1) (h : ∀ n, a (n + 1) = r * a n + c) : ∀ n, a n = r ^ n * (a 0 - c / (1 - r)) + c / (1 - r) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h, ih]
    field_simp [sub_ne_zero.2 hr.symm]
    ring

theorem recurrence_telescoping_inverse (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) : ∀ n, a n = 1 - 1 / ((n : ℝ) + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih]
    push_cast
    field_simp
    ring

theorem geometric_sequence_strictMono (a : ℕ → ℝ) (r : ℝ) (hr : 1 < r) (h0 : 0 < a 0) (h : ∀ n, a (n + 1) = r * a n) : StrictMono a := by
  have hpos : ∀ n, 0 < a n := fun n => by
    induction n with
    | zero => exact h0
    | succ k ih => rw [h]; nlinarith
  refine strictMono_nat_of_lt_succ fun n => ?_
  rw [h]
  nlinarith [hpos n]

theorem prod_pow_range_sq (x : ℝ) (n : ℕ) : (∏ i ∈ Finset.range (n + 1), x ^ i) ^ 2 = x ^ (n * (n + 1)) := by
  rw [Finset.prod_pow_eq_pow_sum, ← pow_mul, Finset.sum_range_id_mul_two, Nat.add_sub_cancel, Nat.mul_comm]

theorem sum_even_squares (n : ℕ) : 3 * ∑ i ∈ Finset.range (n + 1), (2 * i) ^ 2 = 2 * n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_choose_mul_two_pow (n : ℕ) : ∑ k ∈ Finset.range (n + 1), 2 ^ k * n.choose k = 3 ^ n := by simpa using (add_pow (2:ℕ) 1 n).symm

theorem sum_sq_le_cube (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih, sq_nonneg k, Nat.zero_le k]

theorem telescoping_sum_factorial_inverse (n : ℕ) : ∑ i ∈ Finset.range n, ((i : ℝ) + 1) / ((Nat.factorial (i + 2) : ℕ) : ℝ) = 1 - 1 / ((Nat.factorial (n + 1) : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show n + 2 = n + 1 + 1 from rfl, Nat.factorial_succ (n+1)]
    have hF : (0:ℝ) < ((Nat.factorial (n + 1) : ℕ) : ℝ) := by positivity
    push_cast
    field_simp
    try ring

theorem arithmetic_sequence_add_index (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (m n : ℕ) : a (m + n) = a m + a n - a 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [← add_assoc, h, h, ih]; ring

theorem geometric_sequence_add_index (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (m n : ℕ) : a 0 * a (m + n) = a m * a n := by
  have key : ∀ n, a n = r ^ n * a 0 := fun n => by
    induction n <;> simp [h, *] <;> ring
  rw [key (m + n), key m, key n]
  ring

theorem geometric_sequence_partial_sum (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : (r - 1) * ∑ i ∈ Finset.range n, a i = a 0 * (r ^ n - 1) := by
  have h1 : ∀ n, a n = a 0 * r ^ n := fun n => by
    induction n <;> simp [h, pow_succ, *] <;> ring
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, h1 k]; ring

theorem recurrence_add_cube_increment (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 3 * n ^ 2 + 3 * n + 1) : ∀ n, a n = n ^ 3 := by
  intro n
  induction n <;> simp_all <;> ring

theorem recurrence_triangular_numbers (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + n + 1) : ∀ n, 2 * a n = n * (n + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [h]; nlinarith

theorem sum_succ_squares_closed_form (n : ℕ) : 6 * ∑ i ∈ Finset.range n, (i + 1) ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem recurrence_add_square_real (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n : ℝ) ^ 2) : ∀ n, a n = ((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1) / 6 := by
  intro n
  induction n <;> simp_all <;> ring

theorem recurrence_double_plus_two_pow_mul (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 2 ^ n) : ∀ n, 2 * a n = n * 2 ^ n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [h, pow_succ]; nlinarith

theorem recurrence_second_order_three_two (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 3 * a (n + 1) - 2 * a n) : ∀ n, a n = 2 ^ n - 1 := by
  have key : ∀ n, a n = 2 ^ n - 1 ∧ a (n + 1) = 2 ^ (n + 1) - 1 := fun n => by
    induction n with
    | zero => norm_num [h0, h1]
    | succ k ih => exact ⟨ih.2, by rw [show k + 1 + 1 = k + 2 from rfl, h, ih.1, ih.2]; ring⟩
  exact fun n => (key n).1

theorem geom_sum_alternating_mul (x : ℝ) (n : ℕ) : (1 + x) * ∑ i ∈ Finset.range n, (-x) ^ i = 1 - (-x) ^ n := by simpa using mul_neg_geom_sum (-x) n

theorem two_pow_le_factorial_succ (n : ℕ) : 2 ^ n ≤ Nat.factorial (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.factorial_succ (n+1), mul_comm]
    exact Nat.mul_le_mul (by omega) ih

theorem sum_two_pow_succ (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ (i + 1) + 2 = 2 ^ (n + 1) := by
  induction n <;> simp_all [Finset.sum_range_succ, pow_succ] <;> omega

theorem geom_sum_half_shifted_finite (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

theorem geometric_sequence_shift (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (m k : ℕ) : a (m + k) = a m * r ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [← add_assoc, h, ih]; ring

theorem sum_choose_mul_pow_real (x : ℝ) (n : ℕ) : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * x ^ k = (1 + x) ^ n := by
  rw [add_comm 1 x, add_pow]
  simp [mul_comm]

theorem fib_add_six_eq (n : ℕ) : Nat.fib (n + 6) = 4 * Nat.fib (n + 3) + Nat.fib n := by
  simp only [Nat.fib_add_two] <;> ring

theorem le_geom_sum_of_one_le (x : ℝ) (hx : 1 ≤ x) (n : ℕ) : (n : ℝ) ≤ ∑ i ∈ Finset.range n, x ^ i := by
  calc (n : ℝ) = ∑ i ∈ Finset.range n, (1:ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => one_le_pow₀ hx

theorem sq_le_two_pow_of_four_le (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith [Nat.mul_le_mul_left n hn]

theorem sum_range_cubes_real (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) ^ 3 = ((n : ℝ) * ((n : ℝ) - 1) / 2) ^ 2 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem two_pow_lt_factorial_of_four_le (n : ℕ) (hn : 4 ≤ n) : 2 ^ n < Nat.factorial n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ, pow_succ]
    nlinarith [Nat.factorial_pos n]

theorem sum_inv_sqrt_le_two_sqrt (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / Real.sqrt ((i : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h3 := Real.sq_sqrt (by positivity : (0:ℝ) ≤ k+1)
    have h4 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k)
    have key : 1 / Real.sqrt ((k:ℝ)+1) ≤ 2 * Real.sqrt ((k:ℝ)+1) - 2 * Real.sqrt (k:ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (Real.sqrt ((k:ℝ)+1) - Real.sqrt (k:ℝ))]
    push_cast
    linarith

theorem recurrence_second_order_three_neg_two (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 5) (h : ∀ n, a (n + 2) = a (n + 1) + 6 * a n) : ∀ n, a n = 3 ^ n - (-2) ^ n := by
  have key : ∀ n, a n = 3 ^ n - (-2) ^ n ∧ a (n+1) = 3 ^ (n+1) - (-2) ^ (n+1) := fun n => by
    induction n with
    | zero => norm_num [h0, h1]
    | succ k ih => exact ⟨ih.2, by rw [h k, ih.1, ih.2]; ring⟩
  exact fun n => (key n).1

theorem recurrence_second_order_three_neg_one (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 4) (h : ∀ n, a (n + 2) = 2 * a (n + 1) + 3 * a n) : ∀ n, a n = 3 ^ n - (-1) ^ n := by
  have key : ∀ n, a n = 3 ^ n - (-1) ^ n ∧ a (n+1) = 3 ^ (n+1) - (-1) ^ (n+1) := fun n => by
    induction n with
    | zero => norm_num [h0, h1]
    | succ k ih => exact ⟨ih.2, by rw [h k, ih.1, ih.2]; ring⟩
  exact fun n => (key n).1

theorem recurrence_add_succ_mul_factorial (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n + 1) * Nat.factorial (n + 1)) : ∀ n, a n + 1 = Nat.factorial (n + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, Nat.factorial_succ (n+1), ← ih]
    ring

theorem recurrence_fibonacci_pos (a : ℕ → ℝ) (h0 : 0 < a 0) (h1 : 0 < a 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, 0 < a n := by
  intro n
  induction n using Nat.twoStepInduction
  · exact h0
  · exact h1
  · linarith [h ‹ℕ›]

theorem recurrence_ratio_linear (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n * ((n : ℝ) + 2) / ((n : ℝ) + 1)) : ∀ n, a n = (n : ℝ) + 1 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih]
    push_cast
    field_simp <;> ring

theorem recurrence_three_minus_prev_eq_fib_even (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 3 * a (n + 1) - a n) : ∀ n, a n = (Nat.fib (2 * n) : ℤ) := by
  have key : ∀ n, a n = (Nat.fib (2 * n) : ℤ) ∧ a (n+1) = (Nat.fib (2 * (n+1)) : ℤ) := by
    intro n
    induction n with
    | zero => simp [h0, h1, Nat.fib_two]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [h, ih.1, ih.2, show 2*(n+1) = 2*n+2 by ring, show 2*(n+1+1) = 2*n+4 by ring]
      have g1 : (Nat.fib (2*n+4) : ℤ) = Nat.fib (2*n+2) + Nat.fib (2*n+3) := by
        exact_mod_cast Nat.fib_add_two (n := 2*n+2)
      have g2 : (Nat.fib (2*n+3) : ℤ) = Nat.fib (2*n+1) + Nat.fib (2*n+2) := by
        exact_mod_cast Nat.fib_add_two (n := 2*n+1)
      have g3 : (Nat.fib (2*n+2) : ℤ) = Nat.fib (2*n) + Nat.fib (2*n+1) := by
        exact_mod_cast Nat.fib_add_two (n := 2*n)
      linarith
  exact fun n => (key n).1

theorem arithmetic_sequence_reflect (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n i : ℕ) (hi : i ≤ n) : a i + a (n - i) = a 0 + a n := by
  have key : ∀ k : ℕ, a k = a 0 + k * d := fun k => by
    induction k <;> simp [*, add_mul] <;> ring
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_sub_cancel_left, key i, key j, key (i + j)]
  push_cast
  ring

theorem tsum_inv_gap_two_products : ∑' n : ℕ, (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 3)) = 3 / 4 := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1:ℝ)/(((i:ℝ)+1)*((i:ℝ)+3)) = 3/4 - (1/2)*(1/((n:ℝ)+1) + 1/((n:ℝ)+2)) := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h2 : Filter.Tendsto (fun n : ℕ => 1/((n:ℝ)+2)) Filter.atTop (nhds 0) :=
    ((Filter.tendsto_add_atTop_iff_nat 1).mpr h1).congr fun n => by
      push_cast
      ring_nf
  have t := (tendsto_const_nhds (x := (3/4:ℝ))).sub ((h1.add h2).const_mul (1/2:ℝ))
  rw [show (3/4:ℝ) - 1/2*(0+0) = 3/4 by norm_num] at t
  exact ((hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity) _).mpr (t.congr fun n => (h n).symm)).tsum_eq

theorem geometric_sequence_outer_inner_product (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : a n * a (n + 3) = a (n + 1) * a (n + 2) := by
  rw [show a (n+3) = r * a (n+2) from h _, show a (n+2) = r * a (n+1) from h _, h n]
  ring

theorem sum_Icc_geometric_mul_sub_one (x : ℝ) (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, x ^ i * (x - 1) = x ^ (n + 1) - x := by
  induction n <;> simp [Finset.sum_Icc_succ_top, *] <;> ring

theorem sum_triangular_numbers_closed_form (n : ℕ) : 6 * ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1), j = n * (n + 1) * (n + 2) := by
  have h : ∀ i : ℕ, 2 * ∑ j ∈ Finset.range (i + 1), j = i * (i + 1) := by
    intro i
    induction i with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; nlinarith [h (n + 1)]

theorem sum_quartic_consecutive_products (n : ℕ) : 5 * ∑ i ∈ Finset.range (n + 1), i * (i + 1) * (i + 2) * (i + 3) = n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem arithmetic_sequence_sum_odd_length (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : ∑ i ∈ Finset.range (2 * n + 1), a i = (2 * (n : ℝ) + 1) * a n := by
  have ha : ∀ i : ℕ, a i = a 0 + (i : ℝ) * d := fun i => by
    induction i <;> simp [h, *] <;> ring
  have hs : ∀ m : ℕ, ∑ i ∈ Finset.range m, a i = (m : ℝ) * a 0 + d * ((m : ℝ) * ((m : ℝ) - 1)) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, ha k]
      push_cast
      ring
  rw [hs, ha n]
  push_cast
  ring

theorem arithmetic_sequence_tendsto_atTop (a : ℕ → ℝ) (d : ℝ) (hd : 0 < d) (h : ∀ n, a (n + 1) = a n + d) : Filter.Tendsto a Filter.atTop Filter.atTop := by
  have h1 : ∀ n : ℕ, a n = a 0 + (n : ℝ) * d := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [h, ih]
      push_cast
      ring
  rw [funext h1]
  exact Filter.tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hd)

theorem recurrence_continued_fraction_two (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 1 / (2 - a n)) : ∀ n, a n = (n : ℝ) / ((n : ℝ) + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have h1 : (n:ℝ) + 1 ≠ 0 := by positivity
    rw [h, ih, show 2 - (n:ℝ) / ((n:ℝ) + 1) = ((n:ℝ) + 2) / ((n:ℝ) + 1) by field_simp; ring, one_div_div]
    push_cast
    ring

theorem recurrence_mul_succ_factorial (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = (n + 2) * a n) : ∀ n, a n = Nat.factorial (n + 1) := by
  intro n
  induction n <;> simp_all [Nat.factorial_succ]

theorem recurrence_add_geometric_real (r : ℝ) (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + r ^ n) : ∀ n, (r - 1) * a n = r ^ n - 1 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [h]; linear_combination ih

theorem geom_sum_three_real (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (3 : ℝ) ^ i = 3 ^ n - 1 := by rw [← geom_sum_mul]; ring

theorem tsum_geometric_succ_general (x : ℝ) (hx : |x| < 1) : ∑' n : ℕ, x ^ (n + 1) = x / (1 - x) := by
  simp_rw [pow_succ, tsum_mul_right, tsum_geometric_of_abs_lt_one hx, div_eq_inv_mul]

theorem arithmetic_sequence_sum_even_length (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : ∑ i ∈ Finset.range (2 * n + 2), a i = ((n : ℝ) + 1) * (a n + a (n + 1)) := by
  have hc : ∀ i : ℕ, a i = a 0 + (i : ℝ) * d := fun i => by
    induction i <;> simp [h, *] <;> ring
  have key : ∀ m : ℕ, ∑ i ∈ Finset.range m, a i = (m : ℝ) * a 0 + d * ((m : ℝ) * ((m : ℝ) - 1) / 2) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hc k]
      push_cast
      ring
  rw [key, hc n, hc (n + 1)]
  push_cast
  ring

theorem sum_double_range_add (n : ℕ) : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (i + j)) + n ^ 2 = n ^ 3 := by
  have h : ∀ m : ℕ, (∑ i ∈ Finset.range m, i) * 2 + m = m^2 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      nlinarith [ih]
  have h1 : ∀ i : ℕ, ∑ j ∈ Finset.range n, (i + j) = n * i + ∑ j ∈ Finset.range n, j :=
    fun i => by rw [Finset.sum_add_distrib]; simp
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h2 : n * ((∑ i ∈ Finset.range n, i) * 2 + n) = n * n^2 := by rw [h n]
  nlinarith [h2]

theorem sum_choose_range_missing_top (n : ℕ) : (∑ k ∈ Finset.range (n + 1), (n + 1).choose k) + 1 = 2 ^ (n + 1) := by simpa [Finset.sum_range_succ] using Nat.sum_range_choose (n+1)

theorem sum_range_four_mul_add_three (n : ℕ) : ∑ i ∈ Finset.range n, (4 * i + 3) = n * (2 * n + 1) := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem tsum_geometric_difference : ∑' n : ℕ, ((1 / 2 : ℝ) ^ n - (1 / 3 : ℝ) ^ n) = 1 / 2 := ((hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).sub
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num))).tsum_eq.trans (by norm_num)

theorem arithmetic_sequence_sum_even_indices (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : ∑ i ∈ Finset.range n, a (2 * i) = (n : ℝ) * a 0 + (n : ℝ) * ((n : ℝ) - 1) * d := by
  have hk : ∀ k : ℕ, a k = a 0 + (k : ℝ) * d := by
    intro k
    induction k <;> simp [h, *] <;> ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, hk (2 * n)]
    push_cast
    ring

end FiniteSums
