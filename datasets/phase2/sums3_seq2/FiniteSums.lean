import Mathlib

namespace FiniteSums

theorem recurrence_fibonacci_pos (a : ℕ → ℝ) (h0 : 0 < a 0) (h1 : 0 < a 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, 0 < a n := by
  have key : ∀ n, 0 < a n ∧ 0 < a (n+1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [h k]
      linarith [ih.1, ih.2]
  intro n
  exact (key n).1

theorem sum_choose_mul_two_pow (n : ℕ) : ∑ k ∈ Finset.range (n + 1), 2 ^ k * n.choose k = 3 ^ n := by
  calc ∑ k ∈ Finset.range (n + 1), 2 ^ k * n.choose k = (2 + 1) ^ n := by
        rw [add_pow]
        simp
    _ = 3 ^ n := by norm_num

theorem recurrence_mul_succ_factorial (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = (n + 2) * a n) : ∀ n, a n = Nat.factorial (n + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, ih, Nat.factorial_succ (k+1)]

theorem recurrence_affine_closed_form (a : ℕ → ℝ) (r c : ℝ) (hr : r ≠ 1) (h : ∀ n, a (n + 1) = r * a n + c) : ∀ n, a n = r ^ n * (a 0 - c / (1 - r)) + c / (1 - r) := by
  intro n
  have hne : (1 - r) ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  have hL : c / (1 - r) * (1 - r) = c := div_mul_cancel₀ c hne
  induction n with
  | zero => simp
  | succ k ih =>
    rw [h k, ih]
    linear_combination (-1 : ℝ) * hL

theorem sum_succ_squares_closed_form (n : ℕ) : 6 * ∑ i ∈ Finset.range n, (i + 1) ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_fib_even_indices (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (2 * i + 2) + 1 = Nat.fib (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have this : 2*(n+1)+1 = (2*n+1)+2 := by ring
    have e : Nat.fib (2*n+1+2) = Nat.fib (2*n+1) + Nat.fib (2*n+2) := Nat.fib_add_two
    rw [this]
    omega

theorem prod_pow_range_sq (x : ℝ) (n : ℕ) : (∏ i ∈ Finset.range (n + 1), x ^ i) ^ 2 = x ^ (n * (n + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, mul_pow, ih, ← pow_mul, ← pow_add]
    congr 1
    ring

theorem recurrence_triangular_numbers (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + n + 1) : ∀ n, 2 * a n = n * (n + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k]
    nlinarith [ih]

lemma arith_seq_closed_aux (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) : ∀ k : ℕ, a k = a 0 + (k : ℝ) * d := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [h k, ih]
    push_cast
    ring

theorem arithmetic_sequence_sum_even_indices (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : ∑ i ∈ Finset.range n, a (2 * i) = (n : ℝ) * a 0 + (n : ℝ) * ((n : ℝ) - 1) * d := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, arith_seq_closed_aux a d h (2 * k)]
    push_cast
    ring

lemma geom_seq_closed_aux (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) : ∀ k : ℕ, a k = r ^ k * a 0 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [h k, ih]
    ring

theorem geometric_sequence_partial_sum (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : (r - 1) * ∑ i ∈ Finset.range n, a i = a 0 * (r ^ n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, geom_seq_closed_aux a r h k]
    ring

theorem sum_inv_sqrt_le_two_sqrt (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / Real.sqrt ((i : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have ha : 0 < Real.sqrt ((k:ℝ)+1) := Real.sqrt_pos.2 (by positivity)
    have hb : 0 ≤ Real.sqrt (k:ℝ) := Real.sqrt_nonneg _
    have ha2 : Real.sqrt ((k:ℝ)+1) ^ 2 = (k:ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hb2 : Real.sqrt (k:ℝ) ^ 2 = (k:ℝ) := Real.sq_sqrt (by positivity)
    have key : (1:ℝ) / Real.sqrt ((k:ℝ)+1) ≤ 2 * Real.sqrt ((k:ℝ)+1) - 2 * Real.sqrt (k:ℝ) := by
      rw [div_le_iff₀ ha]
      nlinarith [sq_nonneg (Real.sqrt ((k:ℝ)+1) - Real.sqrt (k:ℝ))]
    push_cast
    linarith

theorem recurrence_second_order_five_six (a : ℕ → ℝ) (h0 : a 0 = 2) (h1 : a 1 = 5) (h : ∀ n, a (n + 2) = 5 * a (n + 1) - 6 * a n) : ∀ n, a n = 2 ^ n + 3 ^ n := by
  have key : ∀ n, a n = 2 ^ n + 3 ^ n ∧ a (n+1) = 2 ^ (n+1) + 3 ^ (n+1) := by
    intro n
    induction n with
    | zero => 
      constructor
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show k + 1 + 1 = k + 2 by ring, h k, ih.1, ih.2]
      ring
  intro n
  exact (key n).1

theorem recurrence_double_plus_two_pow_mul (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 2 ^ n) : ∀ n, 2 * a n = n * 2 ^ n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k]
    have e : 2 * (2 * a k + 2^k) = 2 * (2 * a k) + 2 * 2^k := by ring
    rw [e, ih]
    push_cast
    ring

theorem sum_sq_le_cube (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have : (k+1)^3 = k^3 + 3*k^2 + 3*k + 1 := by ring
    rw [this]
    nlinarith [Nat.zero_le (k^2), Nat.zero_le k]

theorem recurrence_continued_fraction_two (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 1 / (2 - a n)) : ∀ n, a n = (n : ℝ) / ((n : ℝ) + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, ih]
    have hk : (k:ℝ) + 1 ≠ 0 := by positivity
    have e : 2 - (k:ℝ)/((k:ℝ)+1) = ((k:ℝ)+2)/((k:ℝ)+1) := by
      rw [eq_div_iff hk, sub_mul, div_mul_cancel₀ _ hk]
      ring
    rw [e, one_div_div]
    push_cast
    congr 1
    ring

theorem arithmetic_sequence_reflect (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n i : ℕ) (hi : i ≤ n) : a i + a (n - i) = a 0 + a n := by
  rw [arith_seq_closed_aux a d h i, arith_seq_closed_aux a d h (n - i), arith_seq_closed_aux a d h n, Nat.cast_sub hi]
  ring

theorem sum_quartic_consecutive_products (n : ℕ) : 5 * ∑ i ∈ Finset.range (n + 1), i * (i + 1) * (i + 2) * (i + 3) = n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem geometric_sequence_strictMono (a : ℕ → ℝ) (r : ℝ) (hr : 1 < r) (h0 : 0 < a 0) (h : ∀ n, a (n + 1) = r * a n) : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hr0 : 0 < r := by linarith
  have hp : 0 < a n := by
    rw [geom_seq_closed_aux a r h n]
    positivity
  rw [h n]
  nlinarith [mul_pos (sub_pos.2 hr) hp]

lemma tsum_inv_gap_two_aux (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 3)) = 3 / 4 - (1/2) * (1 / ((n:ℝ) + 1) + 1 / ((n:ℝ) + 2)) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : (k:ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k:ℝ) + 2 ≠ 0 := by positivity
    have h3 : (k:ℝ) + 3 ≠ 0 := by positivity
    have h4 : (k:ℝ) + 1 + 1 ≠ 0 := by positivity
    have h5 : (k:ℝ) + 1 + 2 ≠ 0 := by positivity
    field_simp
    ring

theorem tsum_inv_gap_two_products : ∑' n : ℕ, (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 3)) = 3 / 4 := by
  have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h2 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
    have := (Filter.tendsto_add_atTop_iff_nat 1).2 h1
    refine this.congr (fun n => ?_)
    push_cast
    ring_nf
  have h3 : Filter.Tendsto (fun n : ℕ => (3 : ℝ) / 4 - (1/2) * (1 / ((n:ℝ) + 1) + 1 / ((n:ℝ) + 2))) Filter.atTop (nhds (3/4 - (1/2) * (0 + 0))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul (h1.add h2))
  have e : (3:ℝ)/4 - 1/2 * (0 + 0) = 3/4 := by norm_num
  rw [e] at h3
  have hs : HasSum (fun n : ℕ => (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 3))) (3/4) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity) _).2 ?_
    exact h3.congr (fun n => (tsum_inv_gap_two_aux n).symm)
  exact hs.tsum_eq

theorem recurrence_add_succ_mul_factorial (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n + 1) * Nat.factorial (n + 1)) : ∀ n, a n + 1 = Nat.factorial (n + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, Nat.factorial_succ (k+1)]
    have e : a k + (k + 1) * Nat.factorial (k + 1) + 1 = (a k + 1) + (k + 1) * Nat.factorial (k + 1) := by ring
    rw [e, ih]
    ring

theorem recurrence_ratio_linear (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n * ((n : ℝ) + 2) / ((n : ℝ) + 1)) : ∀ n, a n = (n : ℝ) + 1 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, ih]
    have hk : (k:ℝ) + 1 ≠ 0 := by positivity
    rw [mul_div_cancel_left₀ _ hk]
    push_cast
    ring

theorem recurrence_telescoping_inverse (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) : ∀ n, a n = 1 - 1 / ((n : ℝ) + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, ih]
    push_cast
    have h1 : (k:ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k:ℝ) + 2 ≠ 0 := by positivity
    have h4 : (k:ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

theorem sum_Icc_geometric_mul_sub_one (x : ℝ) (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, x ^ i * (x - 1) = x ^ (n + 1) - x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), ih]
    ring

theorem recurrence_add_cube_increment (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 3 * n ^ 2 + 3 * n + 1) : ∀ n, a n = n ^ 3 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, ih]
    ring

theorem arithmetic_sequence_sum_odd_length (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : ∑ i ∈ Finset.range (2 * n + 1), a i = (2 * (n : ℝ) + 1) * a n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have e1 := arith_seq_closed_aux a d h (2*k+1)
    have e2 := arith_seq_closed_aux a d h (2*k+1+1)
    have e3 := arith_seq_closed_aux a d h (k+1)
    have e4 := arith_seq_closed_aux a d h k
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, e2, e1, e3, e4]
    push_cast
    ring

theorem gauss_sum_range (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem geometric_sequence_add_index (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (m n : ℕ) : a 0 * a (m + n) = a m * a n := by
  have e := geom_seq_closed_aux a r h
  rw [e (m + n), e m, e n]
  ring

theorem sum_odd_squares (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * i + 1) ^ 2 + n = 4 * n ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem recurrence_second_order_three_two (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 3 * a (n + 1) - 2 * a n) : ∀ n, a n = 2 ^ n - 1 := by
  have key : ∀ n, a n = 2 ^ n - 1 ∧ a (n+1) = 2 ^ (n+1) - 1 := by
    intro n
    induction n with
    | zero =>
      constructor
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show k + 1 + 1 = k + 2 by ring, h k, ih.1, ih.2]
      ring
  intro n
  exact (key n).1

theorem sum_Icc_squares_real (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), ih]
    push_cast
    ring

theorem geom_sum_alternating_mul (x : ℝ) (n : ℕ) : (1 + x) * ∑ i ∈ Finset.range n, (-x) ^ i = 1 - (-x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_choose_range_missing_top (n : ℕ) : (∑ k ∈ Finset.range (n + 1), (n + 1).choose k) + 1 = 2 ^ (n + 1) := by
  have := Nat.sum_range_choose (n+1)
  rw [Finset.sum_range_succ, Nat.choose_self] at this
  exact this

end FiniteSums
