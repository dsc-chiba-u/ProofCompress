import Mathlib

namespace FiniteSums

theorem arithmetic_sequence_reflect (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n i : ℕ) (hi : i ≤ n) : a i + a (n - i) = a 0 + a n := by
  have key : ∀ k : ℕ, a k = a 0 + k * d := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [h k, ih]
      push_cast
      ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_sub_cancel_left]
  rw [key i, key m, key (i + m)]
  push_cast
  ring

theorem sum_fib_even_indices (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (2 * i + 2) + 1 = Nat.fib (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : 2*(n+1)+1 = (2*n+1)+2 := by ring
    have h3 : Nat.fib (2*n+1+2) = Nat.fib (2*n+1) + Nat.fib (2*n+2) :=
      Nat.fib_add_two
    rw [h1, h3]
    omega

theorem geometric_sequence_add_index (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (m n : ℕ) : a 0 * a (m + n) = a m * a n := by
  have key : ∀ k : ℕ, a k = a 0 * r ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [h k, ih]
      ring
  rw [key (m + n), key m, key n]
  ring

theorem arithmetic_sequence_sum_odd_length (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : ∑ i ∈ Finset.range (2 * n + 1), a i = (2 * (n : ℝ) + 1) * a n := by
  have key : ∀ k : ℕ, a k = a 0 + k * d := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [h k, ih]
      push_cast
      ring
  have hs : ∀ m : ℕ, ∑ i ∈ Finset.range m, a i = (m : ℝ) * a 0 + d * ((m : ℝ) * ((m : ℝ) - 1) / 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, key m]
      push_cast
      ring
  rw [hs, key n]
  push_cast
  ring

theorem recurrence_triangular_numbers (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + n + 1) : ∀ n, 2 * a n = n * (n + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k]
    nlinarith [ih]

theorem prod_pow_range_sq (x : ℝ) (n : ℕ) : (∏ i ∈ Finset.range (n + 1), x ^ i) ^ 2 = x ^ (n * (n + 1)) := by
  rw [Finset.prod_pow_eq_pow_sum, ← pow_mul]
  congr 1
  rw [Finset.sum_range_id_mul_two, Nat.add_sub_cancel, Nat.mul_comm]

theorem tsum_inv_gap_two_products : ∑' n : ℕ, (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 3)) = 3 / 4 := by
  have hf : ∀ N : ℕ, ∑ i ∈ Finset.range N, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 3)) = 3 / 4 - (1 / 2) * (1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 2)) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h2 : Filter.Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 2)) Filter.atTop (nhds 0) := by
    have := (Filter.tendsto_add_atTop_iff_nat 1).2 h1
    refine this.congr ?_
    intro n
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  have h3 := ((h1.add h2).const_mul (1 / 2 : ℝ)).const_sub (3 / 4 : ℝ)
  have e2 : (3 / 4 : ℝ) - 1 / 2 * (0 + 0) = 3 / 4 := by norm_num
  rw [e2] at h3
  have h4 : Filter.Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 3))) Filter.atTop (nhds (3 / 4)) := by
    have e : (fun N : ℕ => ∑ i ∈ Finset.range N, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 3))) = fun N : ℕ => 3 / 4 - (1 / 2) * (1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 2)) := funext hf
    rw [e]
    exact h3
  have hs := (hasSum_iff_tendsto_nat_of_nonneg (fun i : ℕ => by positivity) _).2 h4
  exact hs.tsum_eq

theorem arithmetic_sequence_sum_even_indices (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : ∑ i ∈ Finset.range n, a (2 * i) = (n : ℝ) * a 0 + (n : ℝ) * ((n : ℝ) - 1) * d := by
  have key : ∀ k : ℕ, a k = a 0 + k * d := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [h k, ih]
      push_cast
      ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, key (2 * n)]
    push_cast
    ring

theorem sum_choose_range_missing_top (n : ℕ) : (∑ k ∈ Finset.range (n + 1), (n + 1).choose k) + 1 = 2 ^ (n + 1) := by
  have h := Nat.sum_range_choose (n + 1)
  rw [Finset.sum_range_succ, Nat.choose_self] at h
  exact h

theorem sum_inv_sqrt_le_two_sqrt (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / Real.sqrt ((i : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hs : Real.sqrt (n:ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    have ht : Real.sqrt ((n:ℝ)+1) ^ 2 = (n:ℝ)+1 := Real.sq_sqrt (by positivity)
    have tpos : 0 < Real.sqrt ((n:ℝ)+1) := Real.sqrt_pos.2 (by positivity)
    have s0 := Real.sqrt_nonneg (n:ℝ)
    have key : 1 / Real.sqrt ((n:ℝ)+1) ≤ 2 * Real.sqrt ((n:ℝ)+1) - 2 * Real.sqrt (n:ℝ) := by
      rw [div_le_iff₀ tpos]
      nlinarith [sq_nonneg (Real.sqrt (n:ℝ) - Real.sqrt ((n:ℝ)+1))]
    push_cast
    linarith

theorem recurrence_affine_closed_form (a : ℕ → ℝ) (r c : ℝ) (hr : r ≠ 1) (h : ∀ n, a (n + 1) = r * a n + c) : ∀ n, a n = r ^ n * (a 0 - c / (1 - r)) + c / (1 - r) := by
  intro n
  have hr1 : (1 - r) ≠ 0 := sub_ne_zero.2 (Ne.symm hr)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n, ih]
    field_simp
    ring

theorem recurrence_mul_succ_factorial (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = (n + 2) * a n) : ∀ n, a n = Nat.factorial (n + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have e : Nat.factorial (n+1+1) = (n+1+1) * Nat.factorial (n+1) := Nat.factorial_succ (n+1)
    rw [h n, ih, e]

theorem recurrence_add_succ_mul_factorial (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n + 1) * Nat.factorial (n + 1)) : ∀ n, a n + 1 = Nat.factorial (n + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have e : Nat.factorial (n+1+1) = (n+1+1) * Nat.factorial (n+1) := Nat.factorial_succ (n+1)
    rw [h n, e]
    have h2 : a n + (n + 1) * Nat.factorial (n + 1) + 1 = (a n + 1) + (n + 1) * Nat.factorial (n + 1) := by ring
    rw [h2, ih]
    ring

theorem sum_sq_le_cube (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have e : (n+1)^3 = n^3 + 3*n^2 + 3*n + 1 := by ring
    rw [e]
    nlinarith [ih, Nat.zero_le n, Nat.zero_le (n^2)]

theorem sum_Icc_geometric_mul_sub_one (x : ℝ) (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, x ^ i * (x - 1) = x ^ (n + 1) - x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih]
    ring

theorem recurrence_add_cube_increment (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 3 * n ^ 2 + 3 * n + 1) : ∀ n, a n = n ^ 3 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    ring

theorem geometric_sequence_partial_sum (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : (r - 1) * ∑ i ∈ Finset.range n, a i = a 0 * (r ^ n - 1) := by
  have key : ∀ k : ℕ, a k = a 0 * r ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [h k, ih]
      ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, key n]
    ring

theorem sum_choose_mul_two_pow (n : ℕ) : ∑ k ∈ Finset.range (n + 1), 2 ^ k * n.choose k = 3 ^ n := by
  rw [show (3:ℕ)^n = (2+1)^n by norm_num, add_pow]
  apply Finset.sum_congr rfl
  intro k _
  simp

theorem geom_sum_alternating_mul (x : ℝ) (n : ℕ) : (1 + x) * ∑ i ∈ Finset.range n, (-x) ^ i = 1 - (-x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem recurrence_second_order_five_six (a : ℕ → ℝ) (h0 : a 0 = 2) (h1 : a 1 = 5) (h : ∀ n, a (n + 2) = 5 * a (n + 1) - 6 * a n) : ∀ n, a n = 2 ^ n + 3 ^ n := by
  have key : ∀ n, a n = 2 ^ n + 3 ^ n ∧ a (n+1) = 2 ^ (n+1) + 3 ^ (n+1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    | succ n ih =>
      obtain ⟨ha, hb⟩ := ih
      refine ⟨hb, ?_⟩
      rw [h n, hb, ha]
      ring
  intro n
  exact (key n).1

theorem recurrence_ratio_linear (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n * ((n : ℝ) + 2) / ((n : ℝ) + 1)) : ∀ n, a n = (n : ℝ) + 1 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem sum_quartic_consecutive_products (n : ℕ) : 5 * ∑ i ∈ Finset.range (n + 1), i * (i + 1) * (i + 2) * (i + 3) = n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem recurrence_continued_fraction_two (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 1 / (2 - a n)) : ∀ n, a n = (n : ℝ) / ((n : ℝ) + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    have e : (2 : ℝ) - (n : ℝ) / ((n : ℝ) + 1) = ((n : ℝ) + 2) / ((n : ℝ) + 1) := by
      field_simp
      ring
    rw [h n, ih, e, one_div_div]
    push_cast
    ring

theorem recurrence_telescoping_inverse (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) : ∀ n, a n = 1 - 1 / ((n : ℝ) + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    rw [h n, ih]
    push_cast
    field_simp
    ring

theorem sum_odd_squares (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * i + 1) ^ 2 + n = 4 * n ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add]
    push_cast
    nlinarith [ih]

theorem recurrence_second_order_three_two (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 3 * a (n + 1) - 2 * a n) : ∀ n, a n = 2 ^ n - 1 := by
  have key : ∀ n, a n = 2 ^ n - 1 ∧ a (n+1) = 2 ^ (n+1) - 1 := by
    intro n
    induction n with
    | zero =>
      constructor
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    | succ n ih =>
      obtain ⟨ha, hb⟩ := ih
      refine ⟨hb, ?_⟩
      rw [h n, hb, ha]
      ring
  intro n
  exact (key n).1

theorem recurrence_fibonacci_pos (a : ℕ → ℝ) (h0 : 0 < a 0) (h1 : 0 < a 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, 0 < a n := by
  have key : ∀ n, 0 < a n ∧ 0 < a (n+1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih =>
      obtain ⟨ha, hb⟩ := ih
      refine ⟨hb, ?_⟩
      rw [h n]
      linarith
  intro n
  exact (key n).1

theorem sum_Icc_squares_real (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih]
    push_cast
    ring

theorem sum_succ_squares_closed_form (n : ℕ) : 6 * ∑ i ∈ Finset.range n, (i + 1) ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem geometric_sequence_strictMono (a : ℕ → ℝ) (r : ℝ) (hr : 1 < r) (h0 : 0 < a 0) (h : ∀ n, a (n + 1) = r * a n) : StrictMono a := by
  have hpos : ∀ n, 0 < a n := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [h n]
      exact mul_pos (by linarith) ih
  apply strictMono_nat_of_lt_succ
  intro n
  rw [h n]
  nlinarith [mul_pos (sub_pos.2 hr) (hpos n)]

theorem recurrence_double_plus_two_pow_mul (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 2 ^ n) : ∀ n, 2 * a n = n * 2 ^ n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, pow_succ]
    nlinarith [ih]

theorem gauss_sum_range (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

end FiniteSums
