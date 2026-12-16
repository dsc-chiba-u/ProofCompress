import Mathlib

namespace FiniteSums

lemma geom_seq_closed_form_aux (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : a n = a 0 * r ^ n := by
  induction n <;> simp [*] <;> ring

theorem geometric_sequence_partial_sum (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : (r - 1) * ∑ i ∈ Finset.range n, a i = a 0 * (r ^ n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, geom_seq_closed_form_aux a r h k]
    ring

theorem recurrence_second_order_three_two (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 3 * a (n + 1) - 2 * a n) : ∀ n, a n = 2 ^ n - 1 := by
  have key : ∀ n, a n = 2 ^ n - 1 ∧ a (n + 1) = 2 ^ (n + 1) - 1 := fun n => by
    induction n with
    | zero => constructor <;> norm_num [h0, h1]
    | succ k ih => exact ⟨ih.2, by rw [h k, ih.2, ih.1]; ring⟩
  exact fun n => (key n).1

theorem geom_sum_alternating_mul (x : ℝ) (n : ℕ) : (1 + x) * ∑ i ∈ Finset.range n, (-x) ^ i = 1 - (-x) ^ n := by rw [← mul_neg_geom_sum, sub_neg_eq_add]

theorem gauss_sum_range (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by rw [mul_comm, Finset.sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]

theorem geometric_sequence_strictMono (a : ℕ → ℝ) (r : ℝ) (hr : 1 < r) (h0 : 0 < a 0) (h : ∀ n, a (n + 1) = r * a n) : StrictMono a := strictMono_nat_of_lt_succ fun n => by
  rw [h, geom_seq_closed_form_aux a r h n]
  nlinarith [mul_pos h0 (pow_pos (by linarith : (0:ℝ) < r) n)]

theorem recurrence_ratio_linear (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n * ((n : ℝ) + 2) / ((n : ℝ) + 1)) : ∀ n, a n = (n : ℝ) + 1 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h, ih, mul_div_cancel_left₀ _ (by positivity : (k:ℝ) + 1 ≠ 0)]
    push_cast
    ring

lemma arith_seq_closed_aux (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : a n = a 0 + n * d := by
  induction n <;> simp [*] <;> ring

theorem arithmetic_sequence_reflect (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n i : ℕ) (hi : i ≤ n) : a i + a (n - i) = a 0 + a n := by
  have := arith_seq_closed_aux a d h
  rw [this i, this (n - i), this n, Nat.cast_sub hi]
  ring

theorem recurrence_triangular_numbers (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + n + 1) : ∀ n, 2 * a n = n * (n + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih => rw [h]; nlinarith

theorem recurrence_affine_closed_form (a : ℕ → ℝ) (r c : ℝ) (hr : r ≠ 1) (h : ∀ n, a (n + 1) = r * a n + c) : ∀ n, a n = r ^ n * (a 0 - c / (1 - r)) + c / (1 - r) := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [h, ih]
    field_simp [sub_ne_zero.mpr hr.symm]
    ring

theorem arithmetic_sequence_sum_even_indices (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : ∑ i ∈ Finset.range n, a (2 * i) = (n : ℝ) * a 0 + (n : ℝ) * ((n : ℝ) - 1) * d := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, arith_seq_closed_aux a d h (2 * k)]
    push_cast
    ring

theorem sum_Icc_geometric_mul_sub_one (x : ℝ) (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, x ^ i * (x - 1) = x ^ (n + 1) - x := by
  induction n <;> simp_all [Finset.sum_Icc_succ_top] <;> ring

theorem sum_choose_mul_two_pow (n : ℕ) : ∑ k ∈ Finset.range (n + 1), 2 ^ k * n.choose k = 3 ^ n := by simpa using (add_pow (2:ℕ) 1 n).symm

theorem recurrence_continued_fraction_two (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 1 / (2 - a n)) : ∀ n, a n = (n : ℝ) / ((n : ℝ) + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    have hk : ((k:ℝ) + 1) ≠ 0 := by positivity
    rw [h, ih, show 2 - (k:ℝ)/((k:ℝ)+1) = ((k:ℝ)+2)/((k:ℝ)+1) by field_simp <;> ring, one_div_div]
    push_cast
    ring

theorem sum_succ_squares_closed_form (n : ℕ) : 6 * ∑ i ∈ Finset.range n, (i + 1) ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n <;> simp_all [Finset.sum_range_succ, mul_add] <;> ring

theorem recurrence_add_cube_increment (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 3 * n ^ 2 + 3 * n + 1) : ∀ n, a n = n ^ 3 := fun n => by induction n <;> simp [*]; ring

theorem recurrence_add_succ_mul_factorial (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n + 1) * Nat.factorial (n + 1)) : ∀ n, a n + 1 = Nat.factorial (n + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih => rw [h, Nat.factorial_succ (k + 1)]; nlinarith

theorem sum_sq_le_cube (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [Nat.zero_le k, Nat.zero_le (k^2)]

theorem sum_Icc_squares_real (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n <;> simp [Finset.sum_Icc_succ_top, *] <;> ring

theorem sum_fib_even_indices (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (2 * i + 2) + 1 = Nat.fib (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have : Nat.fib (2*k+1+2) = Nat.fib (2*k+1) + Nat.fib (2*k+2) := Nat.fib_add_two
    rw [Finset.sum_range_succ, show 2*(k+1)+1 = 2*k+1+2 by ring]
    omega

theorem sum_odd_squares (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * i + 1) ^ 2 + n = 4 * n ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ]; nlinarith

lemma inv_gap_two_partial_aux (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 3)) = 3 / 4 - (1 / 2) * (1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 2)) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem tsum_inv_gap_two_products : ∑' n : ℕ, (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 3)) = 3 / 4 := by
  have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h2 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
    (h1.comp (Filter.tendsto_add_atTop_nat 1)).congr fun n => by norm_num [add_assoc]
  have h3 := (tendsto_const_nhds (x := (3 / 4 : ℝ)) (f := Filter.atTop (α := ℕ))).sub ((h1.add h2).const_mul (1 / 2))
  exact ((hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity) _).2 (by simp only [inv_gap_two_partial_aux]; simpa using h3)).tsum_eq

theorem recurrence_second_order_five_six (a : ℕ → ℝ) (h0 : a 0 = 2) (h1 : a 1 = 5) (h : ∀ n, a (n + 2) = 5 * a (n + 1) - 6 * a n) : ∀ n, a n = 2 ^ n + 3 ^ n := by
  intro n
  induction n using Nat.twoStepInduction <;> simp_all [pow_succ] <;> ring

theorem sum_choose_range_missing_top (n : ℕ) : (∑ k ∈ Finset.range (n + 1), (n + 1).choose k) + 1 = 2 ^ (n + 1) := by
  have h := Nat.sum_range_choose (n+1)
  rwa [Finset.sum_range_succ, Nat.choose_self] at h

theorem sum_inv_sqrt_le_two_sqrt (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / Real.sqrt ((i : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hs : 0 < √((k:ℝ)+1) := by positivity
    have := Real.sq_sqrt (by positivity : (0:ℝ) ≤ k+1)
    have := Real.sq_sqrt (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    have : 1 / √((k:ℝ)+1) ≤ 2*√((k:ℝ)+1) - 2*√(k:ℝ) := by
      rw [div_le_iff₀ hs]
      nlinarith [sq_nonneg (√((k:ℝ)+1) - √(k:ℝ))]
    push_cast
    linarith

theorem sum_quartic_consecutive_products (n : ℕ) : 5 * ∑ i ∈ Finset.range (n + 1), i * (i + 1) * (i + 2) * (i + 3) = n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem recurrence_telescoping_inverse (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) : ∀ n, a n = 1 - 1 / ((n : ℝ) + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h, ih]
    push_cast
    field_simp <;> ring

theorem prod_pow_range_sq (x : ℝ) (n : ℕ) : (∏ i ∈ Finset.range (n + 1), x ^ i) ^ 2 = x ^ (n * (n + 1)) := by
  rw [Finset.prod_pow_eq_pow_sum, ← pow_mul]
  congr 1
  have := gauss_sum_range n
  omega

theorem recurrence_fibonacci_pos (a : ℕ → ℝ) (h0 : 0 < a 0) (h1 : 0 < a 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, 0 < a n := by
  intro n
  induction n using Nat.twoStepInduction <;> (try rw [h]) <;> linarith

theorem recurrence_mul_succ_factorial (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = (n + 2) * a n) : ∀ n, a n = Nat.factorial (n + 1) := fun n => by
  induction n with
  | zero => exact h0
  | succ k ih =>
    rw [h, ih]
    exact (Nat.factorial_succ _).symm

theorem recurrence_double_plus_two_pow_mul (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 2 ^ n) : ∀ n, 2 * a n = n * 2 ^ n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih => rw [h, pow_succ]; nlinarith

theorem geometric_sequence_add_index (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (m n : ℕ) : a 0 * a (m + n) = a m * a n := by
  have := geom_seq_closed_form_aux a r h
  rw [this (m + n), this m, this n]
  ring

theorem arithmetic_sequence_sum_odd_length (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : ∑ i ∈ Finset.range (2 * n + 1), a i = (2 * (n : ℝ) + 1) * a n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, arith_seq_closed_aux a d h (2 * k + 1 + 1),
      arith_seq_closed_aux a d h (2 * k + 1), arith_seq_closed_aux a d h (k + 1),
      arith_seq_closed_aux a d h k]
    push_cast
    ring

end FiniteSums
