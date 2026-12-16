import Mathlib

namespace FiniteSums

theorem gauss_sum_range (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by rw [mul_comm, Finset.sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]

theorem sum_first_odd_numbers (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem sum_squares_closed_form (n : ℕ) : 6 * ∑ i ∈ Finset.range (n + 1), i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith

theorem sum_cubes_eq_square_of_sum (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i ^ 3 = (∑ i ∈ Finset.range (n + 1), i) ^ 2 := by
  have h : ∀ m : ℕ, 2 * ∑ i ∈ Finset.range (m + 1), i = m * (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ _ (k + 1), ih]
    nlinarith [congrArg (HMul.hMul (k + 1)) (h k)]

theorem sum_cubes_closed_form (n : ℕ) : 4 * ∑ i ∈ Finset.range (n + 1), i ^ 3 = n ^ 2 * (n + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem geom_sum_real_closed_form (x : ℝ) (hx : x ≠ 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i = (x ^ n - 1) / (x - 1) := geom_sum_eq hx n

theorem geom_sum_one_half (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ n := by
  induction n <;> simp_all [Finset.sum_range_succ, pow_succ] <;> ring

theorem telescoping_sum_inv_consecutive_product (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem sum_succ_mul_factorial (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) * Nat.factorial (i + 1) + 1 = Nat.factorial (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ (n + 1)]
    nlinarith

theorem sum_mul_factorial (n : ℕ) : ∑ i ∈ Finset.range n, i * Nat.factorial i + 1 = Nat.factorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ]
    linarith

theorem arithmetic_progression_sum_real (a d : ℝ) (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (a + (i : ℝ) * d) = (n : ℝ) * (2 * a + ((n : ℝ) - 1) * d) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem geom_sum_mul_ratio_sub_one (a r : ℝ) (n : ℕ) : ∑ i ∈ Finset.range n, a * r ^ i * (r - 1) = a * (r ^ n - 1) := by
  rw [← geom_sum_mul, Finset.sum_mul, Finset.mul_sum]
  simp [mul_assoc]

theorem sum_fib_range (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib i + 1 = Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.fib_add_two]
    omega

theorem sum_fib_squares (n : ℕ) : ∑ i ∈ Finset.range (n + 1), Nat.fib i ^ 2 = Nat.fib n * Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show Nat.fib (n+1+1) = _ from Nat.fib_add_two]
    ring

theorem sum_fib_odd_indices (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (2 * i + 1) = Nat.fib (2 * n) := by
  induction n <;> simp_all [Finset.sum_range_succ, mul_add, Nat.fib_add_two]

theorem sum_fib_even_indices (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (2 * i + 2) + 1 = Nat.fib (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, show 2*(n+1)+1 = 2*n+3 by ring]
    have h : Nat.fib (2*n+3) = Nat.fib (2*n+1) + Nat.fib (2*n+2) := Nat.fib_add_two
    omega

theorem fib_cassini_identity (n : ℕ) : (Nat.fib (n + 2) : ℤ) * (Nat.fib n : ℤ) - (Nat.fib (n + 1) : ℤ) ^ 2 = (-1) ^ (n + 1) := by
  induction n with
  | zero => simp [Nat.fib_two]
  | succ n ih =>
    have h1 : (Nat.fib (n + 3) : ℤ) = Nat.fib (n + 1) + Nat.fib (n + 2) := mod_cast Nat.fib_add_two
    have h2 : (Nat.fib (n + 2) : ℤ) = Nat.fib n + Nat.fib (n + 1) := mod_cast Nat.fib_add_two
    show (Nat.fib (n + 3) : ℤ) * Nat.fib (n + 1) - (Nat.fib (n + 2) : ℤ) ^ 2 = (-1) ^ (n + 1 + 1)
    rw [h1]
    rw [h2] at ih ⊢
    linear_combination -ih

theorem alternating_binomial_sum_zero (n : ℕ) : ∑ k ∈ Finset.range (n + 2), (-1 : ℤ) ^ k * (((n + 1).choose k : ℕ) : ℤ) = 0 := by simpa using Int.alternating_sum_range_choose (n := n + 1)

theorem hockey_stick_identity (n k : ℕ) : ∑ i ∈ Finset.range (n + 1), i.choose k = (n + 1).choose (k + 1) := by
  induction n with
  | zero => cases k <;> simp [Nat.choose_succ_succ]
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ (n+1) k]; ring

theorem sum_mul_choose_eq_mul_pow_two (n : ℕ) : ∑ k ∈ Finset.range (n + 2), k * (n + 1).choose k = (n + 1) * 2 ^ n := by
  rw [Finset.sum_range_succ', Finset.sum_congr rfl fun k (_ : k ∈ Finset.range (n+1)) => show (k+1) * (n+1).choose (k+1) = (n+1) * n.choose k by rw [Nat.add_one_mul_choose_eq, mul_comm], ← Finset.mul_sum, Nat.sum_range_choose] <;> simp

theorem recurrence_doubling_closed_form (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * a n) : ∀ n, a n = 2 ^ n := by
  intro n
  induction n <;> simp_all [pow_succ']

theorem recurrence_arithmetic_closed_form (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) : ∀ n, a n = a 0 + (n : ℝ) * d := fun n => by induction n <;> simp [*, add_mul, add_assoc]

theorem recurrence_geometric_closed_form (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) : ∀ n, a n = a 0 * r ^ n := by
  intro n
  induction n <;> simp [*] <;> ring

theorem recurrence_double_plus_one (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 1) : ∀ n, a n = 2 ^ n - 1 := by
  intro n
  induction n <;> simp [*] <;> ring

theorem recurrence_second_order_five_six (a : ℕ → ℝ) (h0 : a 0 = 2) (h1 : a 1 = 5) (h : ∀ n, a (n + 2) = 5 * a (n + 1) - 6 * a n) : ∀ n, a n = 2 ^ n + 3 ^ n := by
  have key : ∀ n, a n = 2 ^ n + 3 ^ n ∧ a (n+1) = 2 ^ (n+1) + 3 ^ (n+1) := fun n => by
    induction n with
    | zero => norm_num [h0, h1]
    | succ k ih => exact ⟨ih.2, by rw [h k, ih.2, ih.1]; ring⟩
  exact fun n => (key n).1

theorem recurrence_fibonacci_eq_fib (a : ℕ → ℕ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, a n = Nat.fib n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [h0]
    | 1, _ => simp [h1]
    | k + 2, ih =>
      rw [h, ih (k+1) (by omega), ih k (by omega), Nat.fib_add_two, add_comm]

theorem arithmetic_sequence_partial_sum (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : 2 * ∑ i ∈ Finset.range n, a i = (n : ℝ) * (2 * a 0 + ((n : ℝ) - 1) * d) := by
  have hc : ∀ i : ℕ, a i = a 0 + (i : ℝ) * d := by
    intro i
    induction i <;> simp [h, *] <;> ring
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, hc k]; push_cast; ring

theorem tsum_geometric_half_shifted : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = 1 := by
  simp_rw [pow_succ, tsum_mul_right, tsum_geometric_two]; norm_num

theorem tendsto_partial_sums_geometric_half : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i) Filter.atTop (nhds 2) := hasSum_geometric_two.tendsto_sum_nat

theorem telescoping_sum_odd_reciprocal_products (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 3)) = (n : ℝ) / (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem sum_consecutive_products (n : ℕ) : 3 * ∑ i ∈ Finset.range (n + 1), i * (i + 1) = n * (n + 1) * (n + 2) := by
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
    nlinarith

theorem sum_mul_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, i * 2 ^ i + 2 ^ (n + 1) = n * 2 ^ n + 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    simp only [pow_succ] at *
    nlinarith [ih]

theorem sum_odd_squares (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * i + 1) ^ 2 + n = 4 * n ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ]; nlinarith

theorem sum_first_even_numbers (n : ℕ) : ∑ i ∈ Finset.range (n + 1), 2 * i = n * (n + 1) := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> ring

theorem sum_inverse_squares_bound (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (1 : ℝ) / (((i : ℝ) + 1) ^ 2) ≤ 2 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h : 1/((k:ℝ)+1+1)^2 ≤ 1/((k:ℝ)+1) - 1/((k:ℝ)+1+1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
    push_cast
    linarith

theorem sum_cube_differences (n : ℕ) : ∑ i ∈ Finset.range n, (((i : ℤ) + 1) ^ 3 - (i : ℤ) ^ 3) = (n : ℤ) ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem alternating_sum_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), (-1 : ℤ) ^ i = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, pow_succ, (even_two_mul n).neg_one_pow]
    norm_num

theorem alternating_sum_odd_numbers (n : ℕ) : ∑ i ∈ Finset.range n, (-1 : ℤ) ^ i * (2 * (i : ℤ) + 1) = (-1) ^ (n + 1) * (n : ℤ) := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem prod_one_add_inv_succ (n : ℕ) : ∏ i ∈ Finset.range n, (1 + 1 / ((i : ℝ) + 1)) = (n : ℝ) + 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    first | (field_simp; ring) | field_simp

theorem prod_one_sub_inv_add_two (n : ℕ) : ∏ i ∈ Finset.range n, (1 - 1 / ((i : ℝ) + 2)) = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp
    ring

theorem sum_choose_sq_eq_central_binomial (n : ℕ) : ∑ k ∈ Finset.range (n + 1), (n.choose k) ^ 2 = (2 * n).choose n := by
  rw [two_mul, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Nat.choose_symm (Finset.mem_range_succ_iff.mp hk), sq]

theorem recurrence_add_index_closed_form (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n : ℝ)) : ∀ n, a n = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  intro n
  induction n <;> simp_all <;> ring

theorem recurrence_add_odd_closed_form (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 2 * n + 1) : ∀ n, a n = n ^ 2 := fun n => by induction n <;> simp [*] <;> ring

theorem recurrence_factorial_closed_form (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = (n + 1) * a n) : ∀ n, a n = Nat.factorial n := by
  intro n
  induction n <;> simp [*, Nat.factorial_succ]

theorem arithmetic_sequence_strictMono (a : ℕ → ℝ) (d : ℝ) (hd : 0 < d) (h : ∀ n, a (n + 1) = a n + d) : StrictMono a := strictMono_nat_of_lt_succ fun n => by linarith [h n]

theorem geometric_sequence_square_mean (a r : ℝ) (b : ℕ → ℝ) (hb : ∀ n, b n = a * r ^ n) (n : ℕ) : b (n + 1) ^ 2 = b n * b (n + 2) := by
  simp only [hb]
  ring

theorem arithmetic_sequence_middle_term (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : 2 * a (n + 1) = a n + a (n + 2) := by linarith [h n, (h (n+1) : a (n+2) = _)]

theorem sum_Icc_one_to_n (n : ℕ) : 2 * ∑ i ∈ Finset.Icc 1 n, i = n * (n + 1) := by
  induction n <;> simp [Finset.sum_Icc_succ_top, mul_add, *] <;> ring

theorem sum_Icc_squares_real (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n <;> simp [Finset.sum_Icc_succ_top, *] <;> ring

theorem sum_fourth_powers_real (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (i : ℝ) ^ 4 = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (3 * (n : ℝ) ^ 2 + 3 * (n : ℝ) - 1) / 30 := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> ring

theorem sum_two_pow_add_one (n : ℕ) : (∑ i ∈ Finset.range n, 2 ^ i) + 1 = 2 ^ n := by
  induction n <;> simp_all [Finset.sum_range_succ, pow_succ] <;> omega

theorem geom_sum_one_third (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 3 : ℝ) ^ i = 3 / 2 - 3 / 2 * (1 / 3 : ℝ) ^ n := by
  rw [geom_sum_eq (by norm_num)]
  ring

theorem telescoping_sum_three_consecutive_inv (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2) * ((i : ℝ) + 3)) = (n : ℝ) * ((n : ℝ) + 3) / (4 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem sum_choose_diagonal (n m : ℕ) : ∑ k ∈ Finset.range (m + 1), (n + k).choose k = (n + m + 1).choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    exact (Nat.choose_succ_succ _ _).symm

theorem recurrence_triple_plus_two (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 3 * a n + 2) : ∀ n, a n = 3 ^ n - 1 := by
  intro n
  induction n <;> simp [*] <;> ring

theorem recurrence_jacobsthal (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + 2 * a n) : ∀ n, a n = (2 ^ n - (-1) ^ n) / 3 := by
  refine Nat.twoStepInduction ?_ ?_ fun k ih1 ih2 => ?_
  · norm_num [h0]
  · norm_num [h1]
  · rw [h, ih1, ih2]; ring

theorem recurrence_lucas_fib (a : ℕ → ℕ) (h0 : a 0 = 2) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, a (n + 1) = Nat.fib n + Nat.fib (n + 2) := by
  have key : ∀ n, a (n + 1) = Nat.fib n + Nat.fib (n + 2) ∧ a (n + 2) = Nat.fib (n + 1) + Nat.fib (n + 3) := by
    intro n
    induction n with
    | zero => exact ⟨h1, (h 0).trans (show a 1 + a 0 = 3 by rw [h0, h1])⟩
    | succ n ih =>
      obtain ⟨i1, i2⟩ := ih
      refine ⟨i2, ?_⟩
      have h3 : a (n + 3) = a (n + 2) + a (n + 1) := h (n + 1)
      have e1 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
      have e2 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
      show a (n + 3) = Nat.fib (n + 2) + Nat.fib (n + 4)
      omega
  exact fun n => (key n).1

theorem recurrence_add_two_pow (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 2 ^ n) : ∀ n, a n + 1 = 2 ^ n := by
  intro n
  induction n <;> simp [h0, h, pow_succ] <;> omega

theorem recurrence_affine_closed_form (a : ℕ → ℝ) (r c : ℝ) (hr : r ≠ 1) (h : ∀ n, a (n + 1) = r * a n + c) : ∀ n, a n = r ^ n * (a 0 - c / (1 - r)) + c / (1 - r) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h, ih]
    field_simp [sub_ne_zero.2 hr.symm]
    ring

theorem recurrence_double_root (a : ℕ → ℝ) (h0 : a 0 = 1) (h1 : a 1 = 4) (h : ∀ n, a (n + 2) = 4 * a (n + 1) - 4 * a n) : ∀ n, a n = ((n : ℝ) + 1) * 2 ^ n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp [h0]
  | one => norm_num [h1]
  | more n p q => rw [h, p, q]; push_cast; ring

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

theorem sum_arith_three_i_plus_two (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (3 * i + 2) = n * (3 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith

theorem prod_pow_range_sq (x : ℝ) (n : ℕ) : (∏ i ∈ Finset.range (n + 1), x ^ i) ^ 2 = x ^ (n * (n + 1)) := by
  rw [Finset.prod_pow_eq_pow_sum, ← pow_mul, Finset.sum_range_id_mul_two, Nat.add_sub_cancel, Nat.mul_comm]

theorem prod_odd_mul_two_pow_factorial (n : ℕ) : (∏ i ∈ Finset.range n, (2 * i + 1)) * (2 ^ n * Nat.factorial n) = Nat.factorial (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, show 2*(n+1) = (2*n+1)+1 by ring,
      Nat.factorial_succ (2*n+1), Nat.factorial_succ (2*n), Nat.factorial_succ n, pow_succ, ← ih]
    ring

theorem prod_squares_over_neighbors (n : ℕ) : ∏ i ∈ Finset.range n, (((i : ℝ) + 2) ^ 2 / (((i : ℝ) + 1) * ((i : ℝ) + 3))) = 2 * ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp <;> ring

theorem sum_Icc_cubes_real (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ 3 = ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ 2 := by
  induction n <;> simp [Finset.sum_Icc_succ_top, *]
  ring

theorem sum_triple_consecutive_products (n : ℕ) : 4 * ∑ i ∈ Finset.range (n + 1), i * (i + 1) * (i + 2) = n * (n + 1) * (n + 2) * (n + 3) := by
  induction n <;> simp_all [Finset.sum_range_succ, mul_add] <;> ring

theorem sum_even_squares (n : ℕ) : 3 * ∑ i ∈ Finset.range (n + 1), (2 * i) ^ 2 = 2 * n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem alternating_sum_squares (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (i : ℤ) ^ 2 = (-1) ^ n * (n : ℤ) * ((n : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem sum_choose_mul_two_pow (n : ℕ) : ∑ k ∈ Finset.range (n + 1), 2 ^ k * n.choose k = 3 ^ n := by simpa using (add_pow (2:ℕ) 1 n).symm

theorem sum_fib_shifted (n : ℕ) : (∑ i ∈ Finset.range n, Nat.fib (i + 2)) + 2 = Nat.fib (n + 3) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h : Nat.fib (n+1+3) = Nat.fib (n+2) + Nat.fib (n+3) := Nat.fib_add_two
    rw [Finset.sum_range_succ]
    omega

theorem fib_add_four (n : ℕ) : (Nat.fib (n + 4) : ℤ) = 3 * (Nat.fib (n + 2) : ℤ) - (Nat.fib n : ℤ) := by
  simp [Nat.fib_add_two]
  ring

theorem fib_two_mul_succ (n : ℕ) : Nat.fib (2 * (n + 1)) = Nat.fib (n + 1) * (Nat.fib (n + 2) + Nat.fib n) := by
  rw [Nat.fib_two_mul, show n+1+1=n+2 from rfl, Nat.fib_add_two]
  congr 1
  omega

theorem tsum_geometric_one_third : ∑' n : ℕ, (1 / 3 : ℝ) ^ n = 3 / 2 := by
  rw [tsum_geometric_of_lt_one] <;> norm_num

theorem tsum_inv_consecutive_product : ∑' n : ℕ, (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) = 1 := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1:ℝ)/(((i:ℝ)+1)*((i:ℝ)+2)) = 1 - 1/((n:ℝ)+1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  refine HasSum.tsum_eq ?_
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · rw [funext h]
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  · intro i
    positivity

theorem geom_sum_le_inv_one_sub (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
  linarith [pow_nonneg h0 n]

theorem sum_sq_le_cube (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih, sq_nonneg k, Nat.zero_le k]

theorem two_pow_le_two_mul_factorial (n : ℕ) : 2 ^ n ≤ 2 * Nat.factorial n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simp
    rw [Nat.factorial_succ (k+1), pow_succ]
    nlinarith [Nat.factorial_pos (k+1)]

theorem sum_succ_div_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, ((i : ℝ) + 1) / 2 ^ (i + 1) = 2 - ((n : ℝ) + 2) / 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    push_cast
    field_simp
    ring

theorem telescoping_sum_sqrt (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (Real.sqrt ((i : ℝ) + 1) + Real.sqrt (i : ℝ)) = Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have ha := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
    have hb := Real.sq_sqrt (by positivity : (0:ℝ) ≤ n + 1)
    have hne : Real.sqrt ((n:ℝ) + 1) + Real.sqrt (n:ℝ) ≠ 0 := by positivity
    field_simp
    nlinarith [ha, hb]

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

theorem telescoping_sum_three_step_products (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((3 * (i : ℝ) + 1) * (3 * (i : ℝ) + 4)) = (n : ℝ) / (3 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem fib_le_two_pow (n : ℕ) : Nat.fib n ≤ 2 ^ n := by
  match n with
  | 0 => simp
  | 1 => simp
  | n+2 =>
    have := fib_le_two_pow n
    have := fib_le_two_pow (n+1)
    rw [Nat.fib_add_two]
    simp only [pow_succ] at *
    omega

theorem recurrence_add_cube_increment (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 3 * n ^ 2 + 3 * n + 1) : ∀ n, a n = n ^ 3 := by
  intro n
  induction n <;> simp_all <;> ring

theorem recurrence_triangular_numbers (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + n + 1) : ∀ n, 2 * a n = n * (n + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [h]; nlinarith

theorem recurrence_second_order_arithmetic (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = 2 * a (n + 1) - a n) : ∀ n, a n = a 0 + (n : ℝ) * (a 1 - a 0) := by
  refine Nat.twoStepInduction (by simp) (by simp) (fun n h1 h2 => ?_)
  rw [h, h1, h2]
  push_cast
  ring

theorem recurrence_fibonacci_general (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, a (n + 1) = a 0 * ((Nat.fib n : ℕ) : ℝ) + a 1 * ((Nat.fib (n + 1) : ℕ) : ℝ) := by
  have key : ∀ n, (a (n + 1) = a 0 * ((Nat.fib n : ℕ) : ℝ) + a 1 * ((Nat.fib (n + 1) : ℕ) : ℝ)) ∧ (a (n + 2) = a 0 * ((Nat.fib (n+1) : ℕ) : ℝ) + a 1 * ((Nat.fib (n + 2) : ℕ) : ℝ)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp, ?_⟩
      have := h 0
      simp [Nat.fib_two]
      linarith
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have h3 : a (k + 3) = a (k + 2) + a (k + 1) := h (k + 1)
      have f : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      have f1 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
      show a (k + 3) = a 0 * (Nat.fib (k + 2) : ℝ) + a 1 * (Nat.fib (k + 3) : ℝ)
      rw [h3, ih.2, ih.1, f, f1]
      push_cast
      ring
  exact fun n => (key n).1

theorem recurrence_harmonic_inverse (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n / (1 + a n)) : ∀ n, a n = 1 / ((n : ℝ) + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih]
    push_cast
    field_simp <;> ring

theorem alternating_sum_odd_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ i = 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [pow_succ, pow_mul, neg_one_sq]

theorem alternating_sum_naturals_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), (-1 : ℤ) ^ i * (i : ℤ) = -(n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [pow_succ, pow_mul] <;> ring

theorem sum_mul_choose_two_mul (n : ℕ) : 2 * ∑ k ∈ Finset.range (n + 1), k * n.choose k = n * 2 ^ n := by
  rw [two_mul]
  nth_rw 2 [← Finset.sum_range_reflect]
  rw [← Finset.sum_add_distrib, ← Nat.sum_range_choose, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.mem_range.mp hk
  rw [show n + 1 - 1 - k = n - k by omega, Nat.choose_symm (by omega), ← add_mul]
  congr 1
  omega

theorem sum_hexagonal_increments (n : ℕ) : (∑ i ∈ Finset.range n, (4 * i + 1)) + n = 2 * n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith

theorem geom_sum_half_lt_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i < 2 := by
  rw [geom_sum_eq (by norm_num), div_lt_iff_of_neg (by norm_num)]
  have := pow_pos (by norm_num : (0:ℝ) < 1/2) n
  linarith

theorem tendsto_partial_sums_inv_consecutive_product : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2))) Filter.atTop (nhds 1) := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1:ℝ)/(((i:ℝ)+1)*((i:ℝ)+2)) = 1 - 1/((n:ℝ)+1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  simp only [h]
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat

theorem sum_succ_squares_closed_form (n : ℕ) : 6 * ∑ i ∈ Finset.range n, (i + 1) ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem sum_Icc_cubes_nat (n : ℕ) : 4 * ∑ i ∈ Finset.Icc 1 n, i ^ 3 = n ^ 2 * (n + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top n.succ_pos, mul_add, ih]
    ring

theorem sum_three_pow_geometric (n : ℕ) : 2 * ∑ i ∈ Finset.range n, 3 ^ i + 1 = 3 ^ n := by
  induction n <;> simp_all [Finset.sum_range_succ, pow_succ] <;> omega

theorem tsum_mul_geometric_half : ∑' n : ℕ, (n : ℝ) * (1 / 2 : ℝ) ^ n = 2 := by
  rw [tsum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)]
  norm_num

theorem telescoping_sum_inv_gap_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 3)) = (n : ℝ) * (3 * (n : ℝ) + 5) / (4 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem sum_range_eq_choose_two (n : ℕ) : ∑ i ∈ Finset.range n, i = n.choose 2 := by rw [Finset.sum_range_id, Nat.choose_two_right]

theorem fib_sq_succ_sub_sq (n : ℕ) : (Nat.fib (n + 2) : ℤ) ^ 2 - (Nat.fib (n + 1) : ℤ) ^ 2 = (Nat.fib n : ℤ) * (Nat.fib (n + 3) : ℤ) := by
  simp [Nat.fib_add_two]
  ring

theorem fib_add_three_eq (n : ℕ) : Nat.fib (n + 3) = 2 * Nat.fib (n + 1) + Nat.fib n := by
  rw [show Nat.fib (n + 3) = _ from Nat.fib_add_two (n := n + 1), Nat.fib_add_two (n := n)]
  ring

theorem recurrence_add_square_real (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n : ℝ) ^ 2) : ∀ n, a n = ((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1) / 6 := by
  intro n
  induction n <;> simp_all <;> ring

theorem recurrence_double_root_three (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 3) (h : ∀ n, a (n + 2) = 6 * a (n + 1) - 9 * a n) : ∀ n, a n = (n : ℝ) * 3 ^ n := by
  have key : ∀ n, a n = (n : ℝ) * 3 ^ n ∧ a (n+1) = ((n+1 : ℕ) : ℝ) * 3 ^ (n+1) := fun n => by
    induction n with
    | zero => simp [h0, h1]
    | succ k ih => exact ⟨ih.2, by rw [h, ih.2, ih.1]; push_cast; ring⟩
  exact fun n => (key n).1

theorem recurrence_square_iterate (a : ℕ → ℕ) (h0 : a 0 = 2) (h : ∀ n, a (n + 1) = a n ^ 2) : ∀ n, a n = 2 ^ (2 ^ n) := by
  intro n
  induction n <;> simp [*, pow_succ, pow_mul]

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

theorem recurrence_constant_sequence (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = a n) : ∀ n, a n = a 0 := fun n => by induction n <;> simp_all

theorem arithmetic_sequence_strictAnti (a : ℕ → ℝ) (d : ℝ) (hd : d < 0) (h : ∀ n, a (n + 1) = a n + d) : StrictAnti a := strictAnti_nat_of_succ_lt fun n => by linarith [h n]

theorem geometric_sequence_strictAnti (a : ℕ → ℝ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (h0 : 0 < a 0) (h : ∀ n, a (n + 1) = r * a n) : StrictAnti a := strictAnti_nat_of_succ_lt fun n => by
  have : 0 < a n := by
    induction n with
    | zero => exact h0
    | succ n ih => rw [h]; exact mul_pos hr0 ih
  rw [h]; nlinarith

theorem geometric_sequence_tendsto_zero (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ n, a (n + 1) = r * a n) : Filter.Tendsto a Filter.atTop (nhds 0) := by
  rw [show a = fun n => a 0 * r^n from funext fun n => by induction n <;> simp [h, *, pow_succ] <;> ring]
  simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).const_mul (a 0)

theorem arithmetic_sequence_sum_first_last (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), a i = ((n : ℝ) + 1) * (a 0 + a n) := by
  have hc : ∀ n : ℕ, a n = a 0 + n * d := fun n => by
    induction n <;> simp [h, *] <;> ring
  induction n with
  | zero => simp; ring
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, hc (k+1), hc k]
    push_cast
    ring

theorem prod_one_sub_inv_sq_add_two (n : ℕ) : ∏ i ∈ Finset.range n, (1 - 1 / (((i : ℝ) + 2) ^ 2)) = ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp
    ring

theorem prod_even_numbers_eq (n : ℕ) : ∏ i ∈ Finset.range n, (2 * i + 2) = 2 ^ n * Nat.factorial n := by
  induction n <;> simp [Finset.prod_range_succ, pow_succ, Nat.factorial_succ, *] <;> ring

theorem sum_odd_cubes (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) ^ 3 + n ^ 2 = 2 * n ^ 4 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ]; nlinarith

theorem alternating_sum_naturals_odd_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ i * (i : ℤ) = (n : ℤ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [pow_succ, pow_mul] <;> ring

theorem geom_sum_alternating_mul (x : ℝ) (n : ℕ) : (1 + x) * ∑ i ∈ Finset.range n, (-x) ^ i = 1 - (-x) ^ n := by simpa using mul_neg_geom_sum (-x) n

theorem sum_square_differences (n : ℕ) : ∑ i ∈ Finset.range n, (((i : ℤ) + 1) ^ 2 - (i : ℤ) ^ 2) = (n : ℤ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_cubes_le_pow_four (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 3 ≤ n ^ 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [Nat.zero_le (n^3), Nat.zero_le (n^2)]

theorem two_pow_le_factorial_succ (n : ℕ) : 2 ^ n ≤ Nat.factorial (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.factorial_succ (n+1), mul_comm]
    exact Nat.mul_le_mul (by omega) ih

theorem telescoping_sum_log_ratio (n : ℕ) : ∑ i ∈ Finset.range n, Real.log (((i : ℝ) + 2) / ((i : ℝ) + 1)) = Real.log ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Real.log_div (by positivity) (by positivity)]
    push_cast
    ring_nf

theorem sum_two_pow_succ (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ (i + 1) + 2 = 2 ^ (n + 1) := by
  induction n <;> simp_all [Finset.sum_range_succ, pow_succ] <;> omega

theorem tsum_geometric_scaled (a r : ℝ) (hr : |r| < 1) : ∑' n : ℕ, a * r ^ n = a / (1 - r) := by
  rw [tsum_mul_left, tsum_geometric_of_abs_lt_one hr, div_eq_mul_inv]

theorem sum_Icc_inv_consecutive_product (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / ((i : ℝ) * ((i : ℝ) + 1)) = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    field_simp
    ring

theorem sum_Ico_arithmetic_progression (a n : ℕ) : 2 * ∑ i ∈ Finset.Ico a (a + n), i + n = n * (2 * a + n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [← add_assoc]
    rw [Finset.sum_Ico_succ_top (Nat.le_add_right a k)]
    nlinarith

theorem geom_sum_half_shifted_finite (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

theorem arithmetic_sequence_shift (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (m k : ℕ) : a (m + k) = a m + (k : ℝ) * d := by
  induction k with
  | zero => simp
  | succ k ih => rw [← add_assoc, h, ih]; push_cast; ring

theorem geometric_sequence_shift (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (m k : ℕ) : a (m + k) = a m * r ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [← add_assoc, h, ih]; ring

theorem recurrence_minus_two_step (a : ℕ → ℝ) (h0 : a 0 = 1) (h1 : a 1 = 0) (h : ∀ n, a (n + 2) = -a n) : ∀ n, a (2 * n) = (-1) ^ n ∧ a (2 * n + 1) = 0 := by
  intro n
  induction n with
  | zero => simp [h0, h1]
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+2 by ring, show 2*(n+1) = 2*n+2 by ring]
    simp [h, ih, pow_succ]

theorem recurrence_alternating_sign (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = -a n) : ∀ n, a n = (-1) ^ n * a 0 := by
  intro n
  induction n <;> simp [*, pow_succ]

theorem prod_pow_odd_exponents (x : ℝ) (n : ℕ) : ∏ i ∈ Finset.range n, x ^ (2 * i + 1) = x ^ (n ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    ring

theorem two_mul_choose_two_add_self (n : ℕ) : 2 * n.choose 2 + n = n ^ 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith [ih]

theorem tsum_geometric_neg_half : ∑' n : ℕ, (-1 / 2 : ℝ) ^ n = 2 / 3 := by
  rw [tsum_geometric_of_abs_lt_one] <;> norm_num [abs_lt]

theorem sum_choose_mul_pow_real (x : ℝ) (n : ℕ) : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * x ^ k = (1 + x) ^ n := by
  rw [add_comm 1 x, add_pow]
  simp [mul_comm]

theorem fib_add_six_eq (n : ℕ) : Nat.fib (n + 6) = 4 * Nat.fib (n + 3) + Nat.fib n := by
  simp only [Nat.fib_add_two] <;> ring

theorem sum_even_cubes (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (2 * i) ^ 3 = 2 * n ^ 2 * (n + 1) ^ 2 := by
  induction n <;> simp [Finset.sum_range_succ, *]
  ring

theorem sum_fourth_power_differences (n : ℕ) : ∑ i ∈ Finset.range n, (((i : ℤ) + 1) ^ 4 - (i : ℤ) ^ 4) = (n : ℤ) ^ 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_centered_hexagonal (n : ℕ) : ∑ i ∈ Finset.range n, (3 * i * (i + 1) + 1) = n ^ 3 := by induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem le_geom_sum_of_one_le (x : ℝ) (hx : 1 ≤ x) (n : ℕ) : (n : ℝ) ≤ ∑ i ∈ Finset.range n, x ^ i := by
  calc (n : ℝ) = ∑ i ∈ Finset.range n, (1:ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => one_le_pow₀ hx

theorem sq_le_two_pow_of_four_le (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith [Nat.mul_le_mul_left n hn]

theorem recurrence_add_succ_square (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n + 1) ^ 2) : ∀ n, 6 * a n = n * (n + 1) * (2 * n + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, mul_add, ih]
    ring

theorem recurrence_add_four_mul_plus_one (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 4 * n + 1) : ∀ n, a n + n = 2 * n ^ 2 := by
  intro n
  induction n <;> simp only [h, h0] <;> nlinarith

theorem recurrence_double_plus_three (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * a n + 3) : ∀ n, a n + 3 = 2 ^ (n + 2) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h]
    ring_nf at ih ⊢
    omega

theorem pell_recurrence_identity (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 2 * a (n + 1) + a n) : ∀ n, a (n + 1) ^ 2 - 2 * a n * a (n + 1) - a n ^ 2 = (-1) ^ n := by
  intro n
  induction n with
  | zero => simp [h0, h1]
  | succ n ih =>
    rw [h n]
    linear_combination -ih

theorem sum_three_mul_add_one (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (3 * i + 1) + n = 3 * n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ]; nlinarith

theorem sum_range_squares_real (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 = ((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1) / 6 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem sum_range_cubes_real (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) ^ 3 = ((n : ℝ) * ((n : ℝ) - 1) / 2) ^ 2 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem geom_sum_two_pow_real (n : ℕ) : ∑ i ∈ Finset.range n, (2 : ℝ) ^ i = 2 ^ n - 1 := by rw [geom_sum_eq] <;> norm_num

theorem geom_sum_neg_two_int (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (-2 : ℤ) ^ i = 1 - (-2) ^ n := by
  have := geom_sum_mul (-2 : ℤ) n
  linear_combination -this

theorem geom_sum_double_length (x : ℝ) (n : ℕ) : ∑ i ∈ Finset.range (2 * n), x ^ i = (1 + x) * ∑ i ∈ Finset.range n, (x ^ 2) ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n+1) = 2*n+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, pow_mul]
    ring

theorem sum_const_mul_range (k n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), k * i = k * n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

theorem telescoping_sum_inv_squares_odd_numerator (n : ℕ) : ∑ i ∈ Finset.range n, (2 * (i : ℝ) + 3) / (((i : ℝ) + 1) ^ 2 * ((i : ℝ) + 2) ^ 2) = 1 - 1 / ((n : ℝ) + 1) ^ 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem sum_succ_mul_choose (n : ℕ) : 2 * ∑ k ∈ Finset.range (n + 1), (k + 1) * n.choose k = (n + 2) * 2 ^ n := by
  cases n with
  | zero => simp
  | succ m =>
    have h1 := Nat.sum_range_choose (m+1)
    have h2 := Nat.sum_range_choose m
    rw [Finset.sum_range_succ'] at h1 ⊢
    have h3 : ∑ k ∈ Finset.range (m+1), (k+1+1) * (m+1).choose (k+1) = ∑ k ∈ Finset.range (m+1), ((m+1) * m.choose k + (m+1).choose (k+1)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Nat.add_one_mul_choose_eq]
      ring
    rw [h3, Finset.sum_add_distrib, ← Finset.mul_sum, h2]
    rw [pow_succ] at h1 ⊢
    nlinarith [h1]

theorem three_dvd_four_pow_sub_one (n : ℕ) : (3 : ℤ) ∣ 4 ^ n - 1 := by simpa using sub_dvd_pow_sub_pow (4 : ℤ) 1 n

theorem six_dvd_mul_succ_mul_two_mul_succ (n : ℕ) : 6 ∣ n * (n + 1) * (2 * n + 1) := by
  apply Nat.dvd_of_mod_eq_zero
  have : n % 6 < 6 := by omega
  interval_cases h : n % 6 <;> simp [Nat.mul_mod, Nat.add_mod, h]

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

theorem prod_one_add_inv_add_two (n : ℕ) : ∏ i ∈ Finset.range n, (1 + 1 / ((i : ℝ) + 2)) = ((n : ℝ) + 2) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp
    ring

theorem two_dvd_fib_three_mul (n : ℕ) : 2 ∣ Nat.fib (3 * n) := Nat.fib_dvd 3 _ (dvd_mul_right 3 n)

theorem fib_succ_le_two_mul_fib (n : ℕ) (hn : 1 ≤ n) : Nat.fib (n + 1) ≤ 2 * Nat.fib n := by
  have := @Nat.fib_add_one n (by omega)
  have := Nat.fib_mono (n.sub_le 1)
  omega

theorem goldenRatio_pow_add_two (n : ℕ) : Real.goldenRatio ^ (n + 2) = Real.goldenRatio ^ (n + 1) + Real.goldenRatio ^ n := by
  unfold Real.goldenRatio
  linear_combination ((1 + √5) / 2) ^ n / 4 * Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)

theorem goldenRatio_pow_succ_eq_fib (n : ℕ) : Real.goldenRatio ^ (n + 1) = (Nat.fib (n + 1) : ℝ) * Real.goldenRatio + (Nat.fib n : ℝ) := by
  have h : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := by
    unfold Real.goldenRatio
    linear_combination (1/4) * Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.fib_add_two]
    push_cast
    linear_combination (Nat.fib (k+1) : ℝ) * h

theorem recurrence_double_minus_one (a : ℕ → ℝ) (h0 : a 0 = 3) (h : ∀ n, a (n + 1) = 2 * a n - 1) : ∀ n, a n = 2 ^ (n + 1) + 1 := by
  intro n
  induction n with
  | zero => norm_num [h0]
  | succ k ih => rw [h, ih]; ring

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

theorem recurrence_second_order_three_one (a : ℕ → ℝ) (h0 : a 0 = 2) (h1 : a 1 = 4) (h : ∀ n, a (n + 2) = 4 * a (n + 1) - 3 * a n) : ∀ n, a n = 3 ^ n + 1 := by
  have key : ∀ n, a n = 3 ^ n + 1 ∧ a (n + 1) = 3 ^ (n + 1) + 1 := fun n => by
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

theorem recurrence_double_plus_index (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * a n + n) : ∀ n, a n + n + 1 = 2 ^ (n + 1) := by
  intro n
  induction n <;> simp_all [pow_succ] <;> omega

theorem recurrence_add_cube_real (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n : ℝ) ^ 3) : ∀ n, a n = ((n : ℝ) * ((n : ℝ) - 1) / 2) ^ 2 := by
  intro n
  induction n <;> simp [*] <;> ring

theorem recurrence_triple_plus_two_pow (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 3 * a n + 2 ^ n) : ∀ n, a n + 2 ^ n = 3 ^ n := by
  intro n
  induction n <;> simp [h0, h, pow_succ] <;> omega

theorem recurrence_add_neg_one_pow (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (-1) ^ n) : ∀ n, a n = (1 - (-1) ^ n) / 2 := by
  intro n
  induction n <;> simp [*, pow_succ] <;> ring

theorem recurrence_sum_of_previous (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = ∑ i ∈ Finset.range (n + 1), a i) : ∀ n, a (n + 1) = 2 ^ n := by
  intro n
  induction n with
  | zero => rw [h]; simp [h0]
  | succ n ih =>
    rw [h, Finset.sum_range_succ, ← h, ih]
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

theorem recurrence_harmonic_two (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * a n / (2 + a n)) : ∀ n, a n = 2 / ((n : ℝ) + 2) := by
  intro n
  induction n with
  | zero => norm_num [h0]
  | succ n ih =>
    rw [h, ih]
    push_cast
    field_simp
    try ring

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

theorem geometric_sequence_prod_sq (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : (∏ i ∈ Finset.range (n + 1), a i) ^ 2 = a 0 ^ (2 * (n + 1)) * r ^ (n * (n + 1)) := by
  have ha : ∀ n, a n = a 0 * r ^ n := by
    intro n
    induction n <;> simp [pow_succ, h, *] <;> ring
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_pow, ih, ha (k+1)]
    ring

theorem tsum_mul_geometric_one_third : ∑' n : ℕ, (n : ℝ) * (1 / 3 : ℝ) ^ n = 3 / 4 := by
  rw [tsum_coe_mul_geometric_of_norm_lt_one (show ‖(1/3:ℝ)‖ < 1 by norm_num [abs_of_pos])]
  norm_num

theorem tendsto_partial_sums_geometric_one_third : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 / 3 : ℝ) ^ i) Filter.atTop (nhds (3 / 2)) := by
  convert (hasSum_geometric_of_lt_one (r := (1/3:ℝ)) (by norm_num) (by norm_num)).tendsto_sum_nat
  norm_num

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

theorem sum_Icc_odd_numbers_real (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (2 * (i : ℝ) - 1) = (n : ℝ) ^ 2 := by
  induction n <;> simp_all [Finset.sum_Icc_succ_top] <;> linarith

theorem sum_inv_factorial_le_three (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((Nat.factorial i : ℕ) : ℝ) ≤ 3 := by
  simpa using (Real.sum_le_exp_of_nonneg zero_le_one n).trans (Real.exp_one_lt_d9.le.trans (by norm_num))

theorem arithmetic_sequence_sq_difference (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : a (n + 1) ^ 2 - a n ^ 2 = d * (a n + a (n + 1)) := by
  rw [h]
  ring

theorem arithmetic_sequence_outer_inner_sum (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : a n + a (n + 3) = a (n + 1) + a (n + 2) := by linarith [h n, (h (n+1) : a (n+2) = _), (h (n+2) : a (n+3) = _)]

theorem geometric_sequence_outer_inner_product (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : a n * a (n + 3) = a (n + 1) * a (n + 2) := by
  rw [show a (n+3) = r * a (n+2) from h _, show a (n+2) = r * a (n+1) from h _, h n]
  ring

theorem geometric_sequence_sum_squares (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : ∑ i ∈ Finset.range n, a i ^ 2 * (r ^ 2 - 1) = a 0 ^ 2 * (r ^ (2 * n) - 1) := by
  have ha : ∀ i, a i = a 0 * r ^ i := by
    intro i
    induction i with
    | zero => simp
    | succ k ih =>
      rw [h k, ih]
      ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, ha n]
    ring

theorem sum_Icc_squares_nat (n : ℕ) : 6 * ∑ i ∈ Finset.Icc 1 n, i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n <;> simp_all [Finset.sum_Icc_succ_top, mul_add] <;> ring

theorem sum_mul_pow_closed_form (x : ℝ) (n : ℕ) : (x - 1) ^ 2 * ∑ i ∈ Finset.range n, (i : ℝ) * x ^ i = ((n : ℝ) - 1) * x ^ (n + 1) - (n : ℝ) * x ^ n + x := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem sum_sq_mul_two_pow_int (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℤ) ^ 2 * 2 ^ i = 2 ^ n * ((n : ℤ) ^ 2 - 4 * (n : ℤ) + 6) - 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast [Finset.sum_range_succ, ih]
    ring

theorem sin_two_pow_mul_eq_prod_cos (x : ℝ) (n : ℕ) : Real.sin (2 ^ n * x) = 2 ^ n * Real.sin x * ∏ i ∈ Finset.range n, Real.cos (2 ^ i * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, Real.sin_two_mul, ih, Finset.prod_range_succ]
    ring

theorem sum_choose_mul_neg_two_pow (n : ℕ) : ∑ k ∈ Finset.range (n + 1), (-2 : ℤ) ^ k * (n.choose k : ℤ) = (-1) ^ n := by simpa using (add_pow (-2 : ℤ) 1 n).symm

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

theorem geom_sum_nat_general (k n : ℕ) : (∑ i ∈ Finset.range n, (k + 1) ^ i) * k + 1 = (k + 1) ^ n := geom_sum_mul_add k n

theorem alternating_geom_sum_int (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (-1 : ℤ) ^ i = 1 - (-1) ^ n := by rw [← mul_neg_geom_sum]; norm_num

theorem sum_quartic_consecutive_products (n : ℕ) : 5 * ∑ i ∈ Finset.range (n + 1), i * (i + 1) * (i + 2) * (i + 3) = n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem fib_four_mul_dvd (n : ℕ) : 3 ∣ Nat.fib (4 * n) := Nat.fib_dvd 4 (4 * n) (dvd_mul_right 4 n)

theorem fib_sq_add_two_eq (n : ℕ) : Nat.fib (n + 2) ^ 2 = Nat.fib n ^ 2 + Nat.fib (2 * n + 2) := by
  have h := Nat.fib_add (n + 1) n
  rw [show n + 1 + n + 1 = 2 * n + 2 by ring, show n + 1 + 1 = n + 2 from rfl] at h
  rw [h, Nat.fib_add_two]
  ring

theorem sum_sq_cauchy_schwarz (n : ℕ) : (∑ i ∈ Finset.range n, (i : ℝ)) ^ 2 ≤ (n : ℝ) * ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 := by simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := fun i : ℕ => (i:ℝ))

theorem sum_inv_factorial_telescoping (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) / ((Nat.factorial (i + 1) : ℕ) : ℝ) = 1 - 1 / ((Nat.factorial n : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ]
    push_cast
    field_simp
    ring

theorem telescoping_sum_two_pow_ratio (n : ℕ) : ∑ i ∈ Finset.range n, (2 : ℝ) ^ i / ((1 + 2 ^ i) * (1 + 2 ^ (i + 1))) = 1 / 2 - 1 / (1 + 2 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    field_simp
    ring

theorem prod_one_add_two_div_succ (n : ℕ) : ∏ i ∈ Finset.range n, (1 + 2 / ((i : ℝ) + 1)) = ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp
    ring

theorem sum_log_succ_eq_log_factorial (n : ℕ) : ∑ i ∈ Finset.range n, Real.log ((i : ℝ) + 1) = Real.log ((Nat.factorial n : ℕ) : ℝ) := by
  rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod, Real.log_prod] <;> simp [Nat.cast_add_one_ne_zero]

theorem tendsto_div_succ : Filter.Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 1) := tendsto_natCast_div_add_atTop 1

theorem tendsto_partial_sums_geometric (r : ℝ) (hr : |r| < 1) : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, r ^ i) Filter.atTop (nhds (1 / (1 - r))) := by simpa using (hasSum_geometric_of_abs_lt_one hr).tendsto_sum_nat

theorem arithmetic_sequence_sum_index_swap (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (m n p q : ℕ) (hmn : m + n = p + q) : a m + a n = a p + a q := by
  have hform : ∀ n : ℕ, a n = a 0 + (n : ℝ) * d := fun n => by
    induction n <;> simp [h, *] <;> ring
  rw [hform m, hform n, hform p, hform q]
  linear_combination d * (by exact_mod_cast hmn : (m:ℝ) + n = p + q)

theorem geometric_sequence_prod_index_swap (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (m n p q : ℕ) (hmn : m + n = p + q) : a m * a n = a p * a q := by
  have hk : ∀ k, a k = a 0 * r ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [h, ih]; ring
  rw [hk m, hk n, hk p, hk q, mul_mul_mul_comm, ← pow_add, hmn]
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

theorem geometric_sequence_tendsto_atTop (a : ℕ → ℝ) (r : ℝ) (hr : 1 < r) (h0 : 0 < a 0) (h : ∀ n, a (n + 1) = r * a n) : Filter.Tendsto a Filter.atTop Filter.atTop := by
  have : a = fun n => a 0 * r ^ n := funext fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [h n, ih]; ring
  rw [this]
  exact (tendsto_pow_atTop_atTop_of_one_lt hr).const_mul_atTop h0

theorem arithmetic_sequence_injective (a : ℕ → ℝ) (d : ℝ) (hd : d ≠ 0) (h : ∀ n, a (n + 1) = a n + d) : Function.Injective a := by
  have h1 : ∀ n : ℕ, a n = a 0 + n * d := by
    intro n
    induction n <;> simp [*] <;> ring
  intro m n hmn
  rw [h1 m, h1 n] at hmn
  simpa [hd] using hmn

theorem recurrence_half_average (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = (a n + 1) / 2) : ∀ n, a n = 1 - (1 / 2 : ℝ) ^ n := by
  intro n
  induction n <;> simp [*] <;> ring

theorem recurrence_three_pow_add (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 3 ^ n) : ∀ n, 2 * a n + 1 = 3 ^ n := by
  intro n
  induction n <;> simp [h, h0, pow_succ] <;> linarith

theorem recurrence_double_plus_three_pow (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 3 ^ n) : ∀ n, a n + 2 ^ n = 3 ^ n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih => simp only [h, pow_succ]; omega

theorem recurrence_continued_fraction_two (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 1 / (2 - a n)) : ∀ n, a n = (n : ℝ) / ((n : ℝ) + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have h1 : (n:ℝ) + 1 ≠ 0 := by positivity
    rw [h, ih, show 2 - (n:ℝ) / ((n:ℝ) + 1) = ((n:ℝ) + 2) / ((n:ℝ) + 1) by field_simp; ring, one_div_div]
    push_cast
    ring

theorem recurrence_third_order_square (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h2 : a 2 = 4) (h : ∀ n, a (n + 3) = 3 * a (n + 2) - 3 * a (n + 1) + a n) : ∀ n, a n = (n : ℝ) ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => norm_num [h0]
    | 1 => norm_num [h1]
    | 2 => norm_num [h2]
    | k+3 =>
      rw [h, ih k (by omega), ih (k+1) (by omega), ih (k+2) (by omega)]
      push_cast; ring

theorem recurrence_second_order_four_two (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 2) (h : ∀ n, a (n + 2) = 6 * a (n + 1) - 8 * a n) : ∀ n, a n = 4 ^ n - 2 ^ n := by
  have key : ∀ n, a n = 4 ^ n - 2 ^ n ∧ a (n+1) = 4 ^ (n+1) - 2 ^ (n+1) := fun n => by
    induction n with
    | zero => norm_num [h0, h1]
    | succ k ih => exact ⟨ih.2, by rw [h k, ih.1, ih.2]; ring⟩
  exact fun n => (key n).1

theorem recurrence_period_two (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = a n) : ∀ n, a (2 * n) = a 0 ∧ a (2 * n + 1) = a 1 := by
  intro n
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih => exact ⟨(h (2 * n)).trans ih.1, (h (2 * n + 1)).trans ih.2⟩

theorem recurrence_add_consecutive_products (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n + 1) * (n + 2)) : ∀ n, 3 * a n = n * (n + 1) * (n + 2) := fun n => by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [h]; nlinarith

theorem recurrence_double_plus_one_shift (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * a n + 1) : ∀ n, a n = 2 ^ (n + 1) - 1 := by
  intro n
  induction n with
  | zero => norm_num [h0]
  | succ n ih => rw [h, ih]; ring

theorem recurrence_add_odd_shift (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n + 2 * n + 3) : ∀ n, a n = (n + 1) ^ 2 := by
  intro n
  induction n <;> simp [*] <;> ring

theorem recurrence_fibonacci_shift (a : ℕ → ℕ) (h0 : a 0 = 1) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, a n = Nat.fib (n + 1) := Nat.twoStepInduction (by simp [h0]) (by simp [h1]) fun n p q => by
  rw [h, p, q, show n + 2 + 1 = n + 1 + 2 from rfl, Nat.fib_add_two (n := n + 1)]; omega

theorem sum_odd_consecutive_products (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * i + 1) * (2 * i + 3) + n = 4 * n ^ 3 + 6 * n ^ 2 := by
  induction n <;> simp [Finset.sum_range_succ] <;> nlinarith

theorem sum_mul_three_pow_int (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i : ℤ) * 3 ^ i = (2 * (n : ℤ) - 3) * 3 ^ n + 3 := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem sum_range_double_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), i + n = 2 * n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

theorem sum_range_even_odd_split (f : ℕ → ℝ) (n : ℕ) : ∑ i ∈ Finset.range (2 * n), f i = ∑ i ∈ Finset.range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, ih]
    ring

theorem geom_sum_le_card (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ (n : ℝ) := (Finset.sum_le_sum fun i _ => pow_le_one₀ h0 h1).trans (by simp)

theorem cube_as_triangular_square_difference (n : ℕ) : (n + 1) ^ 2 * (n + 2) ^ 2 = n ^ 2 * (n + 1) ^ 2 + 4 * (n + 1) ^ 3 := by
  ring

theorem geom_sum_one_quarter (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 4 : ℝ) ^ i = 4 / 3 - 4 / 3 * (1 / 4 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

theorem prod_succ_div_add_two (n : ℕ) : ∏ i ∈ Finset.range n, (((i : ℝ) + 1) / ((i : ℝ) + 2)) = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp
    try ring

theorem prod_one_sub_two_div_add_three (n : ℕ) : ∏ i ∈ Finset.range n, (1 - 2 / ((i : ℝ) + 3)) = 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp
    ring

theorem sum_fib_alternating_shift (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (Nat.fib (i + 1) : ℤ) = (-1) ^ n * (Nat.fib n : ℤ) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.fib_add_two]
    push_cast
    ring

theorem arithmetic_sequence_difference_shift (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (m n k : ℕ) : a (m + k) - a m = a (n + k) - a n := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [← add_assoc, h]
    linarith

theorem geometric_sequence_shift_cross (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (m n k : ℕ) : a (m + k) * a n = a (n + k) * a m := by
  have key : ∀ j i, a (i + j) = r^j * a i := by
    intro j i
    induction j with
    | zero => simp
    | succ j ih => rw [← add_assoc, h, ih]; ring
  rw [key k m, key k n]
  ring

theorem geometric_sequence_partial_sum_div (a : ℕ → ℝ) (r : ℝ) (hr : r ≠ 1) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : ∑ i ∈ Finset.range n, a i = a 0 * (r ^ n - 1) / (r - 1) := by
  have ha : ∀ i, a i = a 0 * r ^ i := fun i => by
    induction i <;> simp [h, pow_succ, *] <;> ring
  rw [Finset.sum_congr rfl fun i _ => ha i, ← Finset.mul_sum, geom_sum_eq hr n, mul_div_assoc]

theorem arithmetic_sequence_tendsto_atBot (a : ℕ → ℝ) (d : ℝ) (hd : d < 0) (h : ∀ n, a (n + 1) = a n + d) : Filter.Tendsto a Filter.atTop Filter.atBot := by
  have hform : ∀ n : ℕ, a n = a 0 + n * d := fun n => by
    induction n with
    | zero => simp
    | succ k ih => rw [h k, ih]; push_cast; ring
  rw [Filter.tendsto_atBot]
  intro b
  obtain ⟨N, hN⟩ := exists_nat_gt ((a 0 - b) / (-d))
  rw [div_lt_iff₀ (by linarith)] at hN
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  rw [hform n]
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

theorem recurrence_mul_succ_factorial (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = (n + 2) * a n) : ∀ n, a n = Nat.factorial (n + 1) := by
  intro n
  induction n <;> simp_all [Nat.factorial_succ]

theorem recurrence_product_decay (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n * ((n : ℝ) + 1) / ((n : ℝ) + 2)) : ∀ n, a n = 1 / ((n : ℝ) + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    push_cast
    field_simp <;> ring

theorem recurrence_second_order_two_roots (r s : ℝ) (a : ℕ → ℝ) (h0 : a 0 = 1) (h1 : a 1 = r + s) (h : ∀ n, a (n + 2) = (r + s) * a (n + 1) - r * s * a n) : ∀ n, a n * (r - s) = r ^ (n + 1) - s ^ (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · rw [h0]; ring
    · simp [h1]; ring
    · rw [h n]
      linear_combination (r + s) * ih (n + 1) (by omega) - r * s * ih n (by omega)

theorem recurrence_add_geometric_real (r : ℝ) (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + r ^ n) : ∀ n, (r - 1) * a n = r ^ n - 1 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [h]; linear_combination ih

theorem recurrence_step_two_geometric (a : ℕ → ℝ) (h0 : a 0 = 1) (h1 : a 1 = 2) (h : ∀ n, a (n + 2) = 4 * a n) : ∀ n, a n = 2 ^ n := fun n => match n with
  | 0 => by simp [h0]
  | 1 => by simp [h1]
  | n + 2 => by rw [h, recurrence_step_two_geometric a h0 h1 h n]; ring

theorem recurrence_triple_minus_two (a : ℕ → ℝ) (h0 : a 0 = 3) (h : ∀ n, a (n + 1) = 3 * a n - 2) : ∀ n, a n = 2 * 3 ^ n + 1 := by
  intro n
  induction n <;> norm_num [*] <;> ring

theorem sum_range_two_mul_add_two (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 2) = n * (n + 1) := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem sum_range_mul_succ_cube (n : ℕ) : (3 * ∑ i ∈ Finset.range n, i * (i + 1)) + n = n ^ 3 := by
  induction n <;> simp [Finset.sum_range_succ] at * <;> nlinarith

theorem geom_sum_neg_half (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (-1 / 2 : ℝ) ^ i = 2 - 2 * (-1 / 2 : ℝ) ^ n := by
  rw [geom_sum_eq (by norm_num)]
  ring

theorem geom_sum_three_real (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (3 : ℝ) ^ i = 3 ^ n - 1 := by rw [← geom_sum_mul]; ring

theorem tsum_geometric_one_quarter : ∑' n : ℕ, (1 / 4 : ℝ) ^ n = 4 / 3 := by rw [tsum_geometric_of_lt_one] <;> norm_num

theorem tsum_geometric_succ_general (x : ℝ) (hx : |x| < 1) : ∑' n : ℕ, x ^ (n + 1) = x / (1 - x) := by
  simp_rw [pow_succ, tsum_mul_right, tsum_geometric_of_abs_lt_one hx, div_eq_inv_mul]

theorem recurrence_add_two_mul_succ (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 2 * n + 2) : ∀ n, a n = n * (n + 1) := by
  intro n
  induction n <;> simp [*] <;> ring

theorem recurrence_triple_plus_two_nat (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 3 * a n + 2) : ∀ n, a n + 1 = 2 * 3 ^ n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, pow_succ]
    omega

theorem recurrence_add_two_pow_succ (a : ℕ → ℕ) (h0 : a 0 = 2) (h : ∀ n, a (n + 1) = a n + 2 ^ (n + 1)) : ∀ n, a n = 2 ^ (n + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih]
    ring

theorem recurrence_second_order_one_two (a : ℕ → ℝ) (h0 : a 0 = 1) (h1 : a 1 = 2) (h : ∀ n, a (n + 2) = a (n + 1) + 2 * a n) : ∀ n, a n = 2 ^ n := by
  intro n
  have : a n = 2 ^ n ∧ a (n + 1) = 2 ^ (n + 1) := by
    induction n with
    | zero => simp [h0, h1]
    | succ k ih => exact ⟨ih.2, by rw [h k, ih.1, ih.2]; ring⟩
  exact this.1

theorem recurrence_period_six (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = a (n + 1) - a n) : ∀ n, a (n + 6) = a n := by
  intro n
  have e2 : a (n+3) = a (n+2) - a (n+1) := h (n+1)
  have e3 : a (n+4) = a (n+3) - a (n+2) := h (n+2)
  have e4 : a (n+5) = a (n+4) - a (n+3) := h (n+3)
  have e5 : a (n+6) = a (n+5) - a (n+4) := h (n+4)
  linarith [h n]

theorem prod_fermat_numbers (n : ℕ) : (∏ i ∈ Finset.range n, (2 ^ (2 ^ i) + 1)) + 2 = 2 ^ (2 ^ n) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, pow_succ, pow_mul]
    generalize (∏ i ∈ Finset.range n, (2 ^ (2 ^ i) + 1)) = P at *
    generalize 2 ^ (2 ^ n) = x at *
    obtain rfl : x = P + 1 := by omega
    ring

theorem sum_idx_div_two_pow_succ (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) / 2 ^ (i + 1) = 1 - ((n : ℝ) + 1) / 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    push_cast
    field_simp <;> ring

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

theorem arithmetic_sequence_alternating_sum (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : ∑ i ∈ Finset.range (2 * n), (-1 : ℝ) ^ i * a i = -(n : ℝ) * d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, h, pow_succ, pow_mul]
    push_cast
    ring

theorem geometric_sequence_sum_even_terms (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : ∑ i ∈ Finset.range n, a (2 * i) * (r ^ 2 - 1) = a 0 * (r ^ (2 * n) - 1) := by
  have ha : ∀ k, a k = r ^ k * a 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [h, ih]; ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, ha (2 * n)]
    ring

theorem geometric_sequence_sum_shift (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : ∑ i ∈ Finset.range n, a (i + 1) = r * ∑ i ∈ Finset.range n, a i := by simp [h, Finset.mul_sum]

theorem geometric_sequence_nonneg (a : ℕ → ℝ) (r : ℝ) (hr : 0 ≤ r) (h0 : 0 ≤ a 0) (h : ∀ n, a (n + 1) = r * a n) : ∀ n, 0 ≤ a n := by
  intro n
  induction n <;> simp_all [mul_nonneg]

theorem geometric_sequence_abs_eq (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) : ∀ n, |a n| = |a 0| * |r| ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [h, abs_mul, ih]; ring

theorem geometric_sequence_summable (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ n, a (n + 1) = r * a n) : Summable a := by
  have : a = fun n => a 0 * r ^ n := funext fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [h, ih]; ring
  rw [this]
  exact (summable_geometric_of_abs_lt_one hr).mul_left (a 0)

theorem geometric_sequence_tsum (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ n, a (n + 1) = r * a n) : ∑' n : ℕ, a n = a 0 / (1 - r) := by
  have h1 : ∀ n, a n = a 0 * r ^ n := fun n => by
    induction n <;> simp [h, pow_succ, *] <;> ring
  rw [tsum_congr h1, tsum_mul_left, tsum_geometric_of_abs_lt_one hr, div_eq_mul_inv]

theorem alternating_sum_squares_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), (-1 : ℤ) ^ i * (i : ℤ) ^ 2 = -((n : ℤ) * (2 * (n : ℤ) - 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [pow_succ, pow_mul] <;> ring

theorem sum_half_floor_even_range (n : ℕ) : (∑ i ∈ Finset.range (2 * n), i / 2) + n = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega]
    nlinarith [ih]

theorem sum_mod_two_even_range (n : ℕ) : ∑ i ∈ Finset.range (2 * n), i % 2 = n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k+1) = 2*k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    omega

theorem recurrence_mean_two_difference (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = (a (n + 1) + a n) / 2) : ∀ n, a (n + 1) - a n = (-1 / 2 : ℝ) ^ n * (a 1 - a 0) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    linear_combination (-1/2 : ℝ) * ih + (h n : a (n+1+1) = _)

theorem recurrence_add_half_pow (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 1 / 2 ^ (n + 1)) : ∀ n, a n = 1 - 1 / 2 ^ n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih, pow_succ]
    field_simp <;> ring

theorem recurrence_second_order_one_neg_three (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 4) (h : ∀ n, a (n + 2) = -2 * a (n + 1) + 3 * a n) : ∀ n, a n = 1 - (-3) ^ n := by
  have key : ∀ n, a n = 1 - (-3) ^ n ∧ a (n+1) = 1 - (-3) ^ (n+1) := fun n => by
    induction n with
    | zero => norm_num [h0, h1]
    | succ k ih =>
      exact ⟨ih.2, by rw [show k + 1 + 1 = k + 2 from rfl, h, ih.1, ih.2]; ring⟩
  exact fun n => (key n).1

theorem recurrence_third_order_three_two (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h2 : a 2 = 5) (h : ∀ n, a (n + 3) = 6 * a (n + 2) - 11 * a (n + 1) + 6 * a n) : ∀ n, a n = 3 ^ n - 2 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => norm_num [h0]
    | 1 => norm_num [h1]
    | 2 => norm_num [h2]
    | k+3 => rw [h, ih k (by omega), ih (k+1) (by omega), ih (k+2) (by omega)]; ring

theorem sum_inv_triangular_numbers (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((((i : ℝ) + 1) * ((i : ℝ) + 2)) / 2) = 2 * (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem six_dvd_mul_succ_mul_add_two (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  apply Nat.dvd_of_mod_eq_zero
  have : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases h : n % 6 <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem eight_dvd_nine_pow_sub_one (n : ℕ) : (8 : ℤ) ∣ 9 ^ n - 1 := by simpa using sub_dvd_pow_sub_pow (9:ℤ) 1 n

theorem fib_add_five (n : ℕ) : Nat.fib (n + 5) = 5 * Nat.fib (n + 1) + 3 * Nat.fib n := by
  simp only [Nat.fib_add_two]; ring

theorem sum_two_pow_lt (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := by
  induction n <;> simp_all [Finset.sum_range_succ, pow_succ] <;> omega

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

theorem sum_fib_succ_range (n : ℕ) : (∑ i ∈ Finset.range n, Nat.fib (i + 1)) + 1 = Nat.fib (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.fib_add_two (n := n + 1), show n + 1 + 1 = n + 2 from rfl]
    omega

theorem sum_choose_range_missing_top (n : ℕ) : (∑ k ∈ Finset.range (n + 1), (n + 1).choose k) + 1 = 2 ^ (n + 1) := by simpa [Finset.sum_range_succ] using Nat.sum_range_choose (n+1)

theorem sum_even_odd_square_differences (n : ℕ) : ∑ i ∈ Finset.range n, ((2 * (i : ℤ) + 2) ^ 2 - (2 * (i : ℤ) + 1) ^ 2) = (n : ℤ) * (2 * (n : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_range_four_mul_add_three (n : ℕ) : ∑ i ∈ Finset.range n, (4 * i + 3) = n * (2 * n + 1) := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem recurrence_second_difference_constant (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) - 2 * a (n + 1) + a n = 2) : ∀ n, a n = (n : ℝ) ^ 2 := by
  have key : ∀ n : ℕ, a n = (n : ℝ) ^ 2 ∧ a (n + 1) = ((n : ℝ) + 1) ^ 2 := fun n => by
    induction n with
    | zero => norm_num [h0, h1]
    | succ k ih =>
      push_cast
      exact ⟨ih.2, by show a (k + 2) = _; linear_combination h k + 2 * ih.2 - ih.1⟩
  exact fun n => (key n).1

theorem recurrence_mul_two_pow_index (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n * 2 ^ (n + 1)) : ∀ n, a n ^ 2 = 2 ^ (n * (n + 1)) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [h, mul_pow, ih, ← pow_mul, ← pow_add]; ring

theorem tsum_geometric_difference : ∑' n : ℕ, ((1 / 2 : ℝ) ^ n - (1 / 3 : ℝ) ^ n) = 1 / 2 := ((hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).sub
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num))).tsum_eq.trans (by norm_num)

theorem sum_succ_mul_pow_closed_form (x : ℝ) (n : ℕ) : (x - 1) ^ 2 * ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * x ^ i = (n : ℝ) * x ^ (n + 1) - ((n : ℝ) + 1) * x ^ n + 1 := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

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

theorem geometric_sequence_even_subseq_ratio (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) : ∀ n, a (2 * (n + 1)) = r ^ 2 * a (2 * n) := fun n => by rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, h, h]; ring

theorem geometric_sequence_partial_sum_tendsto (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ n, a (n + 1) = r * a n) : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, a i) Filter.atTop (nhds (a 0 / (1 - r))) := by
  have ha : ∀ n, a n = a 0 * r ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [h, ih, pow_succ]; ring
  rw [div_eq_mul_inv]
  exact ((hasSum_geometric_of_abs_lt_one hr).mul_left (a 0)).tendsto_sum_nat.congr fun n => Finset.sum_congr rfl fun i _ => (ha i).symm

end FiniteSums
