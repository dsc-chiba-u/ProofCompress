import Mathlib

namespace FiniteSums

theorem gauss_sum_range (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem sum_first_odd_numbers (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem sum_squares_closed_form (n : ℕ) : 6 * ∑ i ∈ Finset.range (n + 1), i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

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
    have h1 : ∑ i ∈ Finset.range (k + 1 + 1), i ^ 3
        = ∑ i ∈ Finset.range (k + 1), i ^ 3 + (k + 1) ^ 3 := Finset.sum_range_succ _ _
    have h2 : ∑ i ∈ Finset.range (k + 1 + 1), i
        = ∑ i ∈ Finset.range (k + 1), i + (k + 1) := Finset.sum_range_succ _ _
    rw [h1, h2, ih]
    have hS := h k
    generalize ∑ i ∈ Finset.range (k + 1), i = S at hS ⊢
    have h3 : 2 * S * (k + 1) = k * (k + 1) * (k + 1) := by rw [hS]
    nlinarith [h3]

theorem sum_cubes_closed_form (n : ℕ) : 4 * ∑ i ∈ Finset.range (n + 1), i ^ 3 = n ^ 2 * (n + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem geom_sum_real_closed_form (x : ℝ) (hx : x ≠ 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i = (x ^ n - 1) / (x - 1) := by
  exact geom_sum_eq hx n

theorem geom_sum_one_half (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem telescoping_sum_inv_consecutive_product (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    have h3 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

theorem sum_succ_mul_factorial (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) * Nat.factorial (i + 1) + 1 = Nat.factorial (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ (n + 1)]
    nlinarith [ih]

theorem sum_mul_factorial (n : ℕ) : ∑ i ∈ Finset.range n, i * Nat.factorial i + 1 = Nat.factorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ]
    have h : (n+1) * Nat.factorial n = n * Nat.factorial n + Nat.factorial n := by ring
    rw [h]
    linarith

theorem arithmetic_progression_sum_real (a d : ℝ) (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (a + (i : ℝ) * d) = (n : ℝ) * (2 * a + ((n : ℝ) - 1) * d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem geom_sum_mul_ratio_sub_one (a r : ℝ) (n : ℕ) : ∑ i ∈ Finset.range n, a * r ^ i * (r - 1) = a * (r ^ n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem sum_fib_range (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib i + 1 = Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h : Nat.fib (n+1+1) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
    omega

theorem sum_fib_squares (n : ℕ) : ∑ i ∈ Finset.range (n + 1), Nat.fib i ^ 2 = Nat.fib n * Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : Nat.fib (n+1+1) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
    rw [h]
    ring

theorem sum_fib_odd_indices (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (2 * i + 1) = Nat.fib (2 * n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have : 2 * (k+1) = 2*k + 2 := by ring
    rw [this, Nat.fib_add_two]

theorem sum_fib_even_indices (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (2 * i + 2) + 1 = Nat.fib (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h : Nat.fib (2*n+3) = Nat.fib (2*n+1) + Nat.fib (2*n+2) := Nat.fib_add_two
    have e1 : 2*(n+1)+1 = 2*n+3 := by ring
    have e2 : 2*n+2 = 2*n+2 := rfl
    rw [e1]
    omega

theorem fib_cassini_identity (n : ℕ) : (Nat.fib (n + 2) : ℤ) * (Nat.fib n : ℤ) - (Nat.fib (n + 1) : ℤ) ^ 2 = (-1) ^ (n + 1) := by
  induction n with
  | zero => simp [Nat.fib_two]
  | succ n ih =>
    have h1n : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) :=
      Nat.fib_add_two (n := n + 1)
    have h1 : (Nat.fib (n + 3) : ℤ) = (Nat.fib (n + 1) : ℤ) + (Nat.fib (n + 2) : ℤ) := by
      exact_mod_cast h1n
    have h2 : (Nat.fib (n + 2) : ℤ) = (Nat.fib n : ℤ) + (Nat.fib (n + 1) : ℤ) := by
      have := Nat.fib_add_two (n := n)
      exact_mod_cast this
    show (Nat.fib (n + 3) : ℤ) * (Nat.fib (n + 1) : ℤ) - (Nat.fib (n + 2) : ℤ) ^ 2 = (-1) ^ (n + 1 + 1)
    rw [h1]
    rw [h2] at ih ⊢
    linear_combination (-1 : ℤ) * ih

theorem alternating_binomial_sum_zero (n : ℕ) : ∑ k ∈ Finset.range (n + 2), (-1 : ℤ) ^ k * (((n + 1).choose k : ℕ) : ℤ) = 0 := by
  have h := Int.alternating_sum_range_choose (n := n + 1)
  rw [if_neg (Nat.succ_ne_zero n)] at h
  exact h

theorem hockey_stick_identity (n k : ℕ) : ∑ i ∈ Finset.range (n + 1), i.choose k = (n + 1).choose (k + 1) := by
  induction n with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_succ_succ]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h := Nat.choose_succ_succ (n+1) k
    first
      | omega
      | (rw [h]; ring)
      | (simp only [Nat.succ_eq_add_one] at h; omega)

theorem sum_mul_choose_eq_mul_pow_two (n : ℕ) : ∑ k ∈ Finset.range (n + 2), k * (n + 1).choose k = (n + 1) * 2 ^ n := by
  rw [Finset.sum_range_succ']
  simp only [zero_mul, add_zero]
  have h : ∀ k ∈ Finset.range (n+1), (k+1) * (n+1).choose (k+1) = (n+1) * n.choose k := by
    intro k _
    have := Nat.add_one_mul_choose_eq n k
    rw [this]
    ring
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, Nat.sum_range_choose]

theorem recurrence_doubling_closed_form (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * a n) : ∀ n, a n = 2 ^ n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih => rw [h k, ih]; ring

theorem recurrence_arithmetic_closed_form (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) : ∀ n, a n = a 0 + (n : ℝ) * d := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [h k, ih]
    push_cast
    ring

theorem recurrence_geometric_closed_form (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) : ∀ n, a n = a 0 * r ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [h k, ih]
    ring

theorem recurrence_double_plus_one (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 1) : ∀ n, a n = 2 ^ n - 1 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    ring

theorem recurrence_second_order_five_six (a : ℕ → ℝ) (h0 : a 0 = 2) (h1 : a 1 = 5) (h : ∀ n, a (n + 2) = 5 * a (n + 1) - 6 * a n) : ∀ n, a n = 2 ^ n + 3 ^ n := by
  have key : ∀ n, a n = 2 ^ n + 3 ^ n ∧ a (n+1) = 2 ^ (n+1) + 3 ^ (n+1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    | succ k ih =>
      obtain ⟨h2, h3⟩ := ih
      refine ⟨h3, ?_⟩
      rw [h k, h3, h2]
      ring
  intro n
  exact (key n).1

theorem recurrence_fibonacci_eq_fib (a : ℕ → ℕ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, a n = Nat.fib n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [h0]
    | 1, _ => simp [h1]
    | k + 2, ih =>
      rw [h k, ih (k+1) (by omega), ih k (by omega), Nat.fib_add_two, add_comm]

theorem arithmetic_sequence_partial_sum (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : 2 * ∑ i ∈ Finset.range n, a i = (n : ℝ) * (2 * a 0 + ((n : ℝ) - 1) * d) := by
  have hc : ∀ i : ℕ, a i = a 0 + (i : ℝ) * d := by
    intro i
    induction i with
    | zero => simp
    | succ k ih =>
      rw [h, ih]
      push_cast
      ring
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, hc k]
    push_cast
    ring

theorem tsum_geometric_half_shifted : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = 1 := by
  have h : ∀ n : ℕ, (1/2 : ℝ)^(n+1) = (1/2) * (1/2)^n := fun n => by ring
  calc ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = ∑' n : ℕ, (1/2 : ℝ) * (1/2)^n := tsum_congr h
    _ = (1/2 : ℝ) * ∑' n : ℕ, (1/2 : ℝ)^n := tsum_mul_left
    _ = 1 := by rw [tsum_geometric_two]; norm_num

theorem tendsto_partial_sums_geometric_half : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i) Filter.atTop (nhds 2) := by
  exact hasSum_geometric_two.tendsto_sum_nat

theorem telescoping_sum_odd_reciprocal_products (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 3)) = (n : ℝ) / (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
    have h3 : (2 * ((n : ℝ) + 1) + 1) ≠ 0 := by positivity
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
    nlinarith [ih]

theorem sum_mul_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, i * 2 ^ i + 2 ^ (n + 1) = n * 2 ^ n + 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : (2:ℕ) ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
    have h2 : (2:ℕ) ^ (n + 1 + 1) = 2 ^ n * 2 * 2 := by rw [pow_succ, pow_succ]
    rw [h1] at ih
    rw [h2, h1]
    nlinarith [ih]

theorem sum_odd_squares (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * i + 1) ^ 2 + n = 4 * n ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem sum_first_even_numbers (n : ℕ) : ∑ i ∈ Finset.range (n + 1), 2 * i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem sum_inverse_squares_bound (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (1 : ℝ) / (((i : ℝ) + 1) ^ 2) ≤ 2 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 : 1/((k:ℝ)+1+1)^2 ≤ 1/(((k:ℝ)+1)*((k:ℝ)+1+1)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
    have h2 : 1/(((k:ℝ)+1)*((k:ℝ)+1+1)) = 1/((k:ℝ)+1) - 1/((k:ℝ)+1+1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity)]
      ring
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
    have h : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h2 : (-1 : ℤ) ^ (2 * n) = 1 := (even_two_mul n).neg_one_pow
    rw [pow_succ, h2]
    norm_num

theorem alternating_sum_odd_numbers (n : ℕ) : ∑ i ∈ Finset.range n, (-1 : ℤ) ^ i * (2 * (i : ℤ) + 1) = (-1) ^ (n + 1) * (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem prod_one_add_inv_succ (n : ℕ) : ∏ i ∈ Finset.range n, (1 + 1 / ((i : ℝ) + 1)) = (n : ℝ) + 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    have h : (k:ℝ) + 1 ≠ 0 := by positivity
    push_cast
    first | (field_simp; ring) | field_simp

theorem prod_one_sub_inv_add_two (n : ℕ) : ∏ i ∈ Finset.range n, (1 - 1 / ((i : ℝ) + 2)) = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem sum_choose_sq_eq_central_binomial (n : ℕ) : ∑ k ∈ Finset.range (n + 1), (n.choose k) ^ 2 = (2 * n).choose n := by
  rw [two_mul, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := by
    have := Finset.mem_range.mp hk
    omega
  simp only [Nat.choose_symm hk', sq]

theorem recurrence_add_index_closed_form (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n : ℝ)) : ∀ n, a n = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, ih]
    push_cast
    ring

theorem recurrence_add_odd_closed_form (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 2 * n + 1) : ∀ n, a n = n ^ 2 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, ih]
    ring

theorem recurrence_factorial_closed_form (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = (n + 1) * a n) : ∀ n, a n = Nat.factorial n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [h n, ih, Nat.factorial_succ]

theorem arithmetic_sequence_strictMono (a : ℕ → ℝ) (d : ℝ) (hd : 0 < d) (h : ∀ n, a (n + 1) = a n + d) : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [h n]
  linarith

theorem geometric_sequence_square_mean (a r : ℝ) (b : ℕ → ℝ) (hb : ∀ n, b n = a * r ^ n) (n : ℕ) : b (n + 1) ^ 2 = b n * b (n + 2) := by
  rw [hb, hb, hb]
  ring

theorem arithmetic_sequence_middle_term (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : 2 * a (n + 1) = a n + a (n + 2) := by
  have h1 := h n
  have h2 : a (n+2) = a (n+1) + d := h (n+1)
  linarith

theorem sum_Icc_one_to_n (n : ℕ) : 2 * ∑ i ∈ Finset.Icc 1 n, i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

theorem sum_Icc_squares_real (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

theorem sum_fourth_powers_real (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (i : ℝ) ^ 4 = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (3 * (n : ℝ) ^ 2 + 3 * (n : ℝ) - 1) / 30 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_two_pow_add_one (n : ℕ) : (∑ i ∈ Finset.range n, 2 ^ i) + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem geom_sum_one_third (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 3 : ℝ) ^ i = 3 / 2 - 3 / 2 * (1 / 3 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem telescoping_sum_three_consecutive_inv (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2) * ((i : ℝ) + 3)) = (n : ℝ) * ((n : ℝ) + 3) / (4 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    have h3 : ((n : ℝ) + 3) ≠ 0 := by positivity
    push_cast
    have h4 : ((n : ℝ) + 1 + 1) = (n : ℝ) + 2 := by ring
    have h5 : ((n : ℝ) + 1 + 2) = (n : ℝ) + 3 := by ring
    have h6 : ((n : ℝ) + 1 + 3) = (n : ℝ) + 4 := by ring
    rw [h4, h5, h6]
    field_simp
    ring

theorem sum_choose_diagonal (n m : ℕ) : ∑ k ∈ Finset.range (m + 1), (n + k).choose k = (n + m + 1).choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h : n + (m + 1) + 1 = (n + m + 1) + 1 := by ring
    have h2 : (n + (m+1)).choose (m+1) = (n+m+1).choose (m+1) := rfl
    rw [h, Nat.choose_succ_succ, h2]

theorem recurrence_triple_plus_two (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 3 * a n + 2) : ∀ n, a n = 3 ^ n - 1 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    ring

theorem recurrence_jacobsthal (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + 2 * a n) : ∀ n, a n = (2 ^ n - (-1) ^ n) / 3 := by
  have key : ∀ n, a n = (2 ^ n - (-1) ^ n) / 3 ∧ a (n + 1) = (2 ^ (n + 1) - (-1) ^ (n + 1)) / 3 := by
    intro n
    induction n with
    | zero =>
      constructor
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih
      refine ⟨ih1, ?_⟩
      rw [show k + 1 + 1 = k + 2 by ring, h k, ih1, ih0]
      ring
  intro n
  exact (key n).1

theorem recurrence_lucas_fib (a : ℕ → ℕ) (h0 : a 0 = 2) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, a (n + 1) = Nat.fib n + Nat.fib (n + 2) := by
  have key : ∀ n, a (n + 1) = Nat.fib n + Nat.fib (n + 2) ∧ a (n + 2) = Nat.fib (n + 1) + Nat.fib (n + 3) := by
    intro n
    induction n with
    | zero =>
      have h2 := h 0
      have f2 : Nat.fib 2 = 1 := by decide
      have f3 : Nat.fib 3 = 2 := by decide
      have f1 : Nat.fib 1 = 1 := by decide
      have f0 : Nat.fib 0 = 0 := by decide
      simp only [Nat.zero_add] at *
      constructor
      · omega
      · omega
    | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨ih2, ?_⟩
      have h3 := h (n + 1)
      have e1 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
      have e2 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two (n := n + 2)
      have e3 : n + 1 + 2 = n + 3 := rfl
      have e4 : n + 1 + 1 = n + 2 := rfl
      have e5 : n + 1 + 3 = n + 4 := rfl
      rw [e3] at h3 ⊢
      rw [e4] at h3 ⊢
      rw [e5]
      omega
  intro n
  exact (key n).1

theorem recurrence_add_two_pow (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 2 ^ n) : ∀ n, a n + 1 = 2 ^ n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, pow_succ]
    omega

theorem recurrence_affine_closed_form (a : ℕ → ℝ) (r c : ℝ) (hr : r ≠ 1) (h : ∀ n, a (n + 1) = r * a n + c) : ∀ n, a n = r ^ n * (a 0 - c / (1 - r)) + c / (1 - r) := by
  intro n
  have hd : (1 - r) ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n, ih]
    field_simp
    ring

theorem recurrence_double_root (a : ℕ → ℝ) (h0 : a 0 = 1) (h1 : a 1 = 4) (h : ∀ n, a (n + 2) = 4 * a (n + 1) - 4 * a n) : ∀ n, a n = ((n : ℝ) + 1) * 2 ^ n := by
  have key : ∀ n, a n = ((n : ℝ) + 1) * 2 ^ n ∧ a (n+1) = (((n+1 : ℕ) : ℝ) + 1) * 2 ^ (n+1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨ih2, ?_⟩
      rw [show n+1+1 = n+2 from rfl, h n, ih1, ih2]
      push_cast
      ring
  intro n
  exact (key n).1

theorem recurrence_telescoping_inverse (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) : ∀ n, a n = 1 - 1 / ((n : ℝ) + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    push_cast
    have h1 : (n:ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n:ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n:ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

theorem geometric_sequence_strictMono (a : ℕ → ℝ) (r : ℝ) (hr : 1 < r) (h0 : 0 < a 0) (h : ∀ n, a (n + 1) = r * a n) : StrictMono a := by
  have hpos : ∀ n, 0 < a n := by
    intro n
    induction n with
    | zero => exact h0
    | succ k ih =>
      rw [h k]
      exact mul_pos (by linarith) ih
  apply strictMono_nat_of_lt_succ
  intro n
  rw [h n]
  have := hpos n
  nlinarith

theorem sum_arith_three_i_plus_two (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (3 * i + 2) = n * (3 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem prod_pow_range_sq (x : ℝ) (n : ℕ) : (∏ i ∈ Finset.range (n + 1), x ^ i) ^ 2 = x ^ (n * (n + 1)) := by
  rw [Finset.prod_pow_eq_pow_sum, ← pow_mul, Finset.sum_range_id_mul_two, Nat.add_sub_cancel]
  congr 1
  ring

theorem prod_odd_mul_two_pow_factorial (n : ℕ) : (∏ i ∈ Finset.range n, (2 * i + 1)) * (2 ^ n * Nat.factorial n) = Nat.factorial (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, show 2*(n+1) = (2*n+1)+1 by ring,
      Nat.factorial_succ (2*n+1), Nat.factorial_succ (2*n), Nat.factorial_succ n, pow_succ]
    rw [← ih]
    ring

theorem prod_squares_over_neighbors (n : ℕ) : ∏ i ∈ Finset.range n, (((i : ℝ) + 2) ^ 2 / (((i : ℝ) + 1) * ((i : ℝ) + 3))) = 2 * ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have h1 : ((n:ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((n:ℝ) + 2) ≠ 0 := by positivity
    have h3 : ((n:ℝ) + 3) ≠ 0 := by positivity
    push_cast
    have h4 : ((n:ℝ) + 1 + 2) = (n:ℝ) + 3 := by ring
    have h5 : ((n:ℝ) + 1 + 1) = (n:ℝ) + 2 := by ring
    rw [h4, h5]
    field_simp <;> ring

theorem sum_Icc_cubes_real (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ 3 = ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

theorem sum_triple_consecutive_products (n : ℕ) : 4 * ∑ i ∈ Finset.range (n + 1), i * (i + 1) * (i + 2) = n * (n + 1) * (n + 2) * (n + 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_even_squares (n : ℕ) : 3 * ∑ i ∈ Finset.range (n + 1), (2 * i) ^ 2 = 2 * n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem alternating_sum_squares (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (i : ℤ) ^ 2 = (-1) ^ n * (n : ℤ) * ((n : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    rw [pow_succ]
    ring

theorem sum_choose_mul_two_pow (n : ℕ) : ∑ k ∈ Finset.range (n + 1), 2 ^ k * n.choose k = 3 ^ n := by
  have h := add_pow (2:ℕ) 1 n
  norm_num at h
  rw [h]

theorem sum_fib_shifted (n : ℕ) : (∑ i ∈ Finset.range n, Nat.fib (i + 2)) + 2 = Nat.fib (n + 3) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h : Nat.fib (n+4) = Nat.fib (n+2) + Nat.fib (n+3) := Nat.fib_add_two
    show (∑ i ∈ Finset.range n, Nat.fib (i + 2)) + Nat.fib (n+2) + 2 = Nat.fib (n+4)
    omega

theorem fib_add_four (n : ℕ) : (Nat.fib (n + 4) : ℤ) = 3 * (Nat.fib (n + 2) : ℤ) - (Nat.fib n : ℤ) := by
  have h1 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) :=
    Nat.fib_add_two (n := n + 2)
  have h2 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) :=
    Nat.fib_add_two (n := n + 1)
  have h3 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) :=
    Nat.fib_add_two (n := n)
  have h1' : (Nat.fib (n + 4) : ℤ) = (Nat.fib (n + 2) : ℤ) + (Nat.fib (n + 3) : ℤ) := by
    exact_mod_cast h1
  have h2' : (Nat.fib (n + 3) : ℤ) = (Nat.fib (n + 1) : ℤ) + (Nat.fib (n + 2) : ℤ) := by
    exact_mod_cast h2
  have h3' : (Nat.fib (n + 2) : ℤ) = (Nat.fib n : ℤ) + (Nat.fib (n + 1) : ℤ) := by
    exact_mod_cast h3
  linarith

theorem fib_two_mul_succ (n : ℕ) : Nat.fib (2 * (n + 1)) = Nat.fib (n + 1) * (Nat.fib (n + 2) + Nat.fib n) := by
  have h : Nat.fib (n+2) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
  have h' : Nat.fib (n+1+1) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
  rw [Nat.fib_two_mul]
  congr 1
  omega

theorem tsum_geometric_one_third : ∑' n : ℕ, (1 / 3 : ℝ) ^ n = 3 / 2 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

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
  have hs : HasSum (fun n:ℕ => (1:ℝ)/(((n:ℝ)+1)*((n:ℝ)+2))) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h1 := (tendsto_const_nhds (x := (1:ℝ))).sub h0
      rw [sub_zero] at h1
      exact Filter.Tendsto.congr (fun n => (h n).symm) h1
    · intro i
      positivity
  exact hs.tsum_eq

theorem geom_sum_le_inv_one_sub (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ 1 / (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  rw [le_div_iff₀ hpos]
  rw [geom_sum_mul_neg]
  have : 0 ≤ x ^ n := pow_nonneg h0 n
  linarith

theorem sum_sq_le_cube (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih, sq_nonneg k, Nat.zero_le k]

theorem two_pow_le_two_mul_factorial (n : ℕ) : 2 ^ n ≤ 2 * Nat.factorial n := by
  cases n with
  | zero => simp
  | succ m =>
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ (k+1), pow_succ]
      have := Nat.factorial_pos (k+1)
      nlinarith

theorem sum_succ_div_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, ((i : ℝ) + 1) / 2 ^ (i + 1) = 2 - ((n : ℝ) + 2) / 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [pow_succ]
    field_simp
    ring

theorem telescoping_sum_sqrt (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (Real.sqrt ((i : ℝ) + 1) + Real.sqrt (i : ℝ)) = Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have hn : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    have ha : Real.sqrt (n:ℝ) ^ 2 = (n:ℝ) := Real.sq_sqrt hn
    have hb : Real.sqrt ((n:ℝ) + 1) ^ 2 = (n:ℝ) + 1 := Real.sq_sqrt (by linarith)
    have hbpos : 0 < Real.sqrt ((n:ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
    have hapos : 0 ≤ Real.sqrt (n:ℝ) := Real.sqrt_nonneg _
    have hne : Real.sqrt ((n:ℝ) + 1) + Real.sqrt (n:ℝ) ≠ 0 := by
      linarith
    field_simp
    nlinarith [ha, hb]

theorem telescoping_sum_factorial_inverse (n : ℕ) : ∑ i ∈ Finset.range n, ((i : ℝ) + 1) / ((Nat.factorial (i + 2) : ℕ) : ℝ) = 1 - 1 / ((Nat.factorial (n + 1) : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h2 : ((Nat.factorial (n + 2) : ℕ) : ℝ) = ((n:ℝ) + 2) * ((Nat.factorial (n + 1) : ℕ) : ℝ) := by
      rw [show n + 2 = (n + 1) + 1 from rfl, Nat.factorial_succ]
      push_cast
      ring
    have hF : (0:ℝ) < ((Nat.factorial (n + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_pos _
    rw [h2]
    have hn : (0:ℝ) < (n:ℝ) + 2 := by positivity
    field_simp
    try ring

theorem arithmetic_sequence_add_index (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (m n : ℕ) : a (m + n) = a m + a n - a 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : a (m + (n + 1)) = a (m + n) + d := by
      have := h (m + n)
      rw [← Nat.add_assoc]
      exact this
    rw [h1, h n, ih]
    ring

theorem geometric_sequence_add_index (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (m n : ℕ) : a 0 * a (m + n) = a m * a n := by
  have key : ∀ n, a n = r ^ n * a 0 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [h, ih]; ring
  rw [key (m + n), key m, key n]
  ring

theorem geometric_sequence_partial_sum (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : (r - 1) * ∑ i ∈ Finset.range n, a i = a 0 * (r ^ n - 1) := by
  have h1 : ∀ n, a n = a 0 * r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [h k, ih]
      ring
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, h1 k]
    ring

theorem telescoping_sum_three_step_products (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((3 * (i : ℝ) + 1) * (3 * (i : ℝ) + 4)) = (n : ℝ) / (3 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (3 * (n:ℝ) + 1) ≠ 0 := by positivity
    have h2 : (3 * (n:ℝ) + 4) ≠ 0 := by positivity
    have h3 : (3 * ((n:ℝ) + 1) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem fib_le_two_pow (n : ℕ) : Nat.fib n ≤ 2 ^ n := by
  have h : ∀ n : ℕ, Nat.fib n ≤ 2 ^ n ∧ Nat.fib (n+1) ≤ 2 ^ (n+1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨h2, ?_⟩
      rw [Nat.fib_add_two]
      have e1 : 2 ^ (k+1) = 2 ^ k * 2 := pow_succ 2 k
      have e2 : 2 ^ (k+1+1) = 2 ^ k * 2 * 2 := by
        rw [pow_succ, pow_succ]
      rw [e2]
      rw [e1] at h2
      omega
  exact (h n).1

theorem recurrence_add_cube_increment (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 3 * n ^ 2 + 3 * n + 1) : ∀ n, a n = n ^ 3 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h, ih]
    ring

theorem recurrence_triangular_numbers (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + n + 1) : ∀ n, 2 * a n = n * (n + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n]
    nlinarith [ih]

theorem recurrence_second_order_arithmetic (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = 2 * a (n + 1) - a n) : ∀ n, a n = a 0 + (n : ℝ) * (a 1 - a 0) := by
  have key : ∀ n : ℕ, a n = a 0 + (n : ℝ) * (a 1 - a 0) ∧ a (n+1) = a 0 + ((n+1 : ℕ) : ℝ) * (a 1 - a 0) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp
      · simp
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨?_, ?_⟩
      · push_cast at h2 ⊢
        exact h2
      · have h3 : a (n+1+1) = 2 * a (n+1) - a n := h n
        rw [h3]
        push_cast at h1 h2 ⊢
        rw [h2, h1]
        ring
  intro n
  exact (key n).1

theorem recurrence_fibonacci_general (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, a (n + 1) = a 0 * ((Nat.fib n : ℕ) : ℝ) + a 1 * ((Nat.fib (n + 1) : ℕ) : ℝ) := by
  have key : ∀ n, (a (n + 1) = a 0 * ((Nat.fib n : ℕ) : ℝ) + a 1 * ((Nat.fib (n + 1) : ℕ) : ℝ)) ∧ (a (n + 2) = a 0 * ((Nat.fib (n+1) : ℕ) : ℝ) + a 1 * ((Nat.fib (n + 2) : ℕ) : ℝ)) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp
      · have := h 0
        simp [Nat.fib_two]
        linarith
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨h2, ?_⟩
      have h3 := h (k + 1)
      have f1 : (Nat.fib (k + 2) : ℝ) = (Nat.fib k : ℝ) + (Nat.fib (k + 1) : ℝ) := by
        rw [Nat.fib_add_two]; push_cast; ring
      have f2 : (Nat.fib (k + 1 + 2) : ℝ) = (Nat.fib (k + 1) : ℝ) + (Nat.fib (k + 2) : ℝ) := by
        rw [show k + 1 + 2 = (k + 1) + 2 from rfl, Nat.fib_add_two]; push_cast; ring
      have e : k + 1 + 1 = k + 2 := rfl
      rw [e] at *
      rw [show k + 1 + 2 = k + 3 from rfl] at h3 ⊢
      rw [show k + 1 + 2 = k + 3 from rfl] at f2
      rw [h3, h2, h1, f2, f1]
      ring
  intro n
  exact (key n).1

theorem recurrence_harmonic_inverse (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n / (1 + a n)) : ∀ n, a n = 1 / ((n : ℝ) + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    have hn : (n:ℝ) + 1 ≠ 0 := by positivity
    have hn2 : (n:ℝ) + 2 ≠ 0 := by positivity
    have h1 : 1 + 1/((n:ℝ)+1) = ((n:ℝ)+2)/((n:ℝ)+1) := by
      first
        | (field_simp; ring)
        | field_simp
    rw [h1]
    push_cast
    have h3 : (n:ℝ) + 1 + 1 = (n:ℝ) + 2 := by ring
    rw [h3]
    field_simp

theorem alternating_sum_odd_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ i = 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : 2 * (k+1) + 1 = (2*k+1) + 1 + 1 := by ring
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : ((-1:ℤ))^(2*k+1) = -1 := by
      rw [pow_succ, pow_mul]; simp
    have h2 : ((-1:ℤ))^(2*k+1+1) = 1 := by
      rw [pow_succ, h1]; simp
    rw [h1, h2]; ring

theorem alternating_sum_naturals_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), (-1 : ℤ) ^ i * (i : ℤ) = -(n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    have h1 : ((-1:ℤ))^(2*n) = 1 := by
      rw [pow_mul]; simp
    have h2 : ((-1:ℤ))^(2*n+1) = -1 := by
      rw [pow_succ, h1]; ring
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih, h1, h2]
    push_cast
    ring

theorem sum_mul_choose_two_mul (n : ℕ) : 2 * ∑ k ∈ Finset.range (n + 1), k * n.choose k = n * 2 ^ n := by
  have h1 : ∑ k ∈ Finset.range (n + 1), k * n.choose k
      = ∑ k ∈ Finset.range (n + 1), (n - k) * n.choose k := by
    calc ∑ k ∈ Finset.range (n + 1), k * n.choose k
        = ∑ j ∈ Finset.range (n + 1), (n + 1 - 1 - j) * n.choose (n + 1 - 1 - j) :=
          (Finset.sum_range_reflect (fun k => k * n.choose k) (n + 1)).symm
      _ = ∑ k ∈ Finset.range (n + 1), (n - k) * n.choose k :=
          Finset.sum_congr rfl (fun k hk => by
            have hk' := Finset.mem_range.mp hk
            have e : n + 1 - 1 - k = n - k := by omega
            rw [e, Nat.choose_symm (by omega)])
  calc 2 * ∑ k ∈ Finset.range (n + 1), k * n.choose k
      = (∑ k ∈ Finset.range (n + 1), k * n.choose k) + (∑ k ∈ Finset.range (n + 1), k * n.choose k) := two_mul _
    _ = (∑ k ∈ Finset.range (n + 1), k * n.choose k) + ∑ k ∈ Finset.range (n + 1), (n - k) * n.choose k := by
          rw [← h1]
    _ = ∑ k ∈ Finset.range (n + 1), (k * n.choose k + (n - k) * n.choose k) := by
          rw [Finset.sum_add_distrib]
    _ = ∑ k ∈ Finset.range (n + 1), n * n.choose k :=
          Finset.sum_congr rfl (fun k hk => by
            have hk' := Finset.mem_range.mp hk
            rw [← add_mul]
            congr 1
            omega)
    _ = n * 2 ^ n := by
          rw [← Finset.mul_sum, Nat.sum_range_choose]

theorem sum_hexagonal_increments (n : ℕ) : (∑ i ∈ Finset.range n, (4 * i + 1)) + n = 2 * n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem geom_sum_half_lt_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i < 2 := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h n]
  have : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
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
  have h2 : Filter.Tendsto (fun n : ℕ => (1:ℝ) - 1/((n:ℝ)+1)) Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at h2
  exact h2.congr (fun n => (h n).symm)

theorem sum_succ_squares_closed_form (n : ℕ) : 6 * ∑ i ∈ Finset.range n, (i + 1) ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_Icc_cubes_nat (n : ℕ) : 4 * ∑ i ∈ Finset.Icc 1 n, i ^ 3 = n ^ 2 * (n + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

theorem sum_three_pow_geometric (n : ℕ) : 2 * ∑ i ∈ Finset.range n, 3 ^ i + 1 = 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem tsum_mul_geometric_half : ∑' n : ℕ, (n : ℝ) * (1 / 2 : ℝ) ^ n = 2 := by
  have h : ‖(1 / 2 : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]
    norm_num
  rw [tsum_coe_mul_geometric_of_norm_lt_one h]
  norm_num

theorem telescoping_sum_inv_gap_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 3)) = (n : ℝ) * (3 * (n : ℝ) + 5) / (4 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (k : ℝ) + 3 ≠ 0 := by positivity
    have h4 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
    have h5 : (k : ℝ) + 1 + 2 ≠ 0 := by positivity
    field_simp
    ring

theorem sum_range_eq_choose_two (n : ℕ) : ∑ i ∈ Finset.range n, i = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (n+1).choose 2 = n.choose 1 + n.choose 2 := Nat.choose_succ_succ n 1
    rw [Finset.sum_range_succ, ih, h, Nat.choose_one_right]
    omega

theorem fib_sq_succ_sub_sq (n : ℕ) : (Nat.fib (n + 2) : ℤ) ^ 2 - (Nat.fib (n + 1) : ℤ) ^ 2 = (Nat.fib n : ℤ) * (Nat.fib (n + 3) : ℤ) := by
  have h2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have h3 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  rw [h3, h2]
  push_cast
  ring

theorem fib_add_three_eq (n : ℕ) : Nat.fib (n + 3) = 2 * Nat.fib (n + 1) + Nat.fib n := by
  have h1 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := by
    rw [show n + 3 = (n+1) + 2 from rfl]
    exact Nat.fib_add_two
  have h2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  omega

theorem recurrence_add_square_real (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n : ℝ) ^ 2) : ∀ n, a n = ((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1) / 6 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    push_cast
    ring

theorem recurrence_double_root_three (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 3) (h : ∀ n, a (n + 2) = 6 * a (n + 1) - 9 * a n) : ∀ n, a n = (n : ℝ) * 3 ^ n := by
  have key : ∀ n, a n = (n : ℝ) * 3 ^ n ∧ a (n+1) = ((n+1 : ℕ) : ℝ) * 3 ^ (n+1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [h0]
      · simp [h1]
    | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih
      refine ⟨ih1, ?_⟩
      rw [h k, ih1, ih0]
      push_cast
      ring
  intro n
  exact (key n).1

theorem recurrence_square_iterate (a : ℕ → ℕ) (h0 : a 0 = 2) (h : ∀ n, a (n + 1) = a n ^ 2) : ∀ n, a n = 2 ^ (2 ^ n) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih, pow_succ 2 n, pow_mul]

theorem recurrence_double_plus_two_pow_mul (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 2 ^ n) : ∀ n, 2 * a n = n * 2 ^ n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, pow_succ]
    nlinarith [ih]

theorem recurrence_second_order_three_two (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 3 * a (n + 1) - 2 * a n) : ∀ n, a n = 2 ^ n - 1 := by
  have key : ∀ n, a n = 2 ^ n - 1 ∧ a (n + 1) = 2 ^ (n + 1) - 1 := by
    intro n
    induction n with
    | zero =>
      constructor
      · show a 0 = 2 ^ 0 - 1
        rw [h0]; norm_num
      · show a 1 = 2 ^ 1 - 1
        rw [h1]; norm_num
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨ih2, ?_⟩
      have := h k
      rw [show k + 1 + 1 = k + 2 by ring, this, ih1, ih2]
      ring
  intro n
  exact (key n).1

theorem recurrence_constant_sequence (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = a n) : ∀ n, a n = a 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih => rw [h k, ih]

theorem arithmetic_sequence_strictAnti (a : ℕ → ℝ) (d : ℝ) (hd : d < 0) (h : ∀ n, a (n + 1) = a n + d) : StrictAnti a := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [h n]
  linarith

theorem geometric_sequence_strictAnti (a : ℕ → ℝ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (h0 : 0 < a 0) (h : ∀ n, a (n + 1) = r * a n) : StrictAnti a := by
  have hpos : ∀ n, 0 < a n := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => rw [h n]; exact mul_pos hr0 ih
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [h n]
  have := hpos n
  nlinarith

theorem geometric_sequence_tendsto_zero (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ n, a (n + 1) = r * a n) : Filter.Tendsto a Filter.atTop (nhds 0) := by
  have h1 : ∀ n, a n = a 0 * r^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [h n, ih]
      ring
  have h2 : a = fun n => a 0 * r^n := funext h1
  rw [h2]
  simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).const_mul (a 0)

theorem arithmetic_sequence_sum_first_last (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), a i = ((n : ℝ) + 1) * (a 0 + a n) := by
  have hc : ∀ n : ℕ, a n = a 0 + (n : ℝ) * d := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [h k, ih]
      push_cast
      ring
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
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    have h3 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem prod_even_numbers_eq (n : ℕ) : ∏ i ∈ Finset.range n, (2 * i + 2) = 2 ^ n * Nat.factorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, pow_succ, Nat.factorial_succ]
    ring

theorem sum_odd_cubes (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) ^ 3 + n ^ 2 = 2 * n ^ 4 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem alternating_sum_naturals_odd_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ i * (i : ℤ) = (n : ℤ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : 2*(k+1)+1 = (2*k+1)+1+1 := by ring
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : (-1:ℤ)^(2*k+1) = -1 := by
      rw [pow_succ, pow_mul]; simp
    have h2 : (-1:ℤ)^(2*k+1+1) = 1 := by
      rw [pow_succ, h1]; norm_num
    rw [h1, h2]
    push_cast
    ring

theorem geom_sum_alternating_mul (x : ℝ) (n : ℕ) : (1 + x) * ∑ i ∈ Finset.range n, (-x) ^ i = 1 - (-x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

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
    have h1 := Nat.zero_le (n^3)
    have h2 := Nat.zero_le (n^2)
    have h3 := Nat.zero_le n
    nlinarith [h1, h2, h3, ih]

theorem two_pow_le_factorial_succ (n : ℕ) : 2 ^ n ≤ Nat.factorial (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.factorial_succ (n+1)]
    have h : 2 ≤ n+1+1 := by omega
    calc 2^n * 2 ≤ (n+1).factorial * (n+1+1) := Nat.mul_le_mul ih h
      _ = (n+1+1) * (n+1).factorial := by ring

theorem telescoping_sum_log_ratio (n : ℕ) : ∑ i ∈ Finset.range n, Real.log (((i : ℝ) + 2) / ((i : ℝ) + 1)) = Real.log ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : ((k:ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((k:ℝ) + 2) ≠ 0 := by positivity
    rw [Real.log_div h2 h1]
    push_cast
    have h3 : (k:ℝ) + 1 + 1 = (k:ℝ) + 2 := by ring
    rw [h3]
    ring

theorem sum_two_pow_succ (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ (i + 1) + 2 = 2 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ 2 (n + 1)]
    omega

theorem tsum_geometric_scaled (a r : ℝ) (hr : |r| < 1) : ∑' n : ℕ, a * r ^ n = a / (1 - r) := by
  rw [tsum_mul_left, tsum_geometric_of_abs_lt_one hr, div_eq_mul_inv]

theorem sum_Icc_inv_consecutive_product (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / ((i : ℝ) * ((i : ℝ) + 1)) = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem sum_Ico_arithmetic_progression (a n : ℕ) : 2 * ∑ i ∈ Finset.Ico a (a + n), i + n = n * (2 * a + n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show a + (k + 1) = (a + k) + 1 from rfl, Finset.sum_Ico_succ_top (by omega)]
    nlinarith [ih]

theorem geom_sum_half_shifted_finite (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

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
    show a ((m + k) + 1) = _
    rw [h, ih, pow_succ]
    ring

theorem recurrence_minus_two_step (a : ℕ → ℝ) (h0 : a 0 = 1) (h1 : a 1 = 0) (h : ∀ n, a (n + 2) = -a n) : ∀ n, a (2 * n) = (-1) ^ n ∧ a (2 * n + 1) = 0 := by
  intro n
  induction n with
  | zero =>
    simp [h0, h1]
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have e1 : 2 * (n + 1) = 2 * n + 2 := by ring
    have e2 : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by ring
    constructor
    · rw [e1, h (2 * n), ih1]
      ring
    · rw [e2, h (2 * n + 1), ih2]
      simp

theorem recurrence_alternating_sign (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = -a n) : ∀ n, a n = (-1) ^ n * a 0 := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [h k, ih, pow_succ]
    ring

theorem prod_pow_odd_exponents (x : ℝ) (n : ℕ) : ∏ i ∈ Finset.range n, x ^ (2 * i + 1) = x ^ (n ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, ← pow_add]
    congr 1
    ring

theorem two_mul_choose_two_add_self (n : ℕ) : 2 * n.choose 2 + n = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (n+1).choose 2 = n + n.choose 2 := by
      simpa using Nat.choose_succ_succ n 1
    rw [h]
    nlinarith [ih, h]

theorem tsum_geometric_neg_half : ∑' n : ℕ, (-1 / 2 : ℝ) ^ n = 2 / 3 := by
  have h : |(-1 / 2 : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> norm_num
  rw [tsum_geometric_of_abs_lt_one h]
  norm_num

theorem sum_choose_mul_pow_real (x : ℝ) (n : ℕ) : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * x ^ k = (1 + x) ^ n := by
  rw [add_comm 1 x, add_pow]
  apply Finset.sum_congr rfl
  intro k _
  simp [mul_comm]

theorem fib_add_six_eq (n : ℕ) : Nat.fib (n + 6) = 4 * Nat.fib (n + 3) + Nat.fib n := by
  have h2 : Nat.fib (n+2) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
  have h3 : Nat.fib (n+3) = Nat.fib (n+1) + Nat.fib (n+2) := Nat.fib_add_two (n := n+1)
  have h4 : Nat.fib (n+4) = Nat.fib (n+2) + Nat.fib (n+3) := Nat.fib_add_two (n := n+2)
  have h5 : Nat.fib (n+5) = Nat.fib (n+3) + Nat.fib (n+4) := Nat.fib_add_two (n := n+3)
  have h6 : Nat.fib (n+6) = Nat.fib (n+4) + Nat.fib (n+5) := Nat.fib_add_two (n := n+4)
  omega

theorem sum_even_cubes (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (2 * i) ^ 3 = 2 * n ^ 2 * (n + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem sum_fourth_power_differences (n : ℕ) : ∑ i ∈ Finset.range n, (((i : ℤ) + 1) ^ 4 - (i : ℤ) ^ 4) = (n : ℤ) ^ 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_centered_hexagonal (n : ℕ) : ∑ i ∈ Finset.range n, (3 * i * (i + 1) + 1) = n ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem le_geom_sum_of_one_le (x : ℝ) (hx : 1 ≤ x) (n : ℕ) : (n : ℝ) ≤ ∑ i ∈ Finset.range n, x ^ i := by
  have h : ∀ i : ℕ, (1:ℝ) ≤ x ^ i := by
    intro i
    induction i with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      nlinarith
  calc (n : ℝ) = ∑ i ∈ Finset.range n, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ Finset.range n, x ^ i := Finset.sum_le_sum (fun i _ => h i)

theorem sq_le_two_pow_of_four_le (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h := Nat.mul_le_mul_left n hn
    have e : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
    rw [e]
    nlinarith [h, ih, hn]

theorem recurrence_add_succ_square (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n + 1) ^ 2) : ∀ n, 6 * a n = n * (n + 1) * (2 * n + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, mul_add, ih]
    ring

theorem recurrence_add_four_mul_plus_one (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 4 * n + 1) : ∀ n, a n + n = 2 * n ^ 2 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n]
    nlinarith [ih]

theorem recurrence_double_plus_three (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * a n + 3) : ∀ n, a n + 3 = 2 ^ (n + 2) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n]
    have e : 2 ^ (n + 1 + 2) = 2 ^ (n + 2) * 2 := by ring
    rw [e]
    omega

theorem pell_recurrence_identity (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 2 * a (n + 1) + a n) : ∀ n, a (n + 1) ^ 2 - 2 * a n * a (n + 1) - a n ^ 2 = (-1) ^ n := by
  intro n
  induction n with
  | zero => simp [h0, h1]
  | succ n ih =>
    rw [h n, pow_succ]
    linear_combination (-1 : ℤ) * ih

theorem sum_three_mul_add_one (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (3 * i + 1) + n = 3 * n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem sum_range_squares_real (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 = ((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_range_cubes_real (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) ^ 3 = ((n : ℝ) * ((n : ℝ) - 1) / 2) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem geom_sum_two_pow_real (n : ℕ) : ∑ i ∈ Finset.range n, (2 : ℝ) ^ i = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem geom_sum_neg_two_int (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (-2 : ℤ) ^ i = 1 - (-2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

theorem geom_sum_double_length (x : ℝ) (n : ℕ) : ∑ i ∈ Finset.range (2 * n), x ^ i = (1 + x) * ∑ i ∈ Finset.range n, (x ^ 2) ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 2 * (n+1) = 2*n + 1 + 1 := by ring
    have hr : ∑ i ∈ Finset.range (n+1), (x ^ 2) ^ i = ∑ i ∈ Finset.range n, (x ^ 2) ^ i + (x^2)^n := Finset.sum_range_succ _ _
    have hl : ∑ i ∈ Finset.range (2*n+1+1), x ^ i = ∑ i ∈ Finset.range (2*n), x ^ i + x^(2*n) + x^(2*n+1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
    rw [h, hl, hr, ih]
    have : (x^2)^n = x^(2*n) := by rw [pow_mul]
    rw [this]
    ring

theorem sum_const_mul_range (k n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), k * i = k * n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Finset.sum_range_succ (fun i => k * i) (n + 1)
    rw [h, mul_add, ih]
    push_cast
    ring

theorem telescoping_sum_inv_squares_odd_numerator (n : ℕ) : ∑ i ∈ Finset.range n, (2 * (i : ℝ) + 3) / (((i : ℝ) + 1) ^ 2 * ((i : ℝ) + 2) ^ 2) = 1 - 1 / ((n : ℝ) + 1) ^ 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    have h3 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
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
      have := Nat.add_one_mul_choose_eq m k
      rw [this]
      ring
    rw [h3, Finset.sum_add_distrib, ← Finset.mul_sum, h2]
    simp only [Nat.choose_zero_right] at h1 ⊢
    have h4 : 2^(m+1) = 2 * 2^m := by ring
    rw [h4] at h1 ⊢
    nlinarith [h1]

theorem three_dvd_four_pow_sub_one (n : ℕ) : (3 : ℤ) ∣ 4 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨4 * k + 1, ?_⟩
    rw [pow_succ]
    linarith

theorem six_dvd_mul_succ_mul_two_mul_succ (n : ℕ) : 6 ∣ n * (n + 1) * (2 * n + 1) := by
  apply Nat.dvd_of_mod_eq_zero
  have : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases this with h | h | h | h | h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem two_pow_lt_factorial_of_four_le (n : ℕ) (hn : 4 ≤ n) : 2 ^ n < Nat.factorial n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ, pow_succ]
    have h2 : 2 * Nat.factorial n ≤ (n+1) * Nat.factorial n :=
      Nat.mul_le_mul_right (Nat.factorial n) (by omega)
    omega

theorem sum_inv_sqrt_le_two_sqrt (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / Real.sqrt ((i : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 : 0 < Real.sqrt ((k:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
    have h3 : Real.sqrt ((k:ℝ)+1)^2 = (k:ℝ)+1 := Real.sq_sqrt (by positivity)
    have h4 : Real.sqrt (k:ℝ)^2 = k := Real.sq_sqrt (by positivity)
    have key : 1 / Real.sqrt ((k:ℝ)+1) ≤ 2 * Real.sqrt ((k:ℝ)+1) - 2 * Real.sqrt (k:ℝ) := by
      rw [div_le_iff₀ h1]
      nlinarith [sq_nonneg (Real.sqrt ((k:ℝ)+1) - Real.sqrt (k:ℝ))]
    push_cast
    linarith

theorem prod_one_add_inv_add_two (n : ℕ) : ∏ i ∈ Finset.range n, (1 + 1 / ((i : ℝ) + 2)) = ((n : ℝ) + 2) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have h : ((n : ℝ) + 2) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem two_dvd_fib_three_mul (n : ℕ) : 2 ∣ Nat.fib (3 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : Nat.fib (3 * n + 3) = Nat.fib (3 * n + 1) + Nat.fib (3 * n + 2) :=
      Nat.fib_add_two (n := 3 * n + 1)
    have e2 : Nat.fib (3 * n + 2) = Nat.fib (3 * n) + Nat.fib (3 * n + 1) :=
      Nat.fib_add_two (n := 3 * n)
    have h2 : Nat.fib (3 * n + 3) = Nat.fib (3 * n) + 2 * Nat.fib (3 * n + 1) := by
      omega
    have : 3 * (n + 1) = 3 * n + 3 := by ring
    rw [this, h2]
    exact dvd_add ih (dvd_mul_right 2 _)

theorem fib_succ_le_two_mul_fib (n : ℕ) (hn : 1 ≤ n) : Nat.fib (n + 1) ≤ 2 * Nat.fib n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
  have h2 : Nat.fib m ≤ Nat.fib (m + 1) := Nat.fib_mono (Nat.le_succ m)
  show Nat.fib (m + 2) ≤ 2 * Nat.fib (m + 1)
  omega

theorem goldenRatio_pow_add_two (n : ℕ) : Real.goldenRatio ^ (n + 2) = Real.goldenRatio ^ (n + 1) + Real.goldenRatio ^ n := by
  have h : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    unfold Real.goldenRatio
    nlinarith [h5]
  calc Real.goldenRatio ^ (n + 2) = Real.goldenRatio ^ n * Real.goldenRatio ^ 2 := by ring
    _ = Real.goldenRatio ^ n * (Real.goldenRatio + 1) := by rw [h]
    _ = Real.goldenRatio ^ (n + 1) + Real.goldenRatio ^ n := by ring

theorem goldenRatio_pow_succ_eq_fib (n : ℕ) : Real.goldenRatio ^ (n + 1) = (Nat.fib (n + 1) : ℝ) * Real.goldenRatio + (Nat.fib n : ℝ) := by
  have h : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    unfold Real.goldenRatio
    linear_combination (1/4) * h5
  induction n with
  | zero => simp
  | succ k ih =>
    have e : Real.goldenRatio ^ (k+1+1) = Real.goldenRatio * Real.goldenRatio^(k+1) := by ring
    have hf : Nat.fib (k+1+1) = Nat.fib k + Nat.fib (k+1) := Nat.fib_add_two
    rw [e, ih, hf]
    push_cast
    linear_combination (Nat.fib (k+1) : ℝ) * h

theorem recurrence_double_minus_one (a : ℕ → ℝ) (h0 : a 0 = 3) (h : ∀ n, a (n + 1) = 2 * a n - 1) : ∀ n, a n = 2 ^ (n + 1) + 1 := by
  intro n
  induction n with
  | zero => rw [h0]; norm_num
  | succ k ih => rw [h k, ih]; ring

theorem recurrence_second_order_three_neg_two (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 5) (h : ∀ n, a (n + 2) = a (n + 1) + 6 * a n) : ∀ n, a n = 3 ^ n - (-2) ^ n := by
  have key : ∀ n, a n = 3 ^ n - (-2) ^ n ∧ a (n+1) = 3 ^ (n+1) - (-2) ^ (n+1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [h0]
      · norm_num [h1]
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨ih2, ?_⟩
      rw [h k, ih1, ih2]
      ring
  intro n
  exact (key n).1

theorem recurrence_second_order_three_neg_one (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 4) (h : ∀ n, a (n + 2) = 2 * a (n + 1) + 3 * a n) : ∀ n, a n = 3 ^ n - (-1) ^ n := by
  have key : ∀ n, a n = 3 ^ n - (-1) ^ n ∧ a (n+1) = 3 ^ (n+1) - (-1) ^ (n+1) := by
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
  intro n
  exact (key n).1

theorem recurrence_second_order_three_one (a : ℕ → ℝ) (h0 : a 0 = 2) (h1 : a 1 = 4) (h : ∀ n, a (n + 2) = 4 * a (n + 1) - 3 * a n) : ∀ n, a n = 3 ^ n + 1 := by
  have key : ∀ n, a n = 3 ^ n + 1 ∧ a (n + 1) = 3 ^ (n + 1) + 1 := by
    intro n
    induction n with
    | zero =>
      constructor
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    | succ k ih =>
      obtain ⟨h2, h3⟩ := ih
      refine ⟨h3, ?_⟩
      rw [h k, h2, h3]
      ring
  intro n
  exact (key n).1

theorem recurrence_add_succ_mul_factorial (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n + 1) * Nat.factorial (n + 1)) : ∀ n, a n + 1 = Nat.factorial (n + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, Nat.factorial_succ (n+1)]
    have : a n + (n + 1) * Nat.factorial (n + 1) + 1 = (a n + 1) + (n + 1) * Nat.factorial (n + 1) := by ring
    rw [this, ih]
    ring

theorem recurrence_double_plus_index (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * a n + n) : ∀ n, a n + n + 1 = 2 ^ (n + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, pow_succ]
    omega

theorem recurrence_add_cube_real (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n : ℝ) ^ 3) : ∀ n, a n = ((n : ℝ) * ((n : ℝ) - 1) / 2) ^ 2 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    push_cast
    ring

theorem recurrence_triple_plus_two_pow (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 3 * a n + 2 ^ n) : ∀ n, a n + 2 ^ n = 3 ^ n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h]
    simp only [pow_succ]
    omega

theorem recurrence_add_neg_one_pow (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (-1) ^ n) : ∀ n, a n = (1 - (-1) ^ n) / 2 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih, pow_succ]
    ring

theorem recurrence_sum_of_previous (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = ∑ i ∈ Finset.range (n + 1), a i) : ∀ n, a (n + 1) = 2 ^ n := by
  intro n
  induction n with
  | zero =>
    have h1 := h 0
    simp [h0] at h1
    simp [h1]
  | succ n ih =>
    rw [h (n+1), Finset.sum_range_succ, ← h n, ih]
    ring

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

theorem recurrence_ratio_linear (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n * ((n : ℝ) + 2) / ((n : ℝ) + 1)) : ∀ n, a n = (n : ℝ) + 1 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have hn : (n:ℝ) + 1 ≠ 0 := by positivity
    rw [h n, ih, mul_div_cancel_left₀ _ hn]
    push_cast
    ring

theorem recurrence_harmonic_two (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * a n / (2 + a n)) : ∀ n, a n = 2 / ((n : ℝ) + 2) := by
  intro n
  induction n with
  | zero =>
    rw [h0]; norm_num
  | succ n ih =>
    rw [h n, ih]
    push_cast
    have hn : (n:ℝ) + 2 ≠ 0 := by positivity
    have hn3 : (n:ℝ) + 1 + 2 ≠ 0 := by positivity
    have hn4 : (2:ℝ) * n + 6 ≠ 0 := by positivity
    have h2 : (2:ℝ) + 2 / ((n:ℝ) + 2) = (2 * n + 6) / (n + 2) := by
      field_simp
      ring
    rw [h2]
    field_simp
    try ring

theorem recurrence_three_minus_prev_eq_fib_even (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 3 * a (n + 1) - a n) : ∀ n, a n = (Nat.fib (2 * n) : ℤ) := by
  have key : ∀ n, a n = (Nat.fib (2 * n) : ℤ) ∧ a (n+1) = (Nat.fib (2 * (n+1)) : ℤ) := by
    intro n
    induction n with
    | zero => 
      refine ⟨?_, ?_⟩
      · simp [h0]
      · norm_num [h1, Nat.fib_two]
    | succ n ih =>
      obtain ⟨h1', h2'⟩ := ih
      refine ⟨h2', ?_⟩
      have e2 : 2*(n+1) = 2*n+2 := by ring
      have e3 : 2*(n+1+1) = 2*n+4 := by ring
      rw [h, h2', h1', e2, e3]
      have f1 : Nat.fib (2*n+4) = Nat.fib (2*n+2) + Nat.fib (2*n+3) := by
        rw [show 2*n+4 = (2*n+2)+2 from rfl]
        exact Nat.fib_add_two
      have f2 : Nat.fib (2*n+3) = Nat.fib (2*n+1) + Nat.fib (2*n+2) := by
        rw [show 2*n+3 = (2*n+1)+2 from rfl]
        exact Nat.fib_add_two
      have f3 : Nat.fib (2*n+2) = Nat.fib (2*n) + Nat.fib (2*n+1) := by
        exact Nat.fib_add_two
      have g1 : (Nat.fib (2*n+4) : ℤ) = (Nat.fib (2*n+2) : ℤ) + (Nat.fib (2*n+3) : ℤ) := by
        exact_mod_cast f1
      have g2 : (Nat.fib (2*n+3) : ℤ) = (Nat.fib (2*n+1) : ℤ) + (Nat.fib (2*n+2) : ℤ) := by
        exact_mod_cast f2
      have g3 : (Nat.fib (2*n+2) : ℤ) = (Nat.fib (2*n) : ℤ) + (Nat.fib (2*n+1) : ℤ) := by
        exact_mod_cast f3
      linarith
  intro n
  exact (key n).1

theorem arithmetic_sequence_reflect (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n i : ℕ) (hi : i ≤ n) : a i + a (n - i) = a 0 + a n := by
  have key : ∀ k : ℕ, a k = a 0 + k * d := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [h k, ih]
      push_cast
      ring
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  have hj : i + j - i = j := by omega
  rw [hj, key i, key j, key (i + j)]
  push_cast
  ring

theorem geometric_sequence_prod_sq (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : (∏ i ∈ Finset.range (n + 1), a i) ^ 2 = a 0 ^ (2 * (n + 1)) * r ^ (n * (n + 1)) := by
  have ha : ∀ n, a n = a 0 * r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [h, ih]; ring
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_pow, ih, ha (k+1)]
    ring

theorem tsum_mul_geometric_one_third : ∑' n : ℕ, (n : ℝ) * (1 / 3 : ℝ) ^ n = 3 / 4 := by
  have h : ‖(1/3:ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]
    norm_num
  rw [tsum_coe_mul_geometric_of_norm_lt_one h]
  norm_num

theorem tendsto_partial_sums_geometric_one_third : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 / 3 : ℝ) ^ i) Filter.atTop (nhds (3 / 2)) := by
  have h : HasSum (fun n : ℕ => (1/3 : ℝ)^n) (1 - 1/3 : ℝ)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have e : (1 - 1/3 : ℝ)⁻¹ = 3/2 := by norm_num
  rw [e] at h
  exact h.tendsto_sum_nat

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
  have h2 : Filter.Tendsto (fun n : ℕ => 1/((n:ℝ)+2)) Filter.atTop (nhds 0) := by
    have := (Filter.tendsto_add_atTop_iff_nat 1).mpr h1
    refine this.congr (fun n => ?_)
    push_cast
    ring_nf
  have t := (tendsto_const_nhds (x := (3/4:ℝ))).sub ((h1.add h2).const_mul (1/2:ℝ))
  rw [show (3/4:ℝ) - 1/2*(0+0) = 3/4 by norm_num] at t
  have hs : HasSum (fun n : ℕ => (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 3))) (3/4) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity) _).mpr ?_
    exact t.congr (fun n => (h n).symm)
  exact hs.tsum_eq

theorem sum_Icc_odd_numbers_real (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (2 * (i : ℝ) - 1) = (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

theorem sum_inv_factorial_le_three (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((Nat.factorial i : ℕ) : ℝ) ≤ 3 := by
  have h2 : ∀ n : ℕ, 2 ^ n ≤ Nat.factorial (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.factorial_succ (k + 1)]
      nlinarith [ih, Nat.zero_le (k * Nat.factorial (k + 1))]
  have key : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), (1 : ℝ) / ((Nat.factorial i : ℕ) : ℝ) ≤ 3 - 2 / 2 ^ n := by
    intro n
    induction n with
    | zero => norm_num [Finset.sum_range_one]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have h3 : (1 : ℝ) / ((Nat.factorial (k + 1) : ℕ) : ℝ) ≤ 1 / 2 ^ k := by
        apply one_div_le_one_div_of_le
        · positivity
        · exact_mod_cast h2 k
      have e1 : (2 : ℝ) / 2 ^ k = 2 * (1 / 2 ^ k) := by
        rw [div_eq_mul_one_div]
      have e2 : (2 : ℝ) / 2 ^ (k + 1) = 1 / 2 ^ k := by
        rw [pow_succ]
        field_simp
      rw [e2]
      rw [e1] at ih
      linarith
  cases n with
  | zero => simp
  | succ m =>
    have := key m
    have hp : (0 : ℝ) ≤ 2 / 2 ^ m := by positivity
    linarith

theorem arithmetic_sequence_sq_difference (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : a (n + 1) ^ 2 - a n ^ 2 = d * (a n + a (n + 1)) := by
  rw [h n]
  ring

theorem arithmetic_sequence_outer_inner_sum (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : a n + a (n + 3) = a (n + 1) + a (n + 2) := by
  have h1 : a (n+1) = a n + d := h n
  have h2 : a (n+2) = a (n+1) + d := h (n+1)
  have h3 : a (n+3) = a (n+2) + d := h (n+2)
  linarith

theorem geometric_sequence_outer_inner_product (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : a n * a (n + 3) = a (n + 1) * a (n + 2) := by
  have h1 : a (n+1) = r * a n := h n
  have h2 : a (n+2) = r * a (n+1) := h (n+1)
  have h3 : a (n+3) = r * a (n+2) := h (n+2)
  rw [h3, h2, h1]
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
    rw [Finset.sum_range_succ, ih]
    have h1 : a n ^ 2 = a 0 ^ 2 * (r ^ n) ^ 2 := by
      rw [ha n]; ring
    rw [h1]
    have h2 : r ^ (2 * (n + 1)) = (r ^ n) ^ 2 * r ^ 2 := by ring
    have h3 : r ^ (2 * n) = (r ^ n) ^ 2 := by ring
    rw [h2, h3]
    ring

theorem sum_Icc_squares_nat (n : ℕ) : 6 * ∑ i ∈ Finset.Icc 1 n, i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

theorem sum_mul_pow_closed_form (x : ℝ) (n : ℕ) : (x - 1) ^ 2 * ∑ i ∈ Finset.range n, (i : ℝ) * x ^ i = ((n : ℝ) - 1) * x ^ (n + 1) - (n : ℝ) * x ^ n + x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem sum_sq_mul_two_pow_int (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℤ) ^ 2 * 2 ^ i = 2 ^ n * ((n : ℤ) ^ 2 - 4 * (n : ℤ) + 6) - 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sin_two_pow_mul_eq_prod_cos (x : ℝ) (n : ℕ) : Real.sin (2 ^ n * x) = 2 ^ n * Real.sin x * ∏ i ∈ Finset.range n, Real.cos (2 ^ i * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (2:ℝ)^(n+1) * x = 2 * (2^n * x) := by ring
    rw [h, Real.sin_two_mul, ih, Finset.prod_range_succ]
    ring

theorem sum_choose_mul_neg_two_pow (n : ℕ) : ∑ k ∈ Finset.range (n + 1), (-2 : ℤ) ^ k * (n.choose k : ℤ) = (-1) ^ n := by
  have h := add_pow (-2 : ℤ) 1 n
  simp only [one_pow, mul_one] at h
  have h2 : (-2 + 1 : ℤ) = -1 := by norm_num
  rw [h2] at h
  exact h.symm

theorem sum_Icc_geometric_mul_sub_one (x : ℝ) (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, x ^ i * (x - 1) = x ^ (n + 1) - x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    ring

theorem sum_triangular_numbers_closed_form (n : ℕ) : 6 * ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1), j = n * (n + 1) * (n + 2) := by
  have helper : ∀ i : ℕ, 2 * ∑ j ∈ Finset.range (i + 1), j = i * (i + 1) := by
    intro i
    induction i with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h := helper (n + 1)
    nlinarith [h]

theorem geom_sum_nat_general (k n : ℕ) : (∑ i ∈ Finset.range n, (k + 1) ^ i) * k + 1 = (k + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith [ih]

theorem alternating_geom_sum_int (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (-1 : ℤ) ^ i = 1 - (-1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

theorem sum_quartic_consecutive_products (n : ℕ) : 5 * ∑ i ∈ Finset.range (n + 1), i * (i + 1) * (i + 2) * (i + 3) = n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem fib_four_mul_dvd (n : ℕ) : 3 ∣ Nat.fib (4 * n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : Nat.fib (4*k+4) = Nat.fib (4*k+2) + Nat.fib (4*k+3) :=
      Nat.fib_add_two (n := 4*k+2)
    have h2 : Nat.fib (4*k+3) = Nat.fib (4*k+1) + Nat.fib (4*k+2) :=
      Nat.fib_add_two (n := 4*k+1)
    have h3 : Nat.fib (4*k+2) = Nat.fib (4*k) + Nat.fib (4*k+1) :=
      Nat.fib_add_two (n := 4*k)
    have h : 4*(k+1) = 4*k+4 := by ring
    rw [h]
    omega

theorem fib_sq_add_two_eq (n : ℕ) : Nat.fib (n + 2) ^ 2 = Nat.fib n ^ 2 + Nat.fib (2 * n + 2) := by
  have h1 : Nat.fib (2 * n + 2) = Nat.fib (n + 1) * Nat.fib n + Nat.fib (n + 2) * Nat.fib (n + 1) := by
    have h := Nat.fib_add (n + 1) n
    rw [show n + 1 + n + 1 = 2 * n + 2 by ring] at h
    exact h
  have h3 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  rw [h1, h3]
  ring

theorem sum_sq_cauchy_schwarz (n : ℕ) : (∑ i ∈ Finset.range n, (i : ℝ)) ^ 2 ≤ (n : ℝ) * ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 := by
  first
  | (have h := sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := fun i : ℕ => (i:ℝ))
     simpa using h)
  | (have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1:ℝ)) (fun i : ℕ => (i:ℝ))
     simpa using h)

theorem sum_inv_factorial_telescoping (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) / ((Nat.factorial (i + 1) : ℕ) : ℝ) = 1 - 1 / ((Nat.factorial n : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : (n.factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((n:ℝ) + 1) ≠ 0 := by positivity
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

theorem telescoping_sum_two_pow_ratio (n : ℕ) : ∑ i ∈ Finset.range n, (2 : ℝ) ^ i / ((1 + 2 ^ i) * (1 + 2 ^ (i + 1))) = 1 / 2 - 1 / (1 + 2 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hx : (0 : ℝ) < 2 ^ n := by positivity
    have h1 : (1 + (2:ℝ) ^ n) ≠ 0 := by positivity
    have h2 : (1 + (2:ℝ) ^ (n+1)) ≠ 0 := by positivity
    field_simp
    ring

theorem prod_one_add_two_div_succ (n : ℕ) : ∏ i ∈ Finset.range n, (1 + 2 / ((i : ℝ) + 1)) = ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have h : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem sum_log_succ_eq_log_factorial (n : ℕ) : ∑ i ∈ Finset.range n, Real.log ((i : ℝ) + 1) = Real.log ((Nat.factorial n : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ((n:ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((Nat.factorial n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ]
    push_cast
    rw [Real.log_mul h1 h2]
    ring

theorem tendsto_div_succ : Filter.Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 1) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h3 : Filter.Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub h
  rw [sub_zero] at h3
  refine h3.congr (fun n => ?_)
  have this : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [eq_div_iff this, sub_mul, one_div, inv_mul_cancel₀ this]
  ring

theorem tendsto_partial_sums_geometric (r : ℝ) (hr : |r| < 1) : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, r ^ i) Filter.atTop (nhds (1 / (1 - r))) := by
  rw [one_div]
  exact (hasSum_geometric_of_abs_lt_one hr).tendsto_sum_nat

theorem arithmetic_sequence_sum_index_swap (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (m n p q : ℕ) (hmn : m + n = p + q) : a m + a n = a p + a q := by
  have hform : ∀ n : ℕ, a n = a 0 + (n : ℝ) * d := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [h k, ih]
      push_cast
      ring
  have hc : (m:ℝ) + n = p + q := by exact_mod_cast hmn
  rw [hform m, hform n, hform p, hform q]
  linear_combination d * hc

theorem geometric_sequence_prod_index_swap (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (m n p q : ℕ) (hmn : m + n = p + q) : a m * a n = a p * a q := by
  have hk : ∀ k, a k = a 0 * r ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [h, ih]; ring
  rw [hk m, hk n, hk p, hk q]
  calc a 0 * r ^ m * (a 0 * r ^ n) = a 0 * a 0 * r ^ (m + n) := by ring
    _ = a 0 * a 0 * r ^ (p + q) := by rw [hmn]
    _ = a 0 * r ^ p * (a 0 * r ^ q) := by ring

theorem arithmetic_sequence_sum_odd_length (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : ∑ i ∈ Finset.range (2 * n + 1), a i = (2 * (n : ℝ) + 1) * a n := by
  have ha : ∀ i : ℕ, a i = a 0 + (i : ℝ) * d := by
    intro i
    induction i with
    | zero => simp
    | succ k ih =>
      rw [h, ih]
      push_cast
      ring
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
      rw [h n, ih]
      push_cast
      ring
  have h2 : a = fun n : ℕ => a 0 + (n : ℝ) * d := funext h1
  rw [h2]
  have h3 : Filter.Tendsto (fun n : ℕ => (n : ℝ) * d) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_const hd tendsto_natCast_atTop_atTop
  exact Filter.tendsto_atTop_add_const_left _ _ h3

theorem geometric_sequence_tendsto_atTop (a : ℕ → ℝ) (r : ℝ) (hr : 1 < r) (h0 : 0 < a 0) (h : ∀ n, a (n + 1) = r * a n) : Filter.Tendsto a Filter.atTop Filter.atTop := by
  have h1 : ∀ n, a n = a 0 * r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [h n, ih]
      ring
  have h2 : a = fun n => a 0 * r ^ n := funext h1
  rw [h2]
  exact Filter.Tendsto.const_mul_atTop h0 (tendsto_pow_atTop_atTop_of_one_lt hr)

theorem arithmetic_sequence_injective (a : ℕ → ℝ) (d : ℝ) (hd : d ≠ 0) (h : ∀ n, a (n + 1) = a n + d) : Function.Injective a := by
  have h1 : ∀ n : ℕ, a n = a 0 + n * d := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [h k, ih]
      push_cast
      ring
  intro m n hmn
  rw [h1 m, h1 n] at hmn
  have h2 : (m : ℝ) * d = n * d := by linarith
  have h3 : (m : ℝ) = n := mul_right_cancel₀ hd h2
  exact_mod_cast h3

theorem recurrence_half_average (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = (a n + 1) / 2) : ∀ n, a n = 1 - (1 / 2 : ℝ) ^ n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    ring

theorem recurrence_three_pow_add (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 3 ^ n) : ∀ n, 2 * a n + 1 = 3 ^ n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, pow_succ]
    linarith

theorem recurrence_double_plus_three_pow (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 3 ^ n) : ∀ n, a n + 2 ^ n = 3 ^ n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n]
    simp only [pow_succ]
    omega

theorem recurrence_continued_fraction_two (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 1 / (2 - a n)) : ∀ n, a n = (n : ℝ) / ((n : ℝ) + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih]
    push_cast
    have hx0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    have h1 : (n:ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n:ℝ) + 2 ≠ 0 := by positivity
    have hx : 2 - (n:ℝ) / ((n:ℝ) + 1) = ((n:ℝ) + 2) / ((n:ℝ) + 1) := by
      field_simp
      ring
    rw [hx, one_div_div]
    have : (n:ℝ) + 1 + 1 = (n:ℝ) + 2 := by ring
    rw [this]

theorem recurrence_third_order_square (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h2 : a 2 = 4) (h : ∀ n, a (n + 3) = 3 * a (n + 2) - 3 * a (n + 1) + a n) : ∀ n, a n = (n : ℝ) ^ 2 := by
  have key : ∀ n, a n = (n : ℝ) ^ 2 ∧ a (n+1) = ((n:ℝ)+1) ^ 2 ∧ a (n+2) = ((n:ℝ)+2) ^ 2 := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · simp [h0]
      · simp [h1]
      · simp [h2]; norm_num
    | succ k ih =>
      obtain ⟨e0, e1, e2⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · rw [e1]; push_cast; ring
      · rw [show k + 1 + 1 = k + 2 from rfl, e2]; push_cast; ring
      · rw [show k + 1 + 2 = k + 3 from rfl, h k, e0, e1, e2]; push_cast; ring
  intro n
  exact (key n).1

theorem recurrence_second_order_four_two (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 2) (h : ∀ n, a (n + 2) = 6 * a (n + 1) - 8 * a n) : ∀ n, a n = 4 ^ n - 2 ^ n := by
  have key : ∀ n, a n = 4 ^ n - 2 ^ n ∧ a (n+1) = 4 ^ (n+1) - 2 ^ (n+1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [h0]
      · norm_num [h1]
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨ih2, ?_⟩
      rw [h k, ih1, ih2]
      ring
  intro n
  exact (key n).1

theorem recurrence_period_two (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = a n) : ∀ n, a (2 * n) = a 0 ∧ a (2 * n + 1) = a 1 := by
  intro n
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have e1 : 2 * (n+1) = 2 * n + 2 := by ring
    have e2 : 2 * (n+1) + 1 = (2 * n + 1) + 2 := by ring
    refine ⟨?_, ?_⟩
    · rw [e1, h]; exact ih.1
    · rw [e2, h]; exact ih.2

theorem recurrence_add_consecutive_products (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n + 1) * (n + 2)) : ∀ n, 3 * a n = n * (n + 1) * (n + 2) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n]
    nlinarith [ih]

theorem recurrence_double_plus_one_shift (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * a n + 1) : ∀ n, a n = 2 ^ (n + 1) - 1 := by
  intro n
  induction n with
  | zero => rw [h0]; norm_num
  | succ n ih =>
    rw [h n, ih]
    ring

theorem recurrence_add_odd_shift (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n + 2 * n + 3) : ∀ n, a n = (n + 1) ^ 2 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    ring

theorem recurrence_fibonacci_shift (a : ℕ → ℕ) (h0 : a 0 = 1) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, a n = Nat.fib (n + 1) := by
  have key : ∀ n, a n = Nat.fib (n + 1) ∧ a (n + 1) = Nat.fib (n + 2) := by
    intro n
    induction n with
    | zero => simp [h0, h1]
    | succ k ih =>
      obtain ⟨h1', h2'⟩ := ih
      refine ⟨h2', ?_⟩
      have e := h k
      have f : Nat.fib (k + 1 + 2) = Nat.fib (k + 1) + Nat.fib (k + 1 + 1) :=
        Nat.fib_add_two
      have g : k + 1 + 1 = k + 2 := rfl
      rw [g] at f
      rw [e, h1', h2', f]
      omega
  intro n
  exact (key n).1

theorem sum_odd_consecutive_products (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * i + 1) * (2 * i + 3) + n = 4 * n ^ 3 + 6 * n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem sum_mul_three_pow_int (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i : ℤ) * 3 ^ i = (2 * (n : ℤ) - 3) * 3 ^ n + 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem sum_range_double_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), i + n = 2 * n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ]
    nlinarith [ih]

theorem sum_range_even_odd_split (f : ℕ → ℝ) (n : ℕ) : ∑ i ∈ Finset.range (2 * n), f i = ∑ i ∈ Finset.range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    rw [h]
    simp only [Finset.sum_range_succ]
    rw [ih]
    ring

theorem geom_sum_le_card (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ (n : ℝ) := by
  have h : ∑ i ∈ Finset.range n, x ^ i ≤ ∑ i ∈ Finset.range n, (1:ℝ) :=
    Finset.sum_le_sum (fun i _ => pow_le_one₀ h0 h1)
  simpa using h

theorem cube_as_triangular_square_difference (n : ℕ) : (n + 1) ^ 2 * (n + 2) ^ 2 = n ^ 2 * (n + 1) ^ 2 + 4 * (n + 1) ^ 3 := by
  ring

theorem geom_sum_one_quarter (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 4 : ℝ) ^ i = 4 / 3 - 4 / 3 * (1 / 4 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem prod_succ_div_add_two (n : ℕ) : ∏ i ∈ Finset.range n, (((i : ℝ) + 1) / ((i : ℝ) + 2)) = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have h1 : ((n:ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((n:ℝ) + 2) ≠ 0 := by positivity
    push_cast
    have h : (n:ℝ) + 1 + 1 = (n:ℝ) + 2 := by ring
    rw [h]
    field_simp
    try ring

theorem prod_one_sub_two_div_add_three (n : ℕ) : ∏ i ∈ Finset.range n, (1 - 2 / ((i : ℝ) + 3)) = 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    have h : (n:ℝ)+1+1 = n+2 := by ring
    have h' : (n:ℝ)+1+2 = n+3 := by ring
    have h1 : (n:ℝ)+1 ≠ 0 := by positivity
    have h2 : (n:ℝ)+2 ≠ 0 := by positivity
    have h3 : (n:ℝ)+3 ≠ 0 := by positivity
    rw [h, h']
    field_simp
    ring

theorem sum_fib_alternating_shift (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (Nat.fib (i + 1) : ℤ) = (-1) ^ n * (Nat.fib n : ℤ) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : Nat.fib (n + 1 + 1) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    rw [Finset.sum_range_succ, ih, h]
    push_cast
    ring

theorem arithmetic_sequence_difference_shift (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (m n k : ℕ) : a (m + k) - a m = a (n + k) - a n := by
  have key : ∀ n k : ℕ, a (n + k) = a n + (k:ℝ) * d := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, h, ih]
      push_cast
      ring
  rw [key m k, key n k]
  ring

theorem geometric_sequence_shift_cross (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (m n k : ℕ) : a (m + k) * a n = a (n + k) * a m := by
  have key : ∀ j i, a (i + j) = r^j * a i := by
    intro j
    induction j with
    | zero => intro i; simp
    | succ j ih =>
      intro i
      show a ((i + j) + 1) = _
      rw [h, ih]
      ring
  rw [key k m, key k n]
  ring

theorem geometric_sequence_partial_sum_div (a : ℕ → ℝ) (r : ℝ) (hr : r ≠ 1) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : ∑ i ∈ Finset.range n, a i = a 0 * (r ^ n - 1) / (r - 1) := by
  have ha : ∀ i, a i = a 0 * r ^ i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [h, ih, pow_succ]
      ring
  rw [Finset.sum_congr rfl (fun i _ => ha i), ← Finset.mul_sum, geom_sum_eq hr n]
  rw [mul_div_assoc]

theorem arithmetic_sequence_tendsto_atBot (a : ℕ → ℝ) (d : ℝ) (hd : d < 0) (h : ∀ n, a (n + 1) = a n + d) : Filter.Tendsto a Filter.atTop Filter.atBot := by
  have hform : ∀ n : ℕ, a n = a 0 + n * d := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [h k, ih]
      push_cast
      ring
  rw [Filter.tendsto_atBot]
  intro b
  obtain ⟨N, hN⟩ := exists_nat_gt ((a 0 - b) / (-d))
  have hd' : 0 < -d := by linarith
  have h1 : a 0 - b < N * (-d) := by
    rwa [div_lt_iff₀ hd'] at hN
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  rw [hform n]
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

theorem recurrence_mul_succ_factorial (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = (n + 2) * a n) : ∀ n, a n = Nat.factorial (n + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih, Nat.factorial_succ (n + 1)]

theorem recurrence_product_decay (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n * ((n : ℝ) + 1) / ((n : ℝ) + 2)) : ∀ n, a n = 1 / ((n : ℝ) + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    push_cast
    have h1 : (n:ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n:ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n:ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp <;> ring

theorem recurrence_second_order_two_roots (r s : ℝ) (a : ℕ → ℝ) (h0 : a 0 = 1) (h1 : a 1 = r + s) (h : ∀ n, a (n + 2) = (r + s) * a (n + 1) - r * s * a n) : ∀ n, a n * (r - s) = r ^ (n + 1) - s ^ (n + 1) := by
  have main : ∀ n, a n * (r - s) = r ^ (n + 1) - s ^ (n + 1) ∧ a (n+1) * (r - s) = r ^ (n + 2) - s ^ (n + 2) := by
    intro n
    induction n with
    | zero =>
      constructor
      · rw [h0]; ring
      · rw [h1]; ring
    | succ n ih =>
      obtain ⟨h1', h2⟩ := ih
      refine ⟨h2, ?_⟩
      have key : a (n+1+1) * (r - s) = (r+s)*(a (n+1)*(r-s)) - r*s*(a n*(r-s)) := by
        rw [h n]; ring
      rw [key, h2, h1']
      ring
  intro n
  exact (main n).1

theorem recurrence_add_geometric_real (r : ℝ) (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + r ^ n) : ∀ n, (r - 1) * a n = r ^ n - 1 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n]
    have : (r-1) * (a n + r^n) = (r-1) * a n + (r-1) * r^n := by ring
    rw [this, ih]
    ring

theorem recurrence_step_two_geometric (a : ℕ → ℝ) (h0 : a 0 = 1) (h1 : a 1 = 2) (h : ∀ n, a (n + 2) = 4 * a n) : ∀ n, a n = 2 ^ n := by
  have key : ∀ n, a n = 2 ^ n ∧ a (n + 1) = 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [h0]
      · simp [h1]
    | succ n ih =>
      obtain ⟨h₁, h₂⟩ := ih
      refine ⟨h₂, ?_⟩
      rw [show n + 1 + 1 = n + 2 from rfl, h n, h₁]
      ring
  intro n
  exact (key n).1

theorem recurrence_triple_minus_two (a : ℕ → ℝ) (h0 : a 0 = 3) (h : ∀ n, a (n + 1) = 3 * a n - 2) : ∀ n, a n = 2 * 3 ^ n + 1 := by
  intro n
  induction n with
  | zero => rw [h0]; norm_num
  | succ k ih =>
    rw [h k, ih]
    ring

theorem sum_range_two_mul_add_two (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 2) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem sum_range_mul_succ_cube (n : ℕ) : (3 * ∑ i ∈ Finset.range n, i * (i + 1)) + n = n ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem geom_sum_neg_half (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (-1 / 2 : ℝ) ^ i = 2 - 2 * (-1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

theorem geom_sum_three_real (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (3 : ℝ) ^ i = 3 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

theorem tsum_geometric_one_quarter : ∑' n : ℕ, (1 / 4 : ℝ) ^ n = 4 / 3 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem tsum_geometric_succ_general (x : ℝ) (hx : |x| < 1) : ∑' n : ℕ, x ^ (n + 1) = x / (1 - x) := by
  have h : ∀ n : ℕ, x ^ (n + 1) = x ^ n * x := fun n => pow_succ x n
  simp_rw [h]
  rw [tsum_mul_right, tsum_geometric_of_abs_lt_one hx, div_eq_inv_mul]

theorem recurrence_add_two_mul_succ (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 2 * n + 2) : ∀ n, a n = n * (n + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, ih]
    ring

theorem recurrence_triple_plus_two_nat (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 3 * a n + 2) : ∀ n, a n + 1 = 2 * 3 ^ n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, pow_succ]
    generalize 3 ^ n = t at *
    omega

theorem recurrence_add_two_pow_succ (a : ℕ → ℕ) (h0 : a 0 = 2) (h : ∀ n, a (n + 1) = a n + 2 ^ (n + 1)) : ∀ n, a n = 2 ^ (n + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    have h2 : (2:ℕ)^(n+1+1) = 2^(n+1)*2 := pow_succ _ _
    omega

theorem recurrence_second_order_one_two (a : ℕ → ℝ) (h0 : a 0 = 1) (h1 : a 1 = 2) (h : ∀ n, a (n + 2) = a (n + 1) + 2 * a n) : ∀ n, a n = 2 ^ n := by
  have key : ∀ n, a n = 2 ^ n ∧ a (n + 1) = 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp [h0, h1]
    | succ k ih =>
      obtain ⟨h2, h3⟩ := ih
      refine ⟨h3, ?_⟩
      rw [h k, h3, h2]
      have e1 : (2:ℝ) ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
      have e2 : (2:ℝ) ^ (k + 1 + 1) = 2 ^ k * 2 * 2 := by
        rw [pow_succ, pow_succ]
      rw [e2, e1]
      ring
  intro n
  exact (key n).1

theorem recurrence_period_six (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = a (n + 1) - a n) : ∀ n, a (n + 6) = a n := by
  intro n
  have e1 : a (n+2) = a (n+1) - a n := h n
  have e2 : a (n+3) = a (n+2) - a (n+1) := h (n+1)
  have e3 : a (n+4) = a (n+3) - a (n+2) := h (n+2)
  have e4 : a (n+5) = a (n+4) - a (n+3) := h (n+3)
  have e5 : a (n+6) = a (n+5) - a (n+4) := h (n+4)
  linarith

theorem prod_fermat_numbers (n : ℕ) : (∏ i ∈ Finset.range n, (2 ^ (2 ^ i) + 1)) + 2 = 2 ^ (2 ^ n) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, pow_succ 2 n, pow_mul]
    generalize (∏ i ∈ Finset.range n, (2 ^ (2 ^ i) + 1)) = P at *
    generalize 2 ^ (2 ^ n) = x at *
    have hP : x = P + 1 := by omega
    subst hP
    ring

theorem sum_idx_div_two_pow_succ (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) / 2 ^ (i + 1) = 1 - ((n : ℝ) + 1) / 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [pow_succ]
    field_simp <;> ring

theorem arithmetic_sequence_sum_even_length (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : ∑ i ∈ Finset.range (2 * n + 2), a i = ((n : ℝ) + 1) * (a n + a (n + 1)) := by
  have hc : ∀ i : ℕ, a i = a 0 + (i : ℝ) * d := by
    intro i
    induction i with
    | zero => simp
    | succ k ih =>
      rw [h k, ih]
      push_cast
      ring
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
    have h1 : (-1:ℝ)^(2*n) = 1 := by
      rw [pow_mul]; norm_num
    have h2 : (-1:ℝ)^(2*n+1) = -1 := by
      rw [pow_succ, h1]; norm_num
    rw [show 2*(n+1) = 2*n+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, h1, h2, h (2*n)]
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
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]
    ring

theorem geometric_sequence_sum_shift (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : ∑ i ∈ Finset.range n, a (i + 1) = r * ∑ i ∈ Finset.range n, a i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => h i)

theorem geometric_sequence_nonneg (a : ℕ → ℝ) (r : ℝ) (hr : 0 ≤ r) (h0 : 0 ≤ a 0) (h : ∀ n, a (n + 1) = r * a n) : ∀ n, 0 ≤ a n := by
  intro n
  induction n with
  | zero => exact h0
  | succ k ih =>
    rw [h k]
    exact mul_nonneg hr ih

theorem geometric_sequence_abs_eq (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) : ∀ n, |a n| = |a 0| * |r| ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n, abs_mul, ih, pow_succ]
    ring

theorem geometric_sequence_summable (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ n, a (n + 1) = r * a n) : Summable a := by
  have key : ∀ n, a n = a 0 * r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [h n, ih]; ring
  have : a = fun n => a 0 * r ^ n := funext key
  rw [this]
  exact (summable_geometric_of_abs_lt_one hr).mul_left (a 0)

theorem geometric_sequence_tsum (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ n, a (n + 1) = r * a n) : ∑' n : ℕ, a n = a 0 / (1 - r) := by
  have h1 : ∀ n, a n = a 0 * r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [h n, ih, pow_succ]
      ring
  calc ∑' n : ℕ, a n = ∑' n : ℕ, a 0 * r ^ n := tsum_congr h1
    _ = a 0 / (1 - r) := by
      rw [tsum_mul_left, tsum_geometric_of_abs_lt_one hr, div_eq_mul_inv]

theorem alternating_sum_squares_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), (-1 : ℤ) ^ i * (i : ℤ) ^ 2 = -((n : ℤ) * (2 * (n : ℤ) - 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : (-1:ℤ)^(2*k) = 1 := by rw [pow_mul]; simp
    have h2 : (-1:ℤ)^(2*k+1) = -1 := by rw [pow_succ, h1]; simp
    rw [h1, h2]
    push_cast
    ring

theorem sum_half_floor_even_range (n : ℕ) : (∑ i ∈ Finset.range (2 * n), i / 2) + n = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : (2 * k) / 2 = k := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    rw [h1, h2]
    have : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
    rw [this, ← ih]
    ring

theorem sum_mod_two_even_range (n : ℕ) : ∑ i ∈ Finset.range (2 * n), i % 2 = n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : 2 * (k+1) = 2*k + 1 + 1 := by ring
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    omega

theorem recurrence_mean_two_difference (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = (a (n + 1) + a n) / 2) : ∀ n, a (n + 1) - a n = (-1 / 2 : ℝ) ^ n * (a 1 - a 0) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : a (n+1+1) = (a (n+1) + a n)/2 := h n
    rw [h2, pow_succ]
    linear_combination (-1/2 : ℝ) * ih

theorem recurrence_add_half_pow (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 1 / 2 ^ (n + 1)) : ∀ n, a n = 1 - 1 / 2 ^ n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have hx : (2:ℝ)^n ≠ 0 := by positivity
    rw [h n, ih, pow_succ]
    field_simp <;> ring

theorem recurrence_second_order_one_neg_three (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 4) (h : ∀ n, a (n + 2) = -2 * a (n + 1) + 3 * a n) : ∀ n, a n = 1 - (-3) ^ n := by
  have key : ∀ n, a n = 1 - (-3) ^ n ∧ a (n+1) = 1 - (-3) ^ (n+1) := by
    intro n
    induction n with
    | zero => 
      constructor
      · norm_num [h0]
      · norm_num [h1]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have := h k
      rw [show k + 1 + 1 = k + 2 from rfl, this, ih.1, ih.2]
      ring
  intro n
  exact (key n).1

theorem recurrence_third_order_three_two (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h2 : a 2 = 5) (h : ∀ n, a (n + 3) = 6 * a (n + 2) - 11 * a (n + 1) + 6 * a n) : ∀ n, a n = 3 ^ n - 2 ^ n := by
  have key : ∀ n, a n = 3 ^ n - 2 ^ n ∧ a (n+1) = 3 ^ (n+1) - 2 ^ (n+1) ∧ a (n+2) = 3 ^ (n+2) - 2 ^ (n+2) := by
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
      show a (k + 3) = 3 ^ (k+3) - 2 ^ (k+3)
      rw [h k, e0, e1, e2]
      ring
  intro n
  exact (key n).1

theorem sum_inv_triangular_numbers (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((((i : ℝ) + 1) * ((i : ℝ) + 2)) / 2) = 2 * (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    have h1 : (n:ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n:ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n:ℝ) + 1 + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem six_dvd_mul_succ_mul_add_two (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  apply Nat.dvd_of_mod_eq_zero
  have h : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases this with h | h | h | h | h | h <;>
    simp [Nat.mul_mod, Nat.add_mod, h]

theorem eight_dvd_nine_pow_sub_one (n : ℕ) : (8 : ℤ) ∣ 9 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨9 * k + 1, ?_⟩
    rw [pow_succ]
    linarith

theorem fib_add_five (n : ℕ) : Nat.fib (n + 5) = 5 * Nat.fib (n + 1) + 3 * Nat.fib n := by
  have h2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have h3 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two (n := n + 1)
  have h4 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two (n := n + 2)
  have h5 : Nat.fib (n + 5) = Nat.fib (n + 3) + Nat.fib (n + 4) := Nat.fib_add_two (n := n + 3)
  omega

theorem sum_two_pow_lt (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem sum_double_range_add (n : ℕ) : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (i + j)) + n ^ 2 = n ^ 3 := by
  have h : ∀ m : ℕ, (∑ i ∈ Finset.range m, i) * 2 + m = m^2 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      nlinarith [ih]
  have h1 : ∀ i : ℕ, ∑ j ∈ Finset.range n, (i + j) = n * i + ∑ j ∈ Finset.range n, j := by
    intro i
    rw [Finset.sum_add_distrib]
    simp
  have e : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (i + j)
      = n * (∑ i ∈ Finset.range n, i) + n * (∑ i ∈ Finset.range n, i) := by
    rw [Finset.sum_congr rfl (fun i _ => h1 i)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp
  rw [e]
  have h2 : n * ((∑ i ∈ Finset.range n, i) * 2 + n) = n * n^2 := by rw [h n]
  nlinarith [h2]

theorem sum_fib_succ_range (n : ℕ) : (∑ i ∈ Finset.range n, Nat.fib (i + 1)) + 1 = Nat.fib (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h : Nat.fib (n + 1 + 2) = Nat.fib (n + 1) + Nat.fib (n + 1 + 1) := Nat.fib_add_two
    have h2 : n + 1 + 1 = n + 2 := rfl
    rw [h, h2]
    omega

theorem sum_choose_range_missing_top (n : ℕ) : (∑ k ∈ Finset.range (n + 1), (n + 1).choose k) + 1 = 2 ^ (n + 1) := by
  have h := Nat.sum_range_choose (n+1)
  rw [Finset.sum_range_succ, Nat.choose_self] at h
  exact h

theorem sum_even_odd_square_differences (n : ℕ) : ∑ i ∈ Finset.range n, ((2 * (i : ℤ) + 2) ^ 2 - (2 * (i : ℤ) + 1) ^ 2) = (n : ℤ) * (2 * (n : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_range_four_mul_add_three (n : ℕ) : ∑ i ∈ Finset.range n, (4 * i + 3) = n * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem recurrence_second_difference_constant (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) - 2 * a (n + 1) + a n = 2) : ∀ n, a n = (n : ℝ) ^ 2 := by
  have key : ∀ n, a n = (n : ℝ) ^ 2 ∧ a (n + 1) = ((n : ℝ) + 1) ^ 2 := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [h0]
      · simp [h1]
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hk := h k
      constructor
      · push_cast
        exact ih2
      · push_cast
        have : a (k + 1 + 1) = a (k + 2) := rfl
        rw [this]
        nlinarith [hk, ih1, ih2]
  intro n
  exact (key n).1

theorem recurrence_mul_two_pow_index (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n * 2 ^ (n + 1)) : ∀ n, a n ^ 2 = 2 ^ (n * (n + 1)) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, mul_pow, ih, ← pow_mul, ← pow_add]
    congr 1
    ring

theorem tsum_geometric_difference : ∑' n : ℕ, ((1 / 2 : ℝ) ^ n - (1 / 3 : ℝ) ^ n) = 1 / 2 := by
  have h1 : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h2 : Summable (fun n : ℕ => (1 / 3 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  rw [Summable.tsum_sub h1 h2, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem sum_succ_mul_pow_closed_form (x : ℝ) (n : ℕ) : (x - 1) ^ 2 * ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * x ^ i = (n : ℝ) * x ^ (n + 1) - ((n : ℝ) + 1) * x ^ n + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem arithmetic_sequence_sum_even_indices (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : ∑ i ∈ Finset.range n, a (2 * i) = (n : ℝ) * a 0 + (n : ℝ) * ((n : ℝ) - 1) * d := by
  have hk : ∀ k : ℕ, a k = a 0 + (k : ℝ) * d := by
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
    rw [Finset.sum_range_succ, ih, hk (2 * n)]
    push_cast
    ring

theorem geometric_sequence_even_subseq_ratio (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) : ∀ n, a (2 * (n + 1)) = r ^ 2 * a (2 * n) := by
  intro n
  have e : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
  rw [e, h, h]
  ring

theorem geometric_sequence_partial_sum_tendsto (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ n, a (n + 1) = r * a n) : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, a i) Filter.atTop (nhds (a 0 / (1 - r))) := by
  have ha : ∀ n, a n = a 0 * r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [h, ih, pow_succ]; ring
  have hs := (hasSum_geometric_of_abs_lt_one hr).mul_left (a 0)
  have ht := hs.tendsto_sum_nat
  have e : (fun n : ℕ => ∑ i ∈ Finset.range n, a i) = fun n : ℕ => ∑ i ∈ Finset.range n, a 0 * r ^ i := by
    funext n
    exact Finset.sum_congr rfl (fun i _ => ha i)
  rw [e, div_eq_mul_inv]
  exact ht

end FiniteSums
