import Mathlib

namespace FiniteSums

theorem gauss_sum_range (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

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

theorem geom_sum_real_closed_form (x : ℝ) (hx : x ≠ 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i = (x ^ n - 1) / (x - 1) := by
  exact geom_sum_eq hx n

theorem geom_sum_one_half (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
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

theorem alternating_sum_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), (-1 : ℤ) ^ i = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h2 : (-1 : ℤ) ^ (2 * n) = 1 := (even_two_mul n).neg_one_pow
    rw [pow_succ, h2]
    norm_num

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

theorem recurrence_add_index_closed_form (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n : ℝ)) : ∀ n, a n = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, ih]
    push_cast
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

theorem recurrence_affine_closed_form (a : ℕ → ℝ) (r c : ℝ) (hr : r ≠ 1) (h : ∀ n, a (n + 1) = r * a n + c) : ∀ n, a n = r ^ n * (a 0 - c / (1 - r)) + c / (1 - r) := by
  intro n
  have hd : (1 - r) ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n, ih]
    field_simp
    ring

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

theorem sum_even_squares (n : ℕ) : 3 * ∑ i ∈ Finset.range (n + 1), (2 * i) ^ 2 = 2 * n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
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

theorem sum_sq_le_cube (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih, sq_nonneg k, Nat.zero_le k]

theorem sum_succ_div_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, ((i : ℝ) + 1) / 2 ^ (i + 1) = 2 - ((n : ℝ) + 2) / 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [pow_succ]
    field_simp
    ring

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

theorem sum_hexagonal_increments (n : ℕ) : (∑ i ∈ Finset.range n, (4 * i + 1)) + n = 2 * n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem sum_succ_squares_closed_form (n : ℕ) : 6 * ∑ i ∈ Finset.range n, (i + 1) ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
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

theorem two_pow_le_factorial_succ (n : ℕ) : 2 ^ n ≤ Nat.factorial (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.factorial_succ (n+1)]
    have h : 2 ≤ n+1+1 := by omega
    calc 2^n * 2 ≤ (n+1).factorial * (n+1+1) := Nat.mul_le_mul ih h
      _ = (n+1+1) * (n+1).factorial := by ring

theorem sum_two_pow_succ (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ (i + 1) + 2 = 2 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ 2 (n + 1)]
    omega

theorem geom_sum_half_shifted_finite (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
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

theorem sum_range_cubes_real (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) ^ 3 = ((n : ℝ) * ((n : ℝ) - 1) / 2) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem three_dvd_four_pow_sub_one (n : ℕ) : (3 : ℤ) ∣ 4 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨4 * k + 1, ?_⟩
    rw [pow_succ]
    linarith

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

theorem goldenRatio_pow_add_two (n : ℕ) : Real.goldenRatio ^ (n + 2) = Real.goldenRatio ^ (n + 1) + Real.goldenRatio ^ n := by
  have h : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    unfold Real.goldenRatio
    nlinarith [h5]
  calc Real.goldenRatio ^ (n + 2) = Real.goldenRatio ^ n * Real.goldenRatio ^ 2 := by ring
    _ = Real.goldenRatio ^ n * (Real.goldenRatio + 1) := by rw [h]
    _ = Real.goldenRatio ^ (n + 1) + Real.goldenRatio ^ n := by ring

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

theorem arithmetic_sequence_sq_difference (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : a (n + 1) ^ 2 - a n ^ 2 = d * (a n + a (n + 1)) := by
  rw [h n]
  ring

theorem geometric_sequence_outer_inner_product (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : a n * a (n + 3) = a (n + 1) * a (n + 2) := by
  have h1 : a (n+1) = r * a n := h n
  have h2 : a (n+2) = r * a (n+1) := h (n+1)
  have h3 : a (n+3) = r * a (n+2) := h (n+2)
  rw [h3, h2, h1]
  ring

theorem sum_Icc_squares_nat (n : ℕ) : 6 * ∑ i ∈ Finset.Icc 1 n, i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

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

theorem recurrence_add_odd_shift (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n + 2 * n + 3) : ∀ n, a n = (n + 1) ^ 2 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    ring

theorem sum_mul_three_pow_int (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i : ℤ) * 3 ^ i = (2 * (n : ℤ) - 3) * 3 ^ n + 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem geom_sum_le_card (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ (n : ℝ) := by
  have h : ∑ i ∈ Finset.range n, x ^ i ≤ ∑ i ∈ Finset.range n, (1:ℝ) :=
    Finset.sum_le_sum (fun i _ => pow_le_one₀ h0 h1)
  simpa using h

theorem recurrence_mul_succ_factorial (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = (n + 2) * a n) : ∀ n, a n = Nat.factorial (n + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih, Nat.factorial_succ (n + 1)]

theorem recurrence_add_geometric_real (r : ℝ) (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + r ^ n) : ∀ n, (r - 1) * a n = r ^ n - 1 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n]
    have : (r-1) * (a n + r^n) = (r-1) * a n + (r-1) * r^n := by ring
    rw [this, ih]
    ring

theorem sum_range_two_mul_add_two (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 2) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem geom_sum_three_real (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (3 : ℝ) ^ i = 3 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

theorem tsum_geometric_succ_general (x : ℝ) (hx : |x| < 1) : ∑' n : ℕ, x ^ (n + 1) = x / (1 - x) := by
  have h : ∀ n : ℕ, x ^ (n + 1) = x ^ n * x := fun n => pow_succ x n
  simp_rw [h]
  rw [tsum_mul_right, tsum_geometric_of_abs_lt_one hx, div_eq_inv_mul]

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

theorem geometric_sequence_abs_eq (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) : ∀ n, |a n| = |a 0| * |r| ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n, abs_mul, ih, pow_succ]
    ring

theorem recurrence_add_half_pow (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 1 / 2 ^ (n + 1)) : ∀ n, a n = 1 - 1 / 2 ^ n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have hx : (2:ℝ)^n ≠ 0 := by positivity
    rw [h n, ih, pow_succ]
    field_simp <;> ring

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

theorem sum_choose_range_missing_top (n : ℕ) : (∑ k ∈ Finset.range (n + 1), (n + 1).choose k) + 1 = 2 ^ (n + 1) := by
  have h := Nat.sum_range_choose (n+1)
  rw [Finset.sum_range_succ, Nat.choose_self] at h
  exact h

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

theorem tsum_geometric_difference : ∑' n : ℕ, ((1 / 2 : ℝ) ^ n - (1 / 3 : ℝ) ^ n) = 1 / 2 := by
  have h1 : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h2 : Summable (fun n : ℕ => (1 / 3 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  rw [Summable.tsum_sub h1 h2, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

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
