import Mathlib

namespace FiniteSums

theorem sum_range_id_mul_two (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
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

theorem recurrence_factorial (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = (n + 1) * a n) (n : ℕ) : a n = Nat.factorial n := by
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, ih, Nat.factorial_succ]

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

theorem alternating_sum_odd_numbers (n : ℕ) : ∑ i ∈ Finset.range n, ((-1 : ℤ) ^ i * (2 * (i : ℤ) + 1)) = (-1) ^ (n + 1) * (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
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

theorem sum_odd_squares_closed_form (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * i + 1) ^ 2 + n = 4 * n ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem geom_sum_four_nat (n : ℕ) : 3 * ∑ i ∈ Finset.range n, 4 ^ i + 1 = 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    generalize (∑ i ∈ Finset.range n, 4 ^ i) = S at *
    generalize (4 : ℕ) ^ n = x at *
    omega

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

theorem recurrence_three_mul_add_two_pow (a : ℕ → ℤ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 3 * a n + 2 ^ n) (n : ℕ) : a n = 2 * 3 ^ n - 2 ^ n := by
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, ih]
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

theorem sum_succ_mul_factorial_succ (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) * Nat.factorial (i + 1) + 1 = Nat.factorial (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ (n+1)]
    nlinarith [ih]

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

theorem prod_two_mul_succ_eq_two_pow_mul_factorial (n : ℕ) : ∏ i ∈ Finset.range n, (2 * (i + 1)) = 2 ^ n * Nat.factorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, pow_succ]
    ring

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

theorem sum_Icc_cubes_closed_form (n : ℕ) : 4 * ∑ i ∈ Finset.Icc 1 n, i ^ 3 = n ^ 2 * (n + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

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

theorem card_le_geom_sum_of_one_le (x : ℝ) (h : 1 ≤ x) (n : ℕ) : (n : ℝ) ≤ ∑ i ∈ Finset.range n, x ^ i := by
  have h1 : ∀ i ∈ Finset.range n, (1:ℝ) ≤ x ^ i := by
    intro i _
    first
      | exact one_le_pow₀ h
      | exact one_le_pow_of_one_le' h i
      | exact one_le_pow_of_one_le h i
  have h2 := Finset.sum_le_sum h1
  simpa using h2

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

theorem sum_arithmetic_int_two_mul (a d : ℤ) (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (a + d * (i : ℤ)) = (n : ℤ) * (2 * a + d * ((n : ℤ) - 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linear_combination ih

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

theorem recurrence_add_cube_difference (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 3 * n ^ 2 + 3 * n + 1) (n : ℕ) : a n = n ^ 3 := by
  induction n with
  | zero => simpa using h0
  | succ k ih =>
    rw [h k, ih]
    ring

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

theorem tsum_nat_mul_geometric_half : ∑' n : ℕ, (n : ℝ) * (1 / 2 : ℝ) ^ n = 2 := by
  have h : ‖(1/2:ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]
    norm_num
  rw [tsum_coe_mul_geometric_of_norm_lt_one h]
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

theorem fib_add_six_eq (n : ℕ) : Nat.fib (n + 6) = 8 * Nat.fib (n + 1) + 5 * Nat.fib n := by
  have h2 : Nat.fib (n+2) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
  have h3 : Nat.fib (n+3) = Nat.fib (n+1) + Nat.fib (n+2) := Nat.fib_add_two (n := n+1)
  have h4 : Nat.fib (n+4) = Nat.fib (n+2) + Nat.fib (n+3) := Nat.fib_add_two (n := n+2)
  have h5 : Nat.fib (n+5) = Nat.fib (n+3) + Nat.fib (n+4) := Nat.fib_add_two (n := n+3)
  have h6 : Nat.fib (n+6) = Nat.fib (n+4) + Nat.fib (n+5) := Nat.fib_add_two (n := n+4)
  omega

theorem recurrence_add_half_pow (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (1 / 2 : ℝ) ^ (n + 1)) (n : ℕ) : a n = 1 - (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih, pow_succ]
    ring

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

theorem recurrence_harmonic_sum (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 1 / ((n : ℝ) + 1)) (n : ℕ) : a n = ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [h n, ih, Finset.sum_range_succ]

theorem geom_sum_seven_nat (n : ℕ) : 6 * ∑ i ∈ Finset.range n, 7 ^ i + 1 = 7 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    first
      | omega
      | linarith
      | nlinarith [ih]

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

theorem recurrence_sum_of_previous (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = ∑ i ∈ Finset.range (n + 1), a i) (n : ℕ) : a (n + 1) = 2 ^ n := by
  induction n with
  | zero =>
    rw [h 0]
    simp [h0]
  | succ n ih =>
    rw [h (n+1), Finset.sum_range_succ, ← h n, ih]
    ring

theorem recurrence_factorial_affine (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = (n + 1) * a n + n) (n : ℕ) : a n + 1 = Nat.factorial n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, Nat.factorial_succ, ← ih]
    ring

theorem recurrence_fibonacci_partial_sum (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = a (n + 1) + a n) (n : ℕ) : ∑ i ∈ Finset.range n, a i = a (n + 1) - a 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have := h k
    linarith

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

theorem sum_choose_mul_neg_two_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (-2 : ℤ) ^ i * (Nat.choose n i : ℤ) = (-1) ^ n := by
  rw [show (-1 : ℤ) ^ n = (-2 + 1) ^ n by norm_num, add_pow]
  apply Finset.sum_congr rfl
  intro i _
  simp

end FiniteSums
