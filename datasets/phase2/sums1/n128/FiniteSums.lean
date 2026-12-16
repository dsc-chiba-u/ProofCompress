import Mathlib

namespace FiniteSums

theorem sum_range_succ_id_double (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_squares_closed_form (n : ℕ) : 6 * ∑ i ∈ Finset.range (n + 1), i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem geometric_sum_real_closed_form (x : ℝ) (hx : x ≠ 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i = (x ^ n - 1) / (x - 1) := by
  exact geom_sum_eq hx n

theorem geometric_sum_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

theorem arithmetic_sum_real (a d : ℝ) (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (a + (i : ℝ) * d) = (n : ℝ) * (2 * a + ((n : ℝ) - 1) * d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem sum_odd_squares_closed_form (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * (i : ℤ) + 1) ^ 2 = (n : ℤ) * (4 * (n : ℤ) ^ 2 - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem telescoping_sum_Icc_reciprocal (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / ((i : ℝ) * ((i : ℝ) + 1)) = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

theorem telescoping_sum_odd_reciprocals (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 3)) = (n : ℝ) / (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
    have h3 : (2 * ((n : ℝ) + 1) + 1) ≠ 0 := by positivity
    have h4 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
    field_simp
    ring

theorem telescoping_sum_square_differences (n : ℕ) : ∑ i ∈ Finset.range n, (((i : ℤ) + 1) ^ 2 - (i : ℤ) ^ 2) = (n : ℤ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_mul_factorial_add_one (n : ℕ) : ∑ i ∈ Finset.range n, i * Nat.factorial i + 1 = Nat.factorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ]
    nlinarith [ih]

theorem prod_one_add_inv_succ (n : ℕ) : ∏ i ∈ Finset.range n, (1 + 1 / ((i : ℝ) + 1)) = (n : ℝ) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have h : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp <;> ring

theorem prod_one_sub_inv_add_two (n : ℕ) : ∏ i ∈ Finset.range n, (1 - 1 / ((i : ℝ) + 2)) = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    have h1 : (n:ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n:ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n:ℝ) + 1 + 1 = n + 2 := by ring
    rw [h3]
    field_simp
    ring

theorem sum_fib_odd_indices (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (2 * i + 1) = Nat.fib (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : 2 * (n + 1) = 2 * n + 2 := by ring
    rw [h, Nat.fib_add_two]

theorem sum_fib_squares (n : ℕ) : ∑ i ∈ Finset.range (n + 1), Nat.fib i ^ 2 = Nat.fib n * Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : Nat.fib (n+2) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
    have h2 : Nat.fib (n+1+1) = Nat.fib n + Nat.fib (n+1) := h
    rw [h2]
    ring

theorem recurrence_double_closed_form (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * a n) : ∀ n, a n = 2 ^ n := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ k ih => rw [h k, ih, pow_succ]; ring

theorem recurrence_arithmetic_progression (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) : ∀ n, a n = a 0 + (n : ℝ) * d := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [h k, ih]
    push_cast
    ring

theorem recurrence_affine_closed_form (a : ℕ → ℝ) (r c : ℝ) (hr : r ≠ 1) (h : ∀ n, a (n + 1) = r * a n + c) : ∀ n, a n = r ^ n * a 0 + c * ((r ^ n - 1) / (r - 1)) := by
  have hr' : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n, ih]
    field_simp
    ring

theorem geometric_progression_sum_formula (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : (r - 1) * ∑ i ∈ Finset.range n, a i = a 0 * (r ^ n - 1) := by
  have hc : ∀ i, a i = a 0 * r ^ i := by
    intro i
    induction i with
    | zero => simp
    | succ k ih =>
      rw [h k, ih]
      ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, hc n]
    ring

theorem alternating_sum_squares (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), ((-1 : ℤ) ^ i) * (i : ℤ) ^ 2 = ((-1 : ℤ) ^ n) * (n : ℤ) * ((n : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem two_pow_le_two_mul_factorial (n : ℕ) : 2 ^ n ≤ 2 * Nat.factorial n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [pow_succ, Nat.factorial_succ]
      have h2 : 2 ≤ k + 1 := by omega
      have h3 := Nat.mul_le_mul_right (Nat.factorial k) h2
      nlinarith [h3, ih]

theorem sum_triple_product_closed_form (n : ℕ) : 4 * ∑ i ∈ Finset.range (n + 1), i * (i + 1) * (i + 2) = n * (n + 1) * (n + 2) * (n + 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_Icc_squares_rat (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (i : ℚ) ^ 2 = (n : ℚ) * ((n : ℚ) + 1) * (2 * (n : ℚ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

theorem sum_mul_geometric_real (x : ℝ) (n : ℕ) : (x - 1) ^ 2 * ∑ i ∈ Finset.range n, (i : ℝ) * x ^ i = ((n : ℝ) - 1) * x ^ (n + 1) - (n : ℝ) * x ^ n + x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem tsum_mul_geometric_half : ∑' n : ℕ, (n : ℝ) * (1 / 2 : ℝ) ^ n = 2 := by
  have h := tsum_coe_mul_geometric_of_norm_lt_one (r := (1/2:ℝ))
    (by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num)
  rw [h]
  norm_num

theorem recurrence_jacobsthal (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + 2 * a n) : ∀ n, 3 * a n = 2 ^ n - (-1) ^ n := by
  have key : ∀ n, 3 * a n = 2 ^ n - (-1) ^ n ∧ 3 * a (n+1) = 2 ^ (n+1) - (-1) ^ (n+1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [h0]
      · simp [h1]
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨ih2, ?_⟩
      rw [h k]
      have e1 : (2:ℤ) ^ (k+1+1) = 2 * 2 ^ (k+1) := by ring
      have e2 : (-1:ℤ) ^ (k+1+1) = - (-1) ^ (k+1) := by ring
      have e3 : (2:ℤ) ^ (k+1) = 2 * 2 ^ k := by ring
      have e4 : (-1:ℤ) ^ (k+1) = - (-1) ^ k := by ring
      linarith
  intro n
  exact (key n).1

theorem recurrence_triangular_increments (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n : ℤ)) : ∀ n, 2 * a n = (n : ℤ) * ((n : ℤ) - 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n]
    push_cast
    nlinarith [ih]

theorem recurrence_three_and_minus_one (a : ℕ → ℤ) (h0 : a 0 = 2) (h1 : a 1 = 2) (h : ∀ n, a (n + 2) = 2 * a (n + 1) + 3 * a n) : ∀ n, a n = 3 ^ n + (-1) ^ n := by
  have key : ∀ n, a n = 3^n + (-1)^n ∧ a (n+1) = 3^(n+1) + (-1)^(n+1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    | succ n ih =>
      obtain ⟨h1', h2'⟩ := ih
      refine ⟨h2', ?_⟩
      rw [show n + 1 + 1 = n + 2 from rfl, h n, h1', h2']
      ring
  intro n
  exact (key n).1

theorem recurrence_arithmetic_strict_mono (a : ℕ → ℝ) (d : ℝ) (hd : 0 < d) (h : ∀ n, a (n + 1) = a n + d) : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [h n]
  linarith

theorem recurrence_lucas_fib (a : ℕ → ℕ) (h0 : a 0 = 2) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, a (n + 1) = Nat.fib (n + 2) + Nat.fib n := by
  have key : ∀ n, a (n+1) = Nat.fib (n+2) + Nat.fib n ∧ a (n+2) = Nat.fib (n+3) + Nat.fib (n+1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · rw [h1]
        norm_num
      · have e : a 2 = a 1 + a 0 := h 0
        show a 2 = Nat.fib 3 + Nat.fib 1
        rw [e, h1, h0]
        norm_num
    | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨ih2, ?_⟩
      show a (n+3) = Nat.fib (n+4) + Nat.fib (n+2)
      have e : a (n+3) = a (n+2) + a (n+1) := h (n+1)
      have f1 : Nat.fib (n+2) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
      have f2 : Nat.fib (n+3) = Nat.fib (n+1) + Nat.fib (n+2) := Nat.fib_add_two
      have f3 : Nat.fib (n+4) = Nat.fib (n+2) + Nat.fib (n+3) := Nat.fib_add_two
      omega
  intro n
  exact (key n).1

theorem arithmetic_progression_add_index (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (m n : ℕ) : a (m + n) + a 0 = a m + a n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : a (m + (k + 1)) = a (m + k) + d := by
      have := h (m + k)
      rw [← add_assoc]
      exact this
    have h2 := h k
    linarith

theorem tsum_geometric_half_shift : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = 1 := by
  have h : ∀ n : ℕ, (1/2 : ℝ)^(n+1) = (1/2) * (1/2)^n := fun n => by ring
  rw [tsum_congr h, tsum_mul_left, tsum_geometric_two]
  norm_num

theorem tendsto_geometric_partial_sums_half : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i) Filter.atTop (nhds 2) := by
  exact hasSum_geometric_two.tendsto_sum_nat

theorem sum_geometric_half_lt_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i < 2 := by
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

theorem sqrt_le_sum_inv_sqrt (n : ℕ) : Real.sqrt (n : ℝ) ≤ ∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have hs : 0 < Real.sqrt ((k:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
    have h1 : Real.sqrt (k:ℝ) ≤ Real.sqrt ((k:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt (k:ℝ) * Real.sqrt (k:ℝ) = k := Real.mul_self_sqrt (Nat.cast_nonneg k)
    have h3 : Real.sqrt ((k:ℝ)+1) * Real.sqrt ((k:ℝ)+1) = k+1 := Real.mul_self_sqrt (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (k:ℝ))
    have key : Real.sqrt ((k:ℝ)+1) ≤ Real.sqrt k + 1 / Real.sqrt ((k:ℝ)+1) := by
      rw [← sub_le_iff_le_add', le_div_iff₀ hs]
      nlinarith
    linarith

theorem sum_cubes_eq_sq_sum (n : ℕ) : (∑ i ∈ Finset.range (n + 1), i) ^ 2 = ∑ i ∈ Finset.range (n + 1), i ^ 3 := by
  have h : ∀ n : ℕ, (∑ i ∈ Finset.range (n + 1), i) * 2 = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun i => i ^ 3), ← ih]
    have h2 := h n
    have h3 : (∑ i ∈ Finset.range (n + 1), i) * 2 * (n + 1) = n * (n + 1) * (n + 1) := by
      rw [h2]
    nlinarith [h3]

theorem prod_one_add_pow_two_pow (x : ℝ) (n : ℕ) : (x - 1) * ∏ i ∈ Finset.range n, (1 + x ^ (2 ^ i)) = x ^ (2 ^ n) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : x^(2^(n+1)) = (x^(2^n))^2 := by
      rw [pow_succ 2 n, pow_mul]
    rw [Finset.prod_range_succ, ← mul_assoc, ih, h]
    ring

theorem six_dvd_triple_product (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  apply Nat.dvd_of_mod_eq_zero
  have h : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : n % 6 <;> simp [Nat.mul_mod, Nat.add_mod, hr]

theorem eight_dvd_nine_pow_sub_one (n : ℕ) : (8 : ℤ) ∣ 9 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨9*m+1, by rw [pow_succ]; linarith⟩

theorem sum_odd_cubes_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, (2 * (i : ℤ) + 1) ^ 3 = (n : ℤ) ^ 2 * (2 * (n : ℤ) ^ 2 - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem telescoping_sum_cube_differences (n : ℕ) : ∑ i ∈ Finset.range n, (((i : ℤ) + 1) ^ 3 - (i : ℤ) ^ 3) = (n : ℤ) ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem alternating_sum_odd_numbers (n : ℕ) : ∑ i ∈ Finset.range n, ((-1 : ℤ) ^ i) * (2 * (i : ℤ) + 1) = ((-1 : ℤ) ^ (n + 1)) * (n : ℤ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem choose_two_add_choose_two_succ (n : ℕ) : n.choose 2 + (n + 1).choose 2 = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : (k+1+1).choose 2 = (k+1).choose 1 + (k+1).choose 2 := Nat.choose_succ_succ _ _
    have h2 : (k+1).choose 2 = k.choose 1 + k.choose 2 := Nat.choose_succ_succ _ _
    simp only [Nat.choose_one_right] at h1 h2
    rw [h1]
    nlinarith [ih, h2, h1]

theorem prod_one_sub_inv_sq_add_two (n : ℕ) : ∏ i ∈ Finset.range n, (1 - 1 / ((i : ℝ) + 2) ^ 2) = ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((k : ℝ) + 2) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem fib_add_three_eq (n : ℕ) : Nat.fib (n + 3) = 2 * Nat.fib (n + 1) + Nat.fib n := by
  have h1 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have h2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  omega

theorem fib_add_four_int (n : ℕ) : (Nat.fib (n + 4) : ℤ) = 3 * (Nat.fib (n + 2) : ℤ) - (Nat.fib n : ℤ) := by
  have h1 : Nat.fib (n+4) = Nat.fib (n+2) + Nat.fib (n+3) := Nat.fib_add_two
  have h2 : Nat.fib (n+3) = Nat.fib (n+1) + Nat.fib (n+2) := Nat.fib_add_two
  have h3 : Nat.fib (n+2) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
  have h1' : (Nat.fib (n+4) : ℤ) = Nat.fib (n+2) + Nat.fib (n+3) := by exact_mod_cast h1
  have h2' : (Nat.fib (n+3) : ℤ) = Nat.fib (n+1) + Nat.fib (n+2) := by exact_mod_cast h2
  have h3' : (Nat.fib (n+2) : ℤ) = Nat.fib n + Nat.fib (n+1) := by exact_mod_cast h3
  linarith

theorem double_sum_mul_indices (n : ℕ) : 4 * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (i : ℤ) * (j : ℤ) = ((n : ℤ) * ((n : ℤ) - 1)) ^ 2 := by
  have h : ∀ m : ℕ, 2 * ∑ i ∈ Finset.range m, (i:ℤ) = (m:ℤ) * ((m:ℤ) - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have e : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (i:ℤ) * (j:ℤ)
      = (∑ i ∈ Finset.range n, (i:ℤ)) * (∑ j ∈ Finset.range n, (j:ℤ)) := by
    rw [Finset.sum_mul_sum]
  rw [e]
  calc 4 * ((∑ i ∈ Finset.range n, (i:ℤ)) * (∑ j ∈ Finset.range n, (j:ℤ)))
      = (2 * ∑ i ∈ Finset.range n, (i:ℤ)) ^ 2 := by ring
    _ = ((n : ℤ) * ((n : ℤ) - 1)) ^ 2 := by rw [h n]

theorem geometric_sum_even_powers_real (x : ℝ) (n : ℕ) : (1 - x ^ 2) * ∑ i ∈ Finset.range n, x ^ (2 * i) = 1 - x ^ (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h : x ^ (2 * (n + 1)) = x ^ (2 * n) * x ^ 2 := by
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]
    rw [h]
    ring

theorem recurrence_add_three_closed_form (a : ℕ → ℕ) (h0 : a 0 = 2) (h : ∀ n, a (n + 1) = a n + 3) : ∀ n, a n = 3 * n + 2 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, ih]
    ring

theorem sum_range_squares_int_pred (n : ℕ) : 6 * ∑ i ∈ Finset.range n, (i : ℤ) ^ 2 = (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem geometric_sum_alternating_real (x : ℝ) (n : ℕ) : (1 + x) * ∑ i ∈ Finset.range n, (-x) ^ i = 1 - (-x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

theorem telescoping_sum_three_consecutive_reciprocal (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2) * ((i : ℝ) + 3)) = (n : ℝ) * ((n : ℝ) + 3) / (4 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    have h3 : ((n : ℝ) + 3) ≠ 0 := by positivity
    push_cast
    have h2' : ((n : ℝ) + 1 + 1) = (n : ℝ) + 2 := by ring
    have h3' : ((n : ℝ) + 1 + 2) = (n : ℝ) + 3 := by ring
    have h4' : ((n : ℝ) + 1 + 3) = (n : ℝ) + 4 := by ring
    rw [h2', h3', h4']
    field_simp
    ring

theorem two_dvd_fib_three_mul (n : ℕ) : 2 ∣ Nat.fib (3 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 3 * (n+1) = 3*n + 1 + 2 := by ring
    rw [h, Nat.fib_add_two]
    have h2 : Nat.fib (3*n+1+1) = Nat.fib (3*n) + Nat.fib (3*n+1) := Nat.fib_add_two
    rw [h2]
    omega

theorem recurrence_double_minus_one (a : ℕ → ℤ) (h0 : a 0 = 3) (h : ∀ n, a (n + 1) = 2 * a n - 1) : ∀ n, a n = 2 ^ (n + 1) + 1 := by
  intro n
  induction n with
  | zero => rw [h0]; norm_num
  | succ k ih =>
    rw [h k, ih]
    ring

theorem recurrence_double_plus_three_pow (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 3 ^ n) : ∀ n, a n = 3 ^ n - 2 ^ n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h, ih]
    ring

theorem recurrence_arithmetic_strict_anti (a : ℕ → ℝ) (d : ℝ) (hd : d < 0) (h : ∀ n, a (n + 1) = a n + d) : StrictAnti a := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [h n]
  linarith

theorem recurrence_geometric_tendsto_zero (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ n, a (n + 1) = r * a n) : Filter.Tendsto a Filter.atTop (nhds 0) := by
  have h1 : ∀ n, a n = a 0 * r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [h n, ih, pow_succ]
      ring
  have h2 := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).const_mul (a 0)
  rw [mul_zero] at h2
  have h3 : a = fun n => a 0 * r ^ n := funext h1
  rw [h3]
  exact h2

theorem sum_Ico_id_closed_form (a b : ℕ) (hab : a ≤ b) : 2 * ∑ i ∈ Finset.Ico a b, (i : ℤ) = ((b : ℤ) - (a : ℤ)) * ((a : ℤ) + (b : ℤ) - 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, mul_add, ih]
    push_cast
    ring

theorem double_sum_triangle_closed_form (n : ℕ) : 6 * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (i + 1), (j : ℤ) = ((n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) + 1) := by
  have h : ∀ m : ℕ, 2 * ∑ j ∈ Finset.range (m+1), (j:ℤ) = (m:ℤ) * ((m:ℤ)+1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have := h k
    push_cast
    nlinarith [this]

theorem prod_telescoping_squares_ratio (n : ℕ) : ∏ i ∈ Finset.range n, (((i : ℝ) + 2) ^ 2 / (((i : ℝ) + 1) * ((i : ℝ) + 3))) = 2 * ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have hn : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    have h1 : (n:ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n:ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n:ℝ) + 3 ≠ 0 := by positivity
    have h4 : (n:ℝ) + 1 + 1 ≠ 0 := by positivity
    have h5 : (n:ℝ) + 1 + 2 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem tsum_geometric_quarter : ∑' n : ℕ, (1 / 4 : ℝ) ^ n = 4 / 3 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem tendsto_geometric_partial_sums_third : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 / 3 : ℝ) ^ i) Filter.atTop (nhds (3 / 2)) := by
  have h := hasSum_geometric_of_lt_one (r := (1/3:ℝ)) (by norm_num) (by norm_num)
  have h2 := h.tendsto_sum_nat
  have e : (1 - (1/3:ℝ))⁻¹ = 3/2 := by norm_num
  rw [e] at h2
  exact h2

theorem sum_sq_mul_two_pow_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℤ) ^ 2 * 2 ^ i = ((n : ℤ) ^ 2 - 4 * (n : ℤ) + 6) * 2 ^ n - 6 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_inv_sqrt_add_sqrt_telescoping (n : ℕ) : ∑ i ∈ Finset.range n, 1 / (Real.sqrt ((i : ℝ) + 1) + Real.sqrt (i : ℝ)) = Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have hn : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    have ha : Real.sqrt ((n:ℝ)+1) ^ 2 = (n:ℝ)+1 := Real.sq_sqrt (by linarith)
    have hb : Real.sqrt (n:ℝ) ^ 2 = (n:ℝ) := Real.sq_sqrt hn
    have hapos : 0 < Real.sqrt ((n:ℝ)+1) := Real.sqrt_pos.mpr (by linarith)
    have hbnn : 0 ≤ Real.sqrt (n:ℝ) := Real.sqrt_nonneg _
    have hpos : 0 < Real.sqrt ((n:ℝ)+1) + Real.sqrt (n:ℝ) := by linarith
    have h : 1 / (Real.sqrt ((n:ℝ)+1) + Real.sqrt (n:ℝ)) = Real.sqrt ((n:ℝ)+1) - Real.sqrt (n:ℝ) := by
      rw [div_eq_iff (ne_of_gt hpos)]
      nlinarith
    rw [h]
    ring

theorem alternating_sum_index_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), ((-1 : ℤ) ^ i) * (i : ℤ) = -(n : ℤ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : 2 * (k+1) = 2*k+1+1 := by ring
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : ((-1:ℤ))^(2*k) = 1 := by rw [pow_mul]; simp
    have h2 : ((-1:ℤ))^(2*k+1) = -1 := by rw [pow_succ, h1]; simp
    rw [h1, h2]
    push_cast
    ring

theorem mean_first_naturals_rat (n : ℕ) (hn : n ≠ 0) : (∑ i ∈ Finset.range n, (i : ℚ)) / (n : ℚ) = ((n : ℚ) - 1) / 2 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, (i : ℚ) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  rw [h n]
  field_simp <;> ring

theorem sum_choose_mul_three_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), n.choose i * 3 ^ i = 4 ^ n := by
  rw [show (4:ℕ)^n = (3+1)^n by norm_num, add_pow]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_comm]

theorem geometric_sum_neg_two_int (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (-2 : ℤ) ^ i = 1 - (-2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

theorem geometric_sum_third_rat (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (1 / 3 : ℚ) ^ i = 3 - 3 * (1 / 3 : ℚ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

theorem sum_mul_three_pow_closed_form (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i : ℤ) * 3 ^ i = (2 * (n : ℤ) - 3) * 3 ^ n + 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem sum_fifth_powers_closed_form (n : ℕ) : 12 * ∑ i ∈ Finset.range (n + 1), (i : ℤ) ^ 5 = (n : ℤ) ^ 2 * ((n : ℤ) + 1) ^ 2 * (2 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linear_combination ih

theorem five_dvd_pow_five_sub_self (n : ℤ) : (5 : ℤ) ∣ n ^ 5 - n := by
  have h : ((n ^ 5 - n : ℤ) : ZMod 5) = 0 := by
    push_cast
    generalize (n : ZMod 5) = x
    revert x
    decide
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 5 - n) 5).mp h
  exact_mod_cast this

theorem twentyfour_dvd_four_consecutive_product (n : ℕ) : 24 ∣ n * (n + 1) * (n + 2) * (n + 3) := by
  apply Nat.dvd_of_mod_eq_zero
  have h1 : n ≡ n % 24 [MOD 24] := (Nat.mod_modEq n 24).symm
  have h2 := ((h1.mul (h1.add_right 1)).mul (h1.add_right 2)).mul (h1.add_right 3)
  have h3 : ∀ r, r < 24 → r * (r+1) * (r+2) * (r+3) % 24 = 0 := by decide
  have h4 := h3 (n % 24) (Nat.mod_lt _ (by norm_num))
  unfold Nat.ModEq at h2
  rw [h2]
  exact h4

theorem tsum_geometric_two_thirds : ∑' n : ℕ, (2 / 3 : ℝ) ^ n = 3 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem tsum_geometric_neg_half : ∑' n : ℕ, (-1 / 2 : ℝ) ^ n = 2 / 3 := by
  have h : |(-1 / 2 : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> norm_num
  rw [tsum_geometric_of_abs_lt_one h]
  norm_num

theorem recurrence_add_three_pow (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 3 ^ n) : ∀ n, 2 * a n = 3 ^ n - 1 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, pow_succ]
    linarith

theorem recurrence_four_minus_two_closed_form (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 6) (h : ∀ n, a (n + 2) = 2 * a (n + 1) + 8 * a n) : ∀ n, a n = 4 ^ n - (-2) ^ n := by
  have key : ∀ n, a n = 4 ^ n - (-2) ^ n ∧ a (n+1) = 4 ^ (n+1) - (-2) ^ (n+1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [h0]
      · rw [h1]; norm_num
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨ih2, ?_⟩
      rw [h, ih1, ih2]
      ring
  intro n
  exact (key n).1

theorem recurrence_halving_closed_form (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = a n / 2) : ∀ n, a n = a 0 / 2 ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n, ih, div_div, pow_succ]

theorem recurrence_alternating_sign (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = -a n) : ∀ n, a n = (-1) ^ n * a 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := h n
    calc a (n+1) = -a n := h1
      _ = -((-1)^n * a 0) := by rw [ih]
      _ = (-1)^(n+1) * a 0 := by ring

theorem recurrence_geometric_strict_mono_of_one_lt (a : ℕ → ℝ) (r : ℝ) (hr : 1 < r) (h0 : 0 < a 0) (h : ∀ n, a (n + 1) = r * a n) : StrictMono a := by
  have pos : ∀ n, 0 < a n := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [h n]
      exact mul_pos (by linarith) ih
  apply strictMono_nat_of_lt_succ
  intro n
  rw [h n]
  have := pos n
  nlinarith

theorem recurrence_fib_plus_one (a : ℕ → ℕ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n + 1) : ∀ n, a n + 1 = Nat.fib (n + 2) := by
  have key : ∀ n, a n + 1 = Nat.fib (n + 2) ∧ a (n + 1) + 1 = Nat.fib (n + 3) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [h0]; decide
      · rw [h1]; decide
    | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨ih2, ?_⟩
      have e : Nat.fib (n + 1 + 3) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
      rw [e]
      have h' : a (n + 1 + 1) = a (n + 1) + a n + 1 := h n
      omega
  intro n
  exact (key n).1

theorem recurrence_sum_of_previous (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = ∑ i ∈ Finset.range (n + 1), a i) : ∀ n, a (n + 1) = 2 ^ n := by
  intro n
  induction n with
  | zero => simp [h 0, h0]
  | succ k ih =>
    rw [h (k+1), Finset.sum_range_succ, ← h k, ih]
    ring

theorem recurrence_triple_plus_two_pow (a : ℕ → ℤ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 3 * a n + 2 ^ n) : ∀ n, a n = 2 * 3 ^ n - 2 ^ n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    ring

theorem fib_add_five_eq (n : ℕ) : Nat.fib (n + 5) = 5 * Nat.fib (n + 1) + 3 * Nat.fib n := by
  have h2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have h3 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have h4 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
  have h5 : Nat.fib (n + 5) = Nat.fib (n + 3) + Nat.fib (n + 4) := Nat.fib_add_two
  omega

theorem double_sum_add_indices_rect (m n : ℕ) : 2 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, ((i : ℤ) + (j : ℤ)) = (m : ℤ) * (n : ℤ) * ((m : ℤ) + (n : ℤ) - 2) := by
  have h1 : ∀ n : ℕ, 2 * ∑ j ∈ Finset.range n, (j:ℤ) = (n:ℤ) * ((n:ℤ) - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have h3 := h1 n
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    linear_combination h3

theorem one_add_sum_le_prod_one_add (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) : 1 + ∑ i ∈ Finset.range n, f i ≤ ∏ i ∈ Finset.range n, (1 + f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hS : 0 ≤ ∑ i ∈ Finset.range n, f i := Finset.sum_nonneg (fun i _ => hf i)
    have h1 := mul_le_mul_of_nonneg_right ih (by linarith [hf n] : (0:ℝ) ≤ 1 + f n)
    have h2 := mul_nonneg hS (hf n)
    nlinarith

theorem telescoping_sum_two_pow_ratio (n : ℕ) : ∑ i ∈ Finset.range n, (2 : ℝ) ^ i / ((1 + 2 ^ i) * (1 + 2 ^ (i + 1))) = 1 / 2 - 1 / (1 + 2 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hx : (0:ℝ) < 2 ^ n := by positivity
    have h1 : (1 + (2:ℝ) ^ n) ≠ 0 := by positivity
    have h2 : (1 + (2:ℝ) ^ n * 2) ≠ 0 := by positivity
    rw [pow_succ]
    field_simp
    ring

theorem telescoping_sum_fourth_power_differences (n : ℕ) : ∑ i ∈ Finset.range n, (((i : ℤ) + 1) ^ 4 - (i : ℤ) ^ 4) = (n : ℤ) ^ 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem prod_one_add_two_div_succ (n : ℕ) : ∏ i ∈ Finset.range n, (1 + 2 / ((i : ℝ) + 1)) = ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have h : (n:ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem sum_choose_mul_neg_two_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℤ) * (-2) ^ i = (-1) ^ n := by
  have h := add_pow (-2 : ℤ) 1 n
  have h2 : ((-2 : ℤ) + 1) = -1 := by norm_num
  rw [h2] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  rw [one_pow, mul_one, mul_comm]

theorem sum_falling_factorial_two_int (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (i : ℤ) * ((i : ℤ) - 1) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem sum_range_succ_eq_choose_two_succ (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) = (n + 1).choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : (n+1+1).choose 2 = (n+1).choose 1 + (n+1).choose 2 :=
      Nat.choose_succ_succ (n+1) 1
    rw [Nat.choose_one_right] at h
    omega

theorem telescoping_sum_log_ratio (n : ℕ) : ∑ i ∈ Finset.range n, Real.log (((i : ℝ) + 2) / ((i : ℝ) + 1)) = Real.log ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : ((k:ℝ) + 1) ≠ 0 := by positivity
    have h2 : (((k:ℝ) + 2) / ((k:ℝ) + 1)) ≠ 0 := by positivity
    rw [← Real.log_mul h1 h2]
    push_cast
    congr 1
    field_simp
    try ring

theorem geometric_sum_seven_pow (n : ℕ) : 6 * ∑ i ∈ Finset.range n, 7 ^ i + 1 = 7 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith [ih]

theorem recurrence_factorial_shift (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = (n + 2) * a n) : ∀ n, a n = Nat.factorial (n + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih, Nat.factorial_succ (n+1)]

theorem recurrence_triple_plus_one_nat (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 3 * a n + 1) : ∀ n, 2 * a n + 1 = 3 ^ n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, pow_succ]
    omega

theorem geometric_sum_le_inv (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) : ∑ i ∈ Finset.range n, r ^ i ≤ 1 / (1 - r) := by
  have h := geom_sum_mul_neg r n
  have hp : 0 ≤ r ^ n := pow_nonneg h0 n
  have hpos : 0 < 1 - r := by linarith
  rw [le_div_iff₀ hpos]
  rw [h]
  linarith

theorem sum_sq_mul_three_pow_closed_form (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (i : ℤ) ^ 2 * 3 ^ i = ((n : ℤ) ^ 2 - 3 * (n : ℤ) + 3) * 3 ^ n - 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem telescoping_sum_four_consecutive_reciprocal (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2) * ((i : ℝ) + 3) * ((i : ℝ) + 4)) = 1 / 18 - 1 / (3 * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    have h3 : ((n : ℝ) + 3) ≠ 0 := by positivity
    have h4 : ((n : ℝ) + 4) ≠ 0 := by positivity
    have h5 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
    have h6 : ((n : ℝ) + 1 + 2) ≠ 0 := by positivity
    have h7 : ((n : ℝ) + 1 + 3) ≠ 0 := by positivity
    field_simp
    ring

theorem prod_ratio_gap_two (n : ℕ) : ∏ i ∈ Finset.range n, (((i : ℝ) + 1) / ((i : ℝ) + 3)) = 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have hn : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    have h1 : ((n:ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((n:ℝ) + 2) ≠ 0 := by positivity
    have h3 : ((n:ℝ) + 3) ≠ 0 := by positivity
    have h4 : ((n:ℝ) + 1 + 1) ≠ 0 := by positivity
    have h5 : ((n:ℝ) + 1 + 2) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem sum_mul_sub_index_int (n : ℕ) : 6 * ∑ i ∈ Finset.range (n + 1), (i : ℤ) * ((n : ℤ) - (i : ℤ)) = ((n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) + 1) := by
  have h1 : ∀ m : ℕ, 2 * ∑ i ∈ Finset.range (m + 1), (i : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h2 : ∑ i ∈ Finset.range (n + 1), (i : ℤ) * (((n + 1 : ℕ) : ℤ) - (i : ℤ)) = ∑ i ∈ Finset.range (n + 1), ((i : ℤ) * ((n : ℤ) - (i : ℤ)) + (i : ℤ)) := by
      apply Finset.sum_congr rfl
      intro i _
      push_cast
      ring
    rw [h2, Finset.sum_add_distrib]
    have h3 := h1 n
    push_cast
    nlinarith [ih, h3]

theorem choose_two_double (n : ℕ) : (2 * n).choose 2 = n * (2 * n - 1) := by
  rw [Nat.choose_two_right, mul_assoc]
  exact Nat.mul_div_cancel_left _ (by norm_num)

theorem nine_dvd_ten_pow_sub_one (n : ℕ) : (9 : ℤ) ∣ 10 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨10 * k + 1, ?_⟩
    have h2 : (10:ℤ)^n = 9*k+1 := by linarith
    rw [pow_succ, h2]
    ring

theorem tsum_succ_mul_geometric_half : ∑' n : ℕ, ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n = 4 := by
  have h : ‖(1/2:ℝ)‖ < 1 := by norm_num
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one h
  have h2 := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
  have h3 := h1.add h2
  have h4 : HasSum (fun n:ℕ => ((n:ℝ)+1)*(1/2:ℝ)^n) 4 := by
    convert h3 using 1
    · funext n; ring
    · norm_num
  exact h4.tsum_eq

theorem tsum_geometric_even_powers_half : ∑' n : ℕ, (1 / 2 : ℝ) ^ (2 * n) = 4 / 3 := by
  have h : ∀ n : ℕ, (1 / 2 : ℝ) ^ (2 * n) = (1 / 4 : ℝ) ^ n := by
    intro n
    rw [pow_mul]
    norm_num
  rw [tsum_congr h, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem recurrence_fib_eq (a : ℕ → ℕ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, a n = Nat.fib n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [h0]
    | 1, _ => simp [h1]
    | n + 2, ih =>
      have h2 := h n
      have e1 := ih (n + 1) (by omega)
      have e2 := ih n (by omega)
      have e3 := Nat.fib_add_two (n := n)
      omega

theorem recurrence_period_two (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = 1 - a n) : ∀ n, a (n + 2) = a n := by
  intro n
  rw [h (n + 1), h n]
  ring

theorem geometric_progression_prod_sq (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : (∏ i ∈ Finset.range n, a i) ^ 2 = (a 0) ^ (2 * n) * r ^ (n * (n - 1)) := by
  have ha : ∀ k, a k = r ^ k * a 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [h, ih]; ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, mul_pow, ih, ha n]
    have e : (n+1)*(n+1-1) = n*(n-1) + 2*n := by
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        ring
    rw [e]
    ring

theorem alternating_sum_squares_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), ((-1 : ℤ) ^ i) * (i : ℤ) ^ 2 = -((n : ℤ) * (2 * (n : ℤ) - 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : (-1:ℤ)^(2*k) = 1 := by rw [pow_mul]; simp
    have h2 : (-1:ℤ)^(2*k+1) = -1 := by rw [pow_succ, h1]; ring
    rw [show 2*(k+1) = 2*k+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, h1, h2]
    push_cast
    ring

theorem sum_mod_two_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), i % 2 = n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : 2 * (k+1) = 2*k+1+1 := by ring
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    omega

theorem two_pow_le_factorial_of_four_le (n : ℕ) (hn : 4 ≤ n) : 2 ^ n ≤ Nat.factorial n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ, Nat.factorial_succ]
    calc 2 ^ n * 2 ≤ n.factorial * (n + 1) := Nat.mul_le_mul ih (by omega)
      _ = (n + 1) * n.factorial := by ring

theorem recurrence_triple_minus_two (a : ℕ → ℤ) (h0 : a 0 = 2) (h : ∀ n, a (n + 1) = 3 * a n - 2) : ∀ n, a n = 3 ^ n + 1 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, ih]
    ring

theorem recurrence_choose_two (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + n) : ∀ n, a n = n.choose 2 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have h2 : (n+1).choose 2 = n.choose 1 + n.choose 2 := Nat.choose_succ_succ n 1
    rw [h n, ih, h2, Nat.choose_one_right]
    omega

theorem recurrence_averaging_invariant (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = (a (n + 1) + a n) / 2) : ∀ n, 2 * a (n + 1) + a n = 2 * a 1 + a 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : a (n+1+1) = (a (n+1) + a n)/2 := h n
    linarith

theorem recurrence_fibonacci_cassini_general (a : ℕ → ℤ) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, a (n + 2) * a n - a (n + 1) ^ 2 = (-1) ^ n * (a 2 * a 0 - a 1 ^ 2) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := h n
    have h2 : a (n + 3) = a (n + 2) + a (n + 1) := h (n + 1)
    show a (n + 3) * a (n + 1) - a (n + 2) ^ 2 = (-1) ^ (n + 1) * (a 2 * a 0 - a 1 ^ 2)
    rw [h2]
    rw [h1] at ih ⊢
    rw [pow_succ]
    linear_combination (-1) * ih

theorem prod_cos_doubling_angles (x : ℝ) (n : ℕ) : 2 ^ n * Real.sin x * ∏ i ∈ Finset.range n, Real.cos (2 ^ i * x) = Real.sin (2 ^ n * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, pow_succ]
    have h : Real.sin (2 ^ n * 2 * x) = 2 * Real.sin (2 ^ n * x) * Real.cos (2 ^ n * x) := by
      have e : (2:ℝ) ^ n * 2 * x = 2 * (2 ^ n * x) := by ring
      rw [e, Real.sin_two_mul]
    rw [h, ← ih]
    ring

theorem tsum_geometric_shift_general (r : ℝ) (hr : |r| < 1) : ∑' n : ℕ, r ^ (n + 1) = r / (1 - r) := by
  have h : ∀ n : ℕ, r ^ (n + 1) = r * r ^ n := fun n => pow_succ' r n
  simp_rw [h]
  rw [tsum_mul_left, tsum_geometric_of_abs_lt_one hr]
  rw [div_eq_mul_inv]

theorem partial_sums_monotone_of_nonneg (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) : Monotone (fun n : ℕ => ∑ i ∈ Finset.range n, f i) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [Finset.sum_range_succ]
  exact le_add_of_nonneg_right (hf n)

theorem sum_odd_consecutive_products (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * (i : ℤ) + 1) * (2 * (i : ℤ) + 3) = (n : ℤ) * (4 * (n : ℤ) ^ 2 + 6 * (n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem sum_two_pow_lt_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have := h n
  omega

theorem recurrence_sum_of_increments (a b : ℕ → ℝ) (h : ∀ n, a (n + 1) = a n + b n) : ∀ n, a n = a 0 + ∑ i ∈ Finset.range n, b i := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [h k, Finset.sum_range_succ, ih]
    ring

theorem recurrence_prod_of_ratios (a b : ℕ → ℝ) (h : ∀ n, a (n + 1) = b n * a n) : ∀ n, a n = a 0 * ∏ i ∈ Finset.range n, b i := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n, Finset.prod_range_succ, ih]
    ring

theorem recurrence_choose_three (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + n.choose 2) : ∀ n, a n = n.choose 3 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have h2 : (n+1).choose 3 = n.choose 2 + n.choose 3 := Nat.choose_succ_succ n 2
    rw [h n, ih, h2]
    omega

end FiniteSums
