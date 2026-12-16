import Mathlib

namespace FiniteSums

theorem sum_mod_two_range (n : ℕ) : ∑ i ∈ Finset.range n, i % 2 = n / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    omega

theorem geom_sum_even_powers_mul (x : ℝ) (n : ℕ) : (∑ i ∈ Finset.range n, x ^ (2 * i)) * (1 - x ^ 2) = 1 - x ^ (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have h : 2 * (n + 1) = 2 * n + 2 := by ring
    rw [h]
    ring

theorem tendsto_geom_sum_half : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i) Filter.atTop (nhds 2) := by
  exact hasSum_geometric_two.tendsto_sum_nat

theorem recurrence_div_succ_factorial (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = a n / ((n : ℝ) + 1)) (n : ℕ) : a n * (Nat.factorial n : ℝ) = a 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n, Nat.factorial_succ]
    push_cast
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [← ih]
    field_simp

theorem recurrence_second_order_three_pow_sub_one (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 2) (h : ∀ n, a (n + 2) = 4 * a (n + 1) - 3 * a n) (n : ℕ) : a n = 3 ^ n - 1 := by
  have key : ∀ n : ℕ, a n = 3 ^ n - 1 ∧ a (n + 1) = 3 ^ (n + 1) - 1 := by
    intro n
    induction n with
    | zero => 
      constructor
      · simp [h0]
      · norm_num [h1]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h2 := h n
      show a (n + 2) = 3 ^ (n + 1 + 1) - 1
      rw [h2, ih.1, ih.2]
      ring
  exact (key n).1

theorem six_dvd_triple_consecutive_product (n : ℤ) : (6 : ℤ) ∣ n * (n + 1) * (n + 2) := by
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rw [Int.dvd_iff_emod_eq_zero]
  rcases h with h | h | h | h | h | h <;>
    simp [Int.mul_emod, Int.add_emod, h]

theorem recurrence_double_root_general (a : ℕ → ℝ) (p : ℝ) (h : ∀ n, a (n + 2) = 2 * p * a (n + 1) - p ^ 2 * a n) (n : ℕ) : p * a n = p ^ n * (p * a 0 + (n : ℝ) * (a 1 - p * a 0)) := by
  have key : ∀ n : ℕ, p * a n = p ^ n * (p * a 0 + (n : ℝ) * (a 1 - p * a 0)) ∧
      p * a (n + 1) = p ^ (n + 1) * (p * a 0 + ((n + 1 : ℕ) : ℝ) * (a 1 - p * a 0)) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp
      · norm_num
        try ring
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h2 : a (n + 1 + 1) = 2 * p * a (n + 1) - p ^ 2 * a n := h n
      rw [h2]
      have ih1 := ih.1
      have ih2 := ih.2
      push_cast at ih1 ih2 ⊢
      linear_combination (2 * p) * ih2 - p ^ 2 * ih1
  exact (key n).1

theorem fib_sq_add_mul (n : ℕ) : Nat.fib (n + 2) ^ 2 = Nat.fib (n + 1) ^ 2 + Nat.fib n * Nat.fib (n + 3) := by
  have h2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have h3 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  rw [h3, h2]
  ring

theorem summable_geometric_recurrence (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ n, a (n + 1) = r * a n) : Summable a := by
  have key : ∀ n, a n = a 0 * r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [h n, ih]
      ring
  have : a = fun n => a 0 * r ^ n := funext key
  rw [this]
  exact (summable_geometric_of_abs_lt_one hr).mul_left (a 0)

theorem sum_sqrt_telescoping (n : ℕ) : ∑ i ∈ Finset.range n, (Real.sqrt ((i : ℝ) + 1) - Real.sqrt (i : ℝ)) = Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_choose_add_two_two (n : ℕ) : ∑ i ∈ Finset.range n, Nat.choose (i + 2) 2 = Nat.choose (n + 2) 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : Nat.choose (n + 3) 3 = Nat.choose (n + 2) 2 + Nat.choose (n + 2) 3 :=
      Nat.choose_succ_succ' (n + 2) 2
    have e : n + 1 + 2 = n + 3 := by omega
    rw [e]
    omega

theorem fib_add_four_add_fib (n : ℕ) : Nat.fib (n + 4) + Nat.fib n = 3 * Nat.fib (n + 2) := by
  have h1 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have h2 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have h3 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
  omega

theorem recurrence_two_pow_sub_one (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 3 * a (n + 1) - 2 * a n) (n : ℕ) : a n = 2 ^ n - 1 := by
  have key : ∀ n : ℕ, a n = 2 ^ n - 1 ∧ a (n + 1) = 2 ^ (n + 1) - 1 := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [h0]
      · norm_num [h1]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h2 := h n
      show a (n + 2) = 2 ^ (n + 1 + 1) - 1
      rw [h2, ih.1, ih.2]
      ring
  exact (key n).1

theorem alternating_sum_succ_range_two_mul (n : ℕ) : ∑ i ∈ Finset.range (2 * n), ((-1 : ℤ) ^ i * ((i : ℤ) + 1)) = -(n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hp : ((-1 : ℤ) ^ (2 * n)) = 1 := by
      rw [pow_mul]; simp
    rw [pow_succ, hp]
    push_cast
    ring

theorem nine_dvd_four_pow_add_fifteen_mul_sub_one (n : ℕ) : (9 : ℤ) ∣ 4 ^ n + 15 * (n : ℤ) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨4 * k - 5 * (n : ℤ) + 2, ?_⟩
    rw [pow_succ]
    push_cast
    linarith

theorem sum_choose_add_diagonal (m n : ℕ) : ∑ i ∈ Finset.range (n + 1), Nat.choose (m + i) i = Nat.choose (m + n + 1) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h := Nat.choose_succ_succ' (m + n + 1) n
    have e1 : m + (n + 1) = m + n + 1 := by omega
    rw [e1]
    omega

theorem recurrence_factorial (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = (n + 1) * a n) (n : ℕ) : a n = Nat.factorial n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih, Nat.factorial_succ]

theorem arithmetic_sequence_injective (a : ℕ → ℝ) (d : ℝ) (hd : d ≠ 0) (h : ∀ n, a (n + 1) = a n + d) : Function.Injective a := by
  have key : ∀ n : ℕ, a n = a 0 + (n : ℝ) * d := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [h n, ih]
      push_cast
      ring
  intro m n hmn
  rw [key m, key n] at hmn
  have h1 : (m : ℝ) * d = (n : ℝ) * d := by linarith
  have h2 : (m : ℝ) = (n : ℝ) := mul_right_cancel₀ hd h1
  exact_mod_cast h2

theorem geom_sum_mul_one_sub (a r : ℝ) (n : ℕ) : (∑ i ∈ Finset.range n, a * r ^ i) * (1 - r) = a * (1 - r ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    ring

theorem recurrence_ratio_inv_succ (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = ((n : ℝ) + 1) / ((n : ℝ) + 2) * a n) (n : ℕ) : a n = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    push_cast
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    have h3 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
    have e : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
    rw [e]
    field_simp

theorem geom_sum_four_nat (n : ℕ) : 3 * ∑ i ∈ Finset.range n, 4 ^ i + 1 = 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

theorem sum_range_reflect_sub_nat (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), (n - i) = n * (n + 1) := by
  have h := Finset.sum_range_reflect (fun i => i) (n + 1)
  have h2 := Finset.sum_range_id_mul_two (n + 1)
  have e : ∑ i ∈ Finset.range (n + 1), (n - i) = ∑ j ∈ Finset.range (n + 1), j := by
    simpa only [Nat.add_sub_cancel] using h
  rw [e, mul_comm, h2, Nat.add_sub_cancel, mul_comm]

theorem recurrence_harmonic_sum (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 1 / ((n : ℝ) + 1)) (n : ℕ) : a n = ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih, Finset.sum_range_succ]

theorem tsum_geometric_sequence (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ n, a (n + 1) = r * a n) : ∑' n : ℕ, a n = a 0 / (1 - r) := by
  have key : ∀ n, a n = a 0 * r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [h n, ih]
      ring
  have : a = fun n => a 0 * r ^ n := funext key
  rw [this]
  rw [tsum_mul_left, tsum_geometric_of_abs_lt_one hr]
  simp [div_eq_mul_inv]

theorem recurrence_add_succ_cube (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n + 1) ^ 3) (n : ℕ) : 4 * a n = n ^ 2 * (n + 1) ^ 2 := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, mul_add, ih]
    ring

theorem sum_arith_nat_two_mul (a d n : ℕ) : 2 * ∑ i ∈ Finset.range n, (a + d * i) + d * n = n * (2 * a + d * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [ih]

lemma telescoping_inv_sub_inv_closed (n : ℕ) : ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) = 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have e : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
    rw [e]
    ring

theorem tendsto_telescoping_inv_sub_inv : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2))) Filter.atTop (nhds 1) := by
  have h : (fun n : ℕ => ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2))) = fun n : ℕ => 1 - 1 / ((n : ℝ) + 1) := by
    funext n
    exact telescoping_inv_sub_inv_closed n
  rw [h]
  have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using h2

theorem sixty_four_dvd_nine_pow_sub_linear (n : ℕ) : (64 : ℤ) ∣ 9 ^ n - 8 * (n : ℤ) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨9 * k + (n : ℤ), ?_⟩
    rw [pow_succ]
    push_cast
    linarith

theorem sum_Icc_cubes_closed_form (n : ℕ) : 4 * ∑ i ∈ Finset.Icc 1 n, i ^ 3 = n ^ 2 * (n + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

theorem tsum_succ_mul_geometric_half : ∑' n : ℕ, ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n = 4 := by
  have h1 : HasSum (fun n : ℕ => (n : ℝ) * (1 / 2 : ℝ) ^ n) ((1 / 2 : ℝ) / (1 - 1 / 2) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by
      rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]
      norm_num)
  have h2 : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := hasSum_geometric_two
  have h3 := h1.add h2
  have e : (fun n : ℕ => (n : ℝ) * (1 / 2 : ℝ) ^ n + (1 / 2 : ℝ) ^ n) = fun n : ℕ => ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n := by
    funext n
    ring
  rw [e] at h3
  rw [h3.tsum_eq]
  norm_num

theorem alternating_sum_odd_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n + 1), ((-1 : ℤ) ^ i) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hp : ((-1 : ℤ) ^ (2 * n)) = 1 := by
      rw [pow_mul]; simp
    simp only [pow_succ, hp]
    ring

theorem recurrence_inv_two_sub (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 1 / (2 - a n)) (n : ℕ) : a n = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    push_cast
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have e1 : 2 - (n : ℝ) / ((n : ℝ) + 1) = ((n : ℝ) + 2) / ((n : ℝ) + 1) := by
      field_simp
      ring
    have e2 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
    rw [e1, one_div_div, e2]

end FiniteSums
