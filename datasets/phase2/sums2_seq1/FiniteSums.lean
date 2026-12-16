import Mathlib

namespace FiniteSums

theorem recurrence_fib_shift_one_one (a : ℕ → ℕ) (h0 : a 0 = 1) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, a n = Nat.fib (n + 1) := by
  have key : ∀ n, a n = Nat.fib (n + 1) ∧ a (n + 1) = Nat.fib (n + 2) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [h0]; decide
      · rw [h1]; decide
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [h n, ih.1, ih.2]
      have : Nat.fib (n + 1 + 2) = Nat.fib (n + 1) + Nat.fib (n + 1 + 1) := Nat.fib_add_two
      rw [this]
      rw [add_comm]
  intro n
  exact (key n).1

theorem pow_three_halves_le_fib (n : ℕ) : ((3 : ℝ) / 2) ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  have key : ∀ n : ℕ, ((3 : ℝ) / 2) ^ n ≤ (Nat.fib (n + 2) : ℝ) ∧ ((3 : ℝ) / 2) ^ (n + 1) ≤ (Nat.fib (n + 3) : ℝ) := by
    intro n
    induction n with
    | zero =>
      have h2 : Nat.fib 2 = 1 := by decide
      have h3 : Nat.fib 3 = 2 := by decide
      simp only [zero_add, pow_zero, pow_one, h2, h3]
      norm_num
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hf : Nat.fib (n + 1 + 3) = Nat.fib (n + 2) + Nat.fib (n + 3) :=
        Nat.fib_add_two (n := n + 2)
      have hc : (Nat.fib (n + 1 + 3) : ℝ) = (Nat.fib (n + 2) : ℝ) + (Nat.fib (n + 3) : ℝ) := by
        rw [hf]; push_cast; ring
      rw [hc]
      have hp : 0 < ((3 : ℝ) / 2) ^ n := by positivity
      have e : ((3 : ℝ) / 2) ^ (n + 1 + 1) = ((3 : ℝ) / 2) ^ n * (9 / 4) := by ring
      have e2 : ((3 : ℝ) / 2) ^ (n + 1) = ((3 : ℝ) / 2) ^ n * (3 / 2) := by ring
      have i1 := ih.1
      have i2 := ih.2
      rw [e2] at i2
      rw [e]
      linarith
  exact (key n).1

theorem strictAnti_of_arith_recurrence (a : ℕ → ℝ) (d : ℝ) (hd : d < 0) (h : ∀ n, a (n + 1) = a n + d) : StrictAnti a := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [h n]
  linarith

theorem sum_Icc_one_hundred : ∑ i ∈ Finset.Icc 1 100, i = 5050 := by
  decide

theorem fib_add_three_eq (n : ℕ) : Nat.fib (n + 3) = 2 * Nat.fib (n + 1) + Nat.fib n := by
  have h1 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two (n := n + 1)
  have h2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two (n := n)
  omega

theorem sum_three_consecutive_product_four_mul (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i + 1) * (i + 2) * (i + 3) = n * (n + 1) * (n + 2) * (n + 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem prod_fermat_numbers_add_one (n : ℕ) : (∏ i ∈ Finset.range n, (2 ^ (2 ^ i) + 1)) + 1 = 2 ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, pow_succ, pow_mul]
    generalize (∏ i ∈ Finset.range n, (2 ^ (2 ^ i) + 1)) = P at ih ⊢
    rw [← ih]
    ring

theorem geom_sum_lt_inv_one_sub (r : ℝ) (h0 : 0 < r) (h1 : r < 1) (n : ℕ) : ∑ i ∈ Finset.range n, r ^ i < 1 / (1 - r) := by
  have h := geom_sum_mul_neg r n
  have hp : 0 < r ^ n := pow_pos h0 n
  have hr : 0 < 1 - r := by linarith
  rw [lt_div_iff₀ hr]
  rw [h]
  linarith

theorem sum_fib_odd_index (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (2 * i + 1) = Nat.fib (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have : 2 * (n + 1) = 2 * n + 2 := by ring
    rw [this]
    exact (Nat.fib_add_two).symm

theorem sum_fib_even_index (n : ℕ) : ∑ i ∈ Finset.range (n + 1), Nat.fib (2 * i) + 1 = Nat.fib (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have e1 : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    have e2 : 2 * (n + 1) + 1 = 2 * n + 1 + 2 := by ring
    have hf : Nat.fib (2 * n + 1 + 2) = Nat.fib (2 * n + 1) + Nat.fib (2 * n + 1 + 1) :=
      Nat.fib_add_two
    rw [e2, e1]
    omega

theorem recurrence_fib_general_solution (a : ℕ → ℤ) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, a (n + 1) = a 0 * (Nat.fib n : ℤ) + a 1 * (Nat.fib (n + 1) : ℤ) := by
  have key : ∀ n, a (n + 1) = a 0 * (Nat.fib n : ℤ) + a 1 * (Nat.fib (n + 1) : ℤ) ∧
      a (n + 2) = a 0 * (Nat.fib (n + 1) : ℤ) + a 1 * (Nat.fib (n + 2) : ℤ) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp
      · have := h 0
        have f2 : Nat.fib 2 = 1 := by decide
        simp [f2]
        linarith
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h1 := h (n + 1)
      have f1 : Nat.fib (n + 1 + 2) = Nat.fib (n + 1) + Nat.fib (n + 1 + 1) := Nat.fib_add_two
      have f1' : ((Nat.fib (n + 1 + 2) : ℕ) : ℤ) = (Nat.fib (n + 1) : ℤ) + (Nat.fib (n + 1 + 1) : ℤ) := by
        rw [f1]; push_cast; ring
      have f2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
      have f2' : ((Nat.fib (n + 2) : ℕ) : ℤ) = (Nat.fib n : ℤ) + (Nat.fib (n + 1) : ℤ) := by
        rw [f2]; push_cast; ring
      have i1 := ih.1
      have i2 := ih.2
      have e : n + 1 + 1 = n + 2 := rfl
      have e2 : n + 1 + 2 = n + 3 := rfl
      rw [e] at f1' ⊢
      rw [e2] at f1' h1 ⊢
      rw [e] at h1
      rw [h1, i1, i2]
      rw [f1']
      rw [f2']
      ring
  intro n
  exact (key n).1

theorem arith_sum_explicit (a d : ℝ) (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (a + (i : ℝ) * d) = (n : ℝ) * (2 * a + ((n : ℝ) - 1) * d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem recurrence_half_add_one_le_two (a : ℕ → ℝ) (h0 : a 0 ≤ 2) (h : ∀ n, a (n + 1) = a n / 2 + 1) : ∀ n, a n ≤ 2 := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [h n]
    linarith

theorem sin_half_mul_sum_cos (x : ℝ) (n : ℕ) : 2 * Real.sin (x / 2) * ∑ i ∈ Finset.range n, Real.cos ((2 * (i : ℝ) + 1) * x / 2) = Real.sin ((n : ℝ) * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have e1 : Real.sin (((n + 1 : ℕ) : ℝ) * x) = Real.sin ((2 * (n : ℝ) + 1) * x / 2 + x / 2) := by
      congr 1
      push_cast
      ring
    have e2 : Real.sin ((n : ℝ) * x) = Real.sin ((2 * (n : ℝ) + 1) * x / 2 - x / 2) := by
      congr 1
      ring
    rw [e1, e2, Real.sin_add, Real.sin_sub]
    ring

theorem fibonacci_recurrence_eq_fib (a : ℕ → ℕ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, a n = Nat.fib n := by
  have key : ∀ n, a n = Nat.fib n ∧ a (n + 1) = Nat.fib (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [h0]; decide
      · rw [h1]; decide
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [h n, ih.1, ih.2]
      have : Nat.fib (n + 1 + 1) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
      rw [this, add_comm]
  intro n
  exact (key n).1

theorem recurrence_recip_one_add (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n / (1 + a n)) : ∀ n, a n = 1 / ((n : ℝ) + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    push_cast
    have hx : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    have h1 : (n:ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n:ℝ) + 1 + 1 ≠ 0 := by positivity
    have h3 : (n:ℝ) + 2 ≠ 0 := by positivity
    field_simp <;> ring_nf

theorem prod_three_gap_ratio (n : ℕ) : ∏ i ∈ Finset.range n, (((i : ℝ) + 3) / ((i : ℝ) + 1)) = ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    have hx : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    have h1 : (n:ℝ) + 1 ≠ 0 := by positivity
    first
      | (field_simp; ring)
      | field_simp

theorem sum_Icc_recip_mul_succ (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / ((i : ℝ) * ((i : ℝ) + 1)) = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    have hx : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    have h1 : (n:ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n:ℝ) + 1 + 1 ≠ 0 := by positivity
    have h3 : (n:ℝ) + 2 ≠ 0 := by positivity
    first
      | (field_simp; ring)
      | field_simp

theorem sum_four_pow_nat (n : ℕ) : 3 * ∑ i ∈ Finset.range n, 4 ^ i + 1 = 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem sum_range_choose_add_one (n : ℕ) : ∑ i ∈ Finset.range n, n.choose i + 1 = 2 ^ n := by
  have h := Nat.sum_range_choose n
  rw [Finset.sum_range_succ, Nat.choose_self] at h
  exact h

theorem recurrence_add_recip_product (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) : ∀ n, a n = (n : ℝ) / ((n : ℝ) + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    push_cast
    have hx : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    have h1 : (n:ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n:ℝ) + 1 + 1 ≠ 0 := by positivity
    have h3 : (n:ℝ) + 2 ≠ 0 := by positivity
    first
      | (field_simp; ring)
      | field_simp

theorem sum_Icc_mul_factorial_add_one (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, i * i.factorial + 1 = (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have e : (n + 1 + 1).factorial = (n + 1 + 1) * (n + 1).factorial := Nat.factorial_succ (n + 1)
    rw [e]
    nlinarith [ih]

theorem sum_succ_mul_succ_factorial_add_one (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) * (i + 1).factorial + 1 = (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have e : (n + 1 + 1).factorial = (n + 1 + 1) * (n + 1).factorial := Nat.factorial_succ (n + 1)
    rw [e]
    nlinarith [ih]

theorem sum_mul_two_pow_int (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℤ) * 2 ^ i = ((n : ℤ) - 2) * 2 ^ n + 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem recurrence_add_succ_sq (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n + 1) ^ 2) : ∀ n, 6 * a n = n * (n + 1) * (2 * n + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, mul_add, ih]
    ring

theorem arith_recurrence_shift (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n k : ℕ) : a (n + k) = a n + (k : ℝ) * d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, h (n + k), ih]
    push_cast
    ring

theorem geom_sum_succ_eq_one_add_mul (R : Type*) [CommRing R] (x : R) (n : ℕ) : ∑ i ∈ Finset.range (n + 1), x ^ i = 1 + x * ∑ i ∈ Finset.range n, x ^ i := by
  rw [Finset.sum_range_succ']
  simp only [pow_succ, pow_zero]
  rw [← Finset.sum_mul]
  ring

theorem prod_one_sub_inv_succ_succ (n : ℕ) : ∏ i ∈ Finset.range n, (1 - 1 / ((i : ℝ) + 2)) = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    have hx : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    have h1 : (n:ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n:ℝ) + 1 + 1 ≠ 0 := by positivity
    have h3 : (n:ℝ) + 2 ≠ 0 := by positivity
    first
      | (field_simp; ring)
      | field_simp

theorem sum_sq_mul_two_pow_int (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℤ) ^ 2 * 2 ^ i = ((n : ℤ) ^ 2 - 4 * (n : ℤ) + 6) * 2 ^ n - 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_three_consecutive_product_int (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i : ℤ) * ((i : ℤ) + 1) * ((i : ℤ) + 2) = ((n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) + 1) * ((n : ℤ) + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem fib_add_six_eq (n : ℕ) : Nat.fib (n + 6) = 4 * Nat.fib (n + 3) + Nat.fib n := by
  have h0 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have h1 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two (n := n + 1)
  have h2 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two (n := n + 2)
  have h3 : Nat.fib (n + 5) = Nat.fib (n + 3) + Nat.fib (n + 4) := Nat.fib_add_two (n := n + 3)
  have h4 : Nat.fib (n + 6) = Nat.fib (n + 4) + Nat.fib (n + 5) := Nat.fib_add_two (n := n + 4)
  omega

theorem six_dvd_cube_add_five_mul (n : ℤ) : (6 : ℤ) ∣ n ^ 3 + 5 * n := by
  rw [Int.dvd_iff_emod_eq_zero]
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;>
    simp [h, pow_succ, Int.add_emod, Int.mul_emod]

end FiniteSums
