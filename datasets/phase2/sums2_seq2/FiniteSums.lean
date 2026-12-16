import Mathlib

namespace FiniteSums

theorem geom_sum_succ_eq_one_add_mul (R : Type*) [CommRing R] (x : R) (n : ℕ) : ∑ i ∈ Finset.range (n + 1), x ^ i = 1 + x * ∑ i ∈ Finset.range n, x ^ i := by
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  simp [pow_succ, mul_comm]

theorem sum_Icc_recip_mul_succ (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / ((i : ℝ) * ((i : ℝ) + 1)) = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    have h : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

theorem arith_sum_explicit (a d : ℝ) (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (a + (i : ℝ) * d) = (n : ℝ) * (2 * a + ((n : ℝ) - 1) * d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem recurrence_fib_general_solution (a : ℕ → ℤ) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, a (n + 1) = a 0 * (Nat.fib n : ℤ) + a 1 * (Nat.fib (n + 1) : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp
    · have h0 := h 0
      norm_num at h0
      show a 2 = a 0 * (Nat.fib 1 : ℤ) + a 1 * (Nat.fib 2 : ℤ)
      have f1 : Nat.fib 1 = 1 := rfl
      have f2 : Nat.fib 2 = 1 := rfl
      rw [h0, f1, f2]
      push_cast
      ring
    · have A : a (n+2) = a 0 * (Nat.fib (n+1) : ℤ) + a 1 * (Nat.fib (n+2) : ℤ) :=
        ih (n+1) (by omega)
      have B : a (n+1) = a 0 * (Nat.fib n : ℤ) + a 1 * (Nat.fib (n+1) : ℤ) :=
        ih n (by omega)
      have C : a (n+3) = a (n+2) + a (n+1) := h (n+1)
      have e1 : (Nat.fib (n+2) : ℤ) = (Nat.fib n : ℤ) + (Nat.fib (n+1) : ℤ) := by
        exact_mod_cast Nat.fib_add_two
      have e2 : (Nat.fib (n+3) : ℤ) = (Nat.fib (n+1) : ℤ) + (Nat.fib (n+2) : ℤ) := by
        exact_mod_cast Nat.fib_add_two
      show a (n+3) = a 0 * (Nat.fib (n+2) : ℤ) + a 1 * (Nat.fib (n+3) : ℤ)
      rw [C, A, B, e2, e1]
      ring

theorem sum_sq_mul_two_pow_int (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℤ) ^ 2 * 2 ^ i = ((n : ℤ) ^ 2 - 4 * (n : ℤ) + 6) * 2 ^ n - 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem pow_three_halves_le_fib (n : ℕ) : ((3 : ℝ) / 2) ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · have f2 : Nat.fib 2 = 1 := rfl
      show ((3:ℝ)/2)^0 ≤ (Nat.fib 2 : ℝ)
      rw [f2]
      norm_num
    · have f3 : Nat.fib 3 = 2 := rfl
      show ((3:ℝ)/2)^1 ≤ (Nat.fib 3 : ℝ)
      rw [f3]
      norm_num
    · have A : ((3:ℝ)/2)^(n+1) ≤ (Nat.fib (n+2+1) : ℝ) := ih (n+1) (by omega)
      have B : ((3:ℝ)/2)^n ≤ (Nat.fib (n+2) : ℝ) := ih n (by omega)
      have e : Nat.fib (n+2+2) = Nat.fib (n+2) + Nat.fib (n+2+1) := Nat.fib_add_two
      have e' : (Nat.fib (n+2+2) : ℝ) = (Nat.fib (n+2) : ℝ) + (Nat.fib (n+2+1) : ℝ) := by
        exact_mod_cast e
      have hp : (0:ℝ) ≤ ((3 : ℝ) / 2) ^ n := by positivity
      have e3 : ((3 : ℝ) / 2) ^ (n + 1) = ((3 : ℝ) / 2) ^ n * (3/2) := by
        rw [pow_succ]
      have e2 : ((3 : ℝ) / 2) ^ (n + 2) = ((3 : ℝ) / 2) ^ n * (9/4) := by
        rw [pow_succ, pow_succ]; ring
      show ((3:ℝ)/2)^(n+2) ≤ (Nat.fib (n+2+2) : ℝ)
      rw [e', e2]
      rw [e3] at A
      linarith

theorem sum_three_consecutive_product_four_mul (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i + 1) * (i + 2) * (i + 3) = n * (n + 1) * (n + 2) * (n + 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem fib_add_three_eq (n : ℕ) : Nat.fib (n + 3) = 2 * Nat.fib (n + 1) + Nat.fib n := by
  rw [Nat.fib_add_two (n := n + 1), Nat.fib_add_two (n := n)]
  ring

theorem geom_sum_lt_inv_one_sub (r : ℝ) (h0 : 0 < r) (h1 : r < 1) (n : ℕ) : ∑ i ∈ Finset.range n, r ^ i < 1 / (1 - r) := by
  have hs : 0 < 1 - r := by linarith
  have h : ∑ i ∈ Finset.range n, r ^ i = (1 - r ^ n) / (1 - r) := by
    rw [geom_sum_eq (ne_of_lt h1) n]
    have e1 : r ^ n - 1 = -(1 - r ^ n) := by ring
    have e2 : r - 1 = -(1 - r) := by ring
    rw [e1, e2, neg_div_neg_eq]
  rw [h]
  have hp := pow_pos h0 n
  apply div_lt_div_of_pos_right _ hs
  linarith

theorem prod_three_gap_ratio (n : ℕ) : ∏ i ∈ Finset.range n, (((i : ℝ) + 3) / ((i : ℝ) + 1)) = ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    have h : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

theorem sum_fib_even_index (n : ℕ) : ∑ i ∈ Finset.range (n + 1), Nat.fib (2 * i) + 1 = Nat.fib (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : Nat.fib (2*(n+1)+1) = Nat.fib (2*n+1) + Nat.fib (2*n+2) := by
      have := Nat.fib_add_two (n := 2*n+1)
      rw [show 2*(n+1)+1 = 2*n+1+2 by ring]
      exact this
    have e2 : 2*(n+1) = 2*n+2 := by ring
    rw [Finset.sum_range_succ, e, e2]
    omega

theorem sum_range_choose_add_one (n : ℕ) : ∑ i ∈ Finset.range n, n.choose i + 1 = 2 ^ n := by
  have h := Nat.sum_range_choose n
  rw [Finset.sum_range_succ, Nat.choose_self] at h
  exact h

theorem fib_add_six_eq (n : ℕ) : Nat.fib (n + 6) = 4 * Nat.fib (n + 3) + Nat.fib n := by
  have h0 : Nat.fib (n+2) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
  have h1 : Nat.fib (n+3) = Nat.fib (n+1) + Nat.fib (n+2) := Nat.fib_add_two (n := n+1)
  have h2 : Nat.fib (n+4) = Nat.fib (n+2) + Nat.fib (n+3) := Nat.fib_add_two (n := n+2)
  have h3 : Nat.fib (n+5) = Nat.fib (n+3) + Nat.fib (n+4) := Nat.fib_add_two (n := n+3)
  have h4 : Nat.fib (n+6) = Nat.fib (n+4) + Nat.fib (n+5) := Nat.fib_add_two (n := n+4)
  omega

theorem sin_half_mul_sum_cos (x : ℝ) (n : ℕ) : 2 * Real.sin (x / 2) * ∑ i ∈ Finset.range n, Real.cos ((2 * (i : ℝ) + 1) * x / 2) = Real.sin ((n : ℝ) * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : ((n+1:ℕ):ℝ) * x = (2*(n:ℝ)+1)*x/2 + x/2 := by push_cast; ring
    have h2 : (n:ℝ)*x = (2*(n:ℝ)+1)*x/2 - x/2 := by ring
    have h3 : Real.sin ((n:ℝ)*x) = Real.sin ((2*(n:ℝ)+1)*x/2 - x/2) := by
      rw [← h2]
    rw [h1, h3, Real.sin_sub, Real.sin_add]
    ring

theorem sum_succ_mul_succ_factorial_add_one (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) * (i + 1).factorial + 1 = (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ (n+1)]
    nlinarith [ih]

theorem recurrence_fib_shift_one_one (a : ℕ → ℕ) (h0 : a 0 = 1) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, a n = Nat.fib (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · rw [h0]; rfl
    · rw [h1]; rfl
    · have A : a (n+1) = Nat.fib (n+1+1) := ih (n+1) (by omega)
      have B : a n = Nat.fib (n+1) := ih n (by omega)
      have e : Nat.fib (n+1+2) = Nat.fib (n+1) + Nat.fib (n+1+1) := Nat.fib_add_two
      rw [h n, A, B]
      show _ = Nat.fib (n+1+2)
      rw [e]
      omega

theorem sum_Icc_mul_factorial_add_one (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, i * i.factorial + 1 = (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.factorial_succ (n+1)]
    nlinarith [ih]

theorem sum_three_consecutive_product_int (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i : ℤ) * ((i : ℤ) + 1) * ((i : ℤ) + 2) = ((n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) + 1) * ((n : ℤ) + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem prod_fermat_numbers_add_one (n : ℕ) : (∏ i ∈ Finset.range n, (2 ^ (2 ^ i) + 1)) + 1 = 2 ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (2:ℕ) ^ (2 ^ (n + 1)) = ((2:ℕ) ^ (2 ^ n)) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [Finset.prod_range_succ, e]
    generalize (2:ℕ) ^ (2 ^ n) = x at ih ⊢
    rw [← ih]
    ring

theorem recurrence_half_add_one_le_two (a : ℕ → ℝ) (h0 : a 0 ≤ 2) (h : ∀ n, a (n + 1) = a n / 2 + 1) : ∀ n, a n ≤ 2 := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [h n]
    linarith

theorem recurrence_add_recip_product (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) : ∀ n, a n = (n : ℝ) / ((n : ℝ) + 1) := by
  intro n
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

theorem sum_mul_two_pow_int (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℤ) * 2 ^ i = ((n : ℤ) - 2) * 2 ^ n + 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem fibonacci_recurrence_eq_fib (a : ℕ → ℕ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, a n = Nat.fib n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · rw [h0]; rfl
    · rw [h1]; rfl
    · have A : a (n+1) = Nat.fib (n+1) := ih (n+1) (by omega)
      have B : a n = Nat.fib n := ih n (by omega)
      rw [h n, A, B, Nat.fib_add_two]
      omega

theorem recurrence_recip_one_add (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n / (1 + a n)) : ∀ n, a n = 1 / ((n : ℝ) + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    push_cast
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp <;> ring

theorem sum_Icc_one_hundred : ∑ i ∈ Finset.Icc 1 100, i = 5050 := by
  decide +kernel

theorem six_dvd_cube_add_five_mul (n : ℤ) : (6 : ℤ) ∣ n ^ 3 + 5 * n := by
  rw [Int.dvd_iff_emod_eq_zero]
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;>
    simp [pow_succ, Int.add_emod, Int.mul_emod, h]

theorem strictAnti_of_arith_recurrence (a : ℕ → ℝ) (d : ℝ) (hd : d < 0) (h : ∀ n, a (n + 1) = a n + d) : StrictAnti a := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [h n]
  linarith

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

theorem prod_one_sub_inv_succ_succ (n : ℕ) : ∏ i ∈ Finset.range n, (1 - 1 / ((i : ℝ) + 2)) = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

theorem sum_four_pow_nat (n : ℕ) : 3 * ∑ i ∈ Finset.range n, 4 ^ i + 1 = 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith [ih]

theorem sum_fib_odd_index (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (2 * i + 1) = Nat.fib (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e2 : 2*(n+1) = 2*n+2 := by ring
    rw [Finset.sum_range_succ, ih, e2, Nat.fib_add_two]

end FiniteSums
