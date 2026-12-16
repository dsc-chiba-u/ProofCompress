import Mathlib

namespace FiniteSums

theorem geom_sum_succ_eq_one_add_mul (R : Type*) [CommRing R] (x : R) (n : ℕ) : ∑ i ∈ Finset.range (n + 1), x ^ i = 1 + x * ∑ i ∈ Finset.range n, x ^ i := by rw [geom_sum_succ, add_comm]

theorem sum_Icc_recip_mul_succ (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / ((i : ℝ) * ((i : ℝ) + 1)) = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    field_simp
    ring

theorem arith_sum_explicit (a d : ℝ) (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (a + (i : ℝ) * d) = (n : ℝ) * (2 * a + ((n : ℝ) - 1) * d) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem recurrence_fib_general_solution (a : ℕ → ℤ) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, a (n + 1) = a 0 * (Nat.fib n : ℤ) + a 1 * (Nat.fib (n + 1) : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp
    · have := h 0
      simp at *
      linarith
    · have e1 : (Nat.fib (n+1+1) : ℤ) = Nat.fib n + Nat.fib (n+1) := mod_cast Nat.fib_add_two
      have e2 : (Nat.fib (n+1+2) : ℤ) = Nat.fib (n+1) + Nat.fib (n+1+1) := mod_cast Nat.fib_add_two
      show a (n+1+2) = a 0 * Nat.fib (n+1+1) + a 1 * Nat.fib (n+1+2)
      linear_combination h (n+1) + ih (n+1) (by omega) + ih n (by omega) - a 0 * e1 - a 1 * e2

theorem sum_sq_mul_two_pow_int (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℤ) ^ 2 * 2 ^ i = ((n : ℤ) ^ 2 - 4 * (n : ℤ) + 6) * 2 ^ n - 6 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem pow_three_halves_le_fib (n : ℕ) : ((3 : ℝ) / 2) ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · norm_num [Nat.fib_add_two]
    · norm_num [Nat.fib_add_two]
    · have A : ((3:ℝ)/2)^(n+1) ≤ (Nat.fib (n+2+1) : ℝ) := ih (n+1) (by omega)
      have B : ((3:ℝ)/2)^n ≤ (Nat.fib (n+2) : ℝ) := ih n (by omega)
      have e : (Nat.fib (n+2+2) : ℝ) = Nat.fib (n+2) + Nat.fib (n+2+1) := by
        exact_mod_cast Nat.fib_add_two
      have hp : (0:ℝ) ≤ ((3 : ℝ) / 2) ^ n := by positivity
      show ((3:ℝ)/2)^(n+2) ≤ (Nat.fib (n+2+2) : ℝ)
      rw [e, pow_succ, pow_succ]
      rw [pow_succ] at A
      linarith

theorem sum_three_consecutive_product_four_mul (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i + 1) * (i + 2) * (i + 3) = n * (n + 1) * (n + 2) * (n + 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem fib_add_three_eq (n : ℕ) : Nat.fib (n + 3) = 2 * Nat.fib (n + 1) + Nat.fib n := by
  rw [Nat.fib_add_two, Nat.fib_add_two]
  ring

theorem geom_sum_lt_inv_one_sub (r : ℝ) (h0 : 0 < r) (h1 : r < 1) (n : ℕ) : ∑ i ∈ Finset.range n, r ^ i < 1 / (1 - r) := by
  rw [geom_sum_eq h1.ne n, ← neg_div_neg_eq, neg_sub, neg_sub]
  exact div_lt_div_of_pos_right (by linarith [pow_pos h0 n]) (by linarith)

theorem prod_three_gap_ratio (n : ℕ) : ∏ i ∈ Finset.range n, (((i : ℝ) + 3) / ((i : ℝ) + 1)) = ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp
    ring

theorem sum_fib_even_index (n : ℕ) : ∑ i ∈ Finset.range (n + 1), Nat.fib (2 * i) + 1 = Nat.fib (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, show 2*(n+1)+1 = 2*n+1+2 by ring, Nat.fib_add_two, show 2*(n+1) = 2*n+1+1 by ring]
    omega

theorem sum_range_choose_add_one (n : ℕ) : ∑ i ∈ Finset.range n, n.choose i + 1 = 2 ^ n := by rw [← Nat.sum_range_choose, Finset.sum_range_succ, Nat.choose_self]

theorem fib_add_six_eq (n : ℕ) : Nat.fib (n + 6) = 4 * Nat.fib (n + 3) + Nat.fib n := by
  simp only [Nat.fib_add_two]
  ring

theorem sin_half_mul_sum_cos (x : ℝ) (n : ℕ) : 2 * Real.sin (x / 2) * ∑ i ∈ Finset.range n, Real.cos ((2 * (i : ℝ) + 1) * x / 2) = Real.sin ((n : ℝ) * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, show ((n+1:ℕ):ℝ) * x = (2*(n:ℝ)+1)*x/2 + x/2 by push_cast; ring, show (n:ℝ)*x = (2*(n:ℝ)+1)*x/2 - x/2 by ring, Real.sin_sub, Real.sin_add]
    ring

theorem sum_succ_mul_succ_factorial_add_one (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) * (i + 1).factorial + 1 = (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ (n+1)]
    nlinarith

theorem recurrence_fib_shift_one_one (a : ℕ → ℕ) (h0 : a 0 = 1) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, a n = Nat.fib (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp [h0]
    · simp [h1]
    · rw [h, ih (n+1) (by omega), ih n (by omega), Nat.fib_add_two (n := n+1)]
      omega

theorem sum_Icc_mul_factorial_add_one (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, i * i.factorial + 1 = (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.factorial_succ (n+1)]
    nlinarith

theorem sum_three_consecutive_product_int (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i : ℤ) * ((i : ℤ) + 1) * ((i : ℤ) + 2) = ((n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) + 1) * ((n : ℤ) + 2) := by
  induction n <;> simp_all [Finset.sum_range_succ, mul_add] <;> ring

theorem prod_fermat_numbers_add_one (n : ℕ) : (∏ i ∈ Finset.range n, (2 ^ (2 ^ i) + 1)) + 1 = 2 ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, pow_succ, pow_mul, ← ih]
    ring

theorem recurrence_half_add_one_le_two (a : ℕ → ℝ) (h0 : a 0 ≤ 2) (h : ∀ n, a (n + 1) = a n / 2 + 1) : ∀ n, a n ≤ 2 := fun n => n.rec h0 fun n ih => by linarith [h n]

theorem recurrence_add_recip_product (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) : ∀ n, a n = (n : ℝ) / ((n : ℝ) + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    push_cast
    field_simp
    ring

theorem sum_mul_two_pow_int (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℤ) * 2 ^ i = ((n : ℤ) - 2) * 2 ^ n + 2 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem fibonacci_recurrence_eq_fib (a : ℕ → ℕ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, a n = Nat.fib n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · exact h0
    · exact h1
    · rw [h n, ih n (by omega), ih (n+1) (by omega), Nat.fib_add_two, add_comm]

theorem recurrence_recip_one_add (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n / (1 + a n)) : ∀ n, a n = 1 / ((n : ℝ) + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih]
    push_cast
    field_simp <;> ring

theorem sum_Icc_one_hundred : ∑ i ∈ Finset.Icc 1 100, i = 5050 := rfl

theorem six_dvd_cube_add_five_mul (n : ℤ) : (6 : ℤ) ∣ n ^ 3 + 5 * n := by
  rw [Int.dvd_iff_emod_eq_zero]
  rcases (by omega : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5) with h | h | h | h | h | h <;>
    simp [pow_succ, Int.add_emod, Int.mul_emod, h]

theorem strictAnti_of_arith_recurrence (a : ℕ → ℝ) (d : ℝ) (hd : d < 0) (h : ∀ n, a (n + 1) = a n + d) : StrictAnti a := strictAnti_nat_of_succ_lt fun n => by linarith [h n]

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
  | succ k ih => rw [← add_assoc, h, ih]; push_cast; ring

theorem prod_one_sub_inv_succ_succ (n : ℕ) : ∏ i ∈ Finset.range n, (1 - 1 / ((i : ℝ) + 2)) = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp <;> ring

theorem sum_four_pow_nat (n : ℕ) : 3 * ∑ i ∈ Finset.range n, 4 ^ i + 1 = 4 ^ n := by
  induction n <;> simp [Finset.sum_range_succ, pow_succ] at * <;> omega

theorem sum_fib_odd_index (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (2 * i + 1) = Nat.fib (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, mul_add, mul_one, Nat.fib_add_two]

end FiniteSums
