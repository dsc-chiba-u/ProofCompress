import Mathlib

namespace FiniteSums

theorem prod_three_gap_ratio (n : ℕ) : ∏ i ∈ Finset.range n, (((i : ℝ) + 3) / ((i : ℝ) + 1)) = ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp
    ring

theorem arith_recurrence_shift (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n k : ℕ) : a (n + k) = a n + (k : ℝ) * d := by
  induction k <;> simp [← add_assoc, h, *] <;> ring

theorem sum_four_pow_nat (n : ℕ) : 3 * ∑ i ∈ Finset.range n, 4 ^ i + 1 = 4 ^ n := by
  induction n <;> simp [Finset.sum_range_succ, pow_succ] <;> omega

theorem six_dvd_cube_add_five_mul (n : ℤ) : (6 : ℤ) ∣ n ^ 3 + 5 * n := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).1 (by
  push_cast
  generalize (n : ZMod 6) = x
  revert x
  decide)

theorem sum_three_consecutive_product_int (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i : ℤ) * ((i : ℤ) + 1) * ((i : ℤ) + 2) = ((n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) + 1) * ((n : ℤ) + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem recurrence_add_recip_product (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) : ∀ n, a n = (n : ℝ) / ((n : ℝ) + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih]
    push_cast
    field_simp
    ring

theorem recurrence_fib_shift_one_one (a : ℕ → ℕ) (h0 : a 0 = 1) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, a n = Nat.fib (n + 1) := fun
  | 0 => by simp [h0]
  | 1 => by simp [h1]
  | n + 2 => by
    have : Nat.fib (n + 2 + 1) = Nat.fib (n + 1) + Nat.fib (n + 1 + 1) := Nat.fib_add_two
    rw [h, recurrence_fib_shift_one_one a h0 h1 h (n + 1), recurrence_fib_shift_one_one a h0 h1 h n]
    omega

theorem fib_add_three_eq (n : ℕ) : Nat.fib (n + 3) = 2 * Nat.fib (n + 1) + Nat.fib n := by
  rw [show n + 3 = n + 1 + 2 by rfl, Nat.fib_add_two, Nat.fib_add_two (n := n)]
  omega

theorem geom_sum_lt_inv_one_sub (r : ℝ) (h0 : 0 < r) (h1 : r < 1) (n : ℕ) : ∑ i ∈ Finset.range n, r ^ i < 1 / (1 - r) := by
  rw [geom_sum_eq h1.ne, div_lt_iff_of_neg (by linarith), one_div, inv_mul_eq_div, ← neg_sub, neg_div, div_self (by linarith)]
  linarith [pow_pos h0 n]

theorem fibonacci_recurrence_eq_fib (a : ℕ → ℕ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, a n = Nat.fib n := fun n => match n with
  | 0 => by simp [h0]
  | 1 => by simp [h1]
  | n + 2 => by
    rw [h, fibonacci_recurrence_eq_fib a h0 h1 h (n + 1),
      fibonacci_recurrence_eq_fib a h0 h1 h n, Nat.fib_add_two, add_comm]

theorem sum_Icc_recip_mul_succ (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / ((i : ℝ) * ((i : ℝ) + 1)) = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    field_simp
    ring

theorem sum_succ_mul_succ_factorial_add_one (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) * (i + 1).factorial + 1 = (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ (n + 1), ← ih]
    ring

theorem sum_sq_mul_two_pow_int (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℤ) ^ 2 * 2 ^ i = ((n : ℤ) ^ 2 - 4 * (n : ℤ) + 6) * 2 ^ n - 6 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem recurrence_recip_one_add (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n / (1 + a n)) : ∀ n, a n = 1 / ((n : ℝ) + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih]
    push_cast
    field_simp <;> ring

theorem recurrence_half_add_one_le_two (a : ℕ → ℝ) (h0 : a 0 ≤ 2) (h : ∀ n, a (n + 1) = a n / 2 + 1) : ∀ n, a n ≤ 2 := fun n => n.rec h0 fun n _ => by linarith [h n]

theorem sin_half_mul_sum_cos (x : ℝ) (n : ℕ) : 2 * Real.sin (x / 2) * ∑ i ∈ Finset.range n, Real.cos ((2 * (i : ℝ) + 1) * x / 2) = Real.sin ((n : ℝ) * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, show (n:ℝ)*x = (2*n+1)*x/2 - x/2 by ring, show ((n+1:ℕ):ℝ)*x = (2*n+1)*x/2 + x/2 by push_cast; ring, Real.sin_sub, Real.sin_add]
    ring

theorem prod_one_sub_inv_succ_succ (n : ℕ) : ∏ i ∈ Finset.range n, (1 - 1 / ((i : ℝ) + 2)) = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp <;> ring

theorem pow_three_halves_le_fib (n : ℕ) : ((3 : ℝ) / 2) ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  have key : ∀ n : ℕ, ((3 : ℝ) / 2) ^ n ≤ (Nat.fib (n + 2) : ℝ) ∧ ((3 : ℝ) / 2) ^ (n + 1) ≤ (Nat.fib (n + 3) : ℝ) := by
    intro n
    induction n with
    | zero =>
      constructor <;> norm_num [show Nat.fib 2 = 1 by rfl, show Nat.fib 3 = 2 by rfl]
    | succ n ih =>
      have f : Nat.fib (n + 1 + 3) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
      have hx : (0 : ℝ) ≤ ((3 : ℝ) / 2) ^ n := by positivity
      have := ih.1
      have h2 := ih.2
      rw [pow_succ] at h2
      refine ⟨ih.2, ?_⟩
      rw [f, pow_succ, pow_succ]
      push_cast
      linarith
  exact (key n).1

theorem recurrence_add_succ_sq (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n + 1) ^ 2) : ∀ n, 6 * a n = n * (n + 1) * (2 * n + 1) := by
  intro n
  induction n <;> simp_all [mul_add] <;> ring

theorem prod_fermat_numbers_add_one (n : ℕ) : (∏ i ∈ Finset.range n, (2 ^ (2 ^ i) + 1)) + 1 = 2 ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, pow_succ, pow_mul, ← ih]
    ring

theorem sum_range_choose_add_one (n : ℕ) : ∑ i ∈ Finset.range n, n.choose i + 1 = 2 ^ n := by rw [← Nat.sum_range_choose, Finset.sum_range_succ, Nat.choose_self]

theorem sum_fib_odd_index (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (2 * i + 1) = Nat.fib (2 * n) := by
  induction n <;> simp [Finset.sum_range_succ, *, mul_add, Nat.fib_add_two]

theorem sum_fib_even_index (n : ℕ) : ∑ i ∈ Finset.range (n + 1), Nat.fib (2 * i) + 1 = Nat.fib (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, show 2*(n+1)+1 = 2*n+1+2 by ring, Nat.fib_add_two, ← ih, show 2*(n+1) = 2*n+1+1 by ring]
    omega

theorem sum_Icc_mul_factorial_add_one (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, i * i.factorial + 1 = (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.factorial_succ (n + 1), ← ih]
    ring

theorem sum_mul_two_pow_int (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℤ) * 2 ^ i = ((n : ℤ) - 2) * 2 ^ n + 2 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem sum_three_consecutive_product_four_mul (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i + 1) * (i + 2) * (i + 3) = n * (n + 1) * (n + 2) * (n + 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem geom_sum_succ_eq_one_add_mul (R : Type*) [CommRing R] (x : R) (n : ℕ) : ∑ i ∈ Finset.range (n + 1), x ^ i = 1 + x * ∑ i ∈ Finset.range n, x ^ i := geom_sum_succ.trans (add_comm _ _)

theorem arith_sum_explicit (a d : ℝ) (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (a + (i : ℝ) * d) = (n : ℝ) * (2 * a + ((n : ℝ) - 1) * d) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem fib_add_six_eq (n : ℕ) : Nat.fib (n + 6) = 4 * Nat.fib (n + 3) + Nat.fib n := by
  simp only [Nat.fib_add_two]
  omega

theorem strictAnti_of_arith_recurrence (a : ℕ → ℝ) (d : ℝ) (hd : d < 0) (h : ∀ n, a (n + 1) = a n + d) : StrictAnti a := by simp [strictAnti_nat_of_succ_lt, h, hd]

theorem sum_Icc_one_hundred : ∑ i ∈ Finset.Icc 1 100, i = 5050 := rfl

end FiniteSums
