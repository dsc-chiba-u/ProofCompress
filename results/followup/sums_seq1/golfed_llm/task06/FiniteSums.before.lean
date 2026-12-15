import Mathlib

namespace FiniteSums

theorem two_mul_sum_range_succ_id (n : ℕ) : 2 * (∑ i ∈ Finset.range (n + 1), i) = n * (n + 1) := by
  rw [mul_comm, Finset.sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]

theorem sum_first_odd_numbers_eq_square (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem six_mul_sum_squares (n : ℕ) : 6 * (∑ i ∈ Finset.range (n + 1), i ^ 2) = n * (n + 1) * (2 * n + 1) := by
  induction n <;> simp_all [Finset.sum_range_succ, mul_add] <;> ring

theorem sum_cubes_eq_square_of_sum (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i ^ 3 = (∑ i ∈ Finset.range (n + 1), i) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ _ (n + 1)]
    rw [ih]
    nlinarith [two_mul_sum_range_succ_id n, show 2 * (∑ i ∈ Finset.range (n + 1), i) * (n + 1) = n * (n + 1) * (n + 1) by rw [two_mul_sum_range_succ_id n]]

theorem geometric_sum_real_closed_form (x : ℝ) (hx : x ≠ 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i = (x ^ n - 1) / (x - 1) := geom_sum_eq hx n

theorem sum_powers_of_two_add_one (n : ℕ) : (∑ i ∈ Finset.range n, 2 ^ i) + 1 = 2 ^ n := by
  induction n <;> simp [Finset.sum_range_succ, pow_succ] at * <;> omega

theorem telescoping_sum_inv_consecutive_products (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem arithmetic_progression_sum_real (a d : ℝ) (n : ℕ) : ∑ i ∈ Finset.range n, (a + (i : ℝ) * d) = (n : ℝ) * a + d * ((n : ℝ) * ((n : ℝ) - 1)) / 2 := by
  induction n <;> simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_succ, Nat.cast_zero, *] <;> ring

theorem sum_mul_factorial_add_one (n : ℕ) : (∑ i ∈ Finset.range n, i * Nat.factorial i) + 1 = Nat.factorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ]
    linarith

theorem sum_fib_range_add_one (n : ℕ) : (∑ i ∈ Finset.range n, Nat.fib i) + 1 = Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.fib_add_two]
    omega

theorem sum_fib_squares (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (Nat.fib i) ^ 2 = Nat.fib n * Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.fib_add_two]; ring

theorem sum_fib_odd_indices (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (2 * i + 1) = Nat.fib (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, mul_add, mul_one, Nat.fib_add_two]

theorem hockey_stick_choose_two (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i.choose 2 = (n + 1).choose 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ (n + 1) 2, add_comm]

theorem arithmetic_recurrence_closed_form (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : a n = a 0 + (n : ℝ) * d := by
  induction n <;> simp [*] <;> ring

theorem geometric_recurrence_closed_form (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : a n = a 0 * r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n, ih]
    ring

theorem linear_recurrence_two_three_closed_form (a : ℕ → ℤ) (h0 : a 0 = 2) (h1 : a 1 = 5) (h : ∀ n, a (n + 2) = 5 * a (n + 1) - 6 * a n) (n : ℕ) : a n = 2 ^ n + 3 ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [h0]
  | one => norm_num [h1]
  | more n ih1 ih2 => rw [h, ih1, ih2]; ring

theorem recurrence_double_plus_one_closed_form (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 1) (n : ℕ) : a n = 2 ^ n - 1 := by
  induction n <;> simp [*] <;> ring

theorem sum_mul_two_pow_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℤ) * 2 ^ i = ((n : ℤ) - 2) * 2 ^ n + 2 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem geometric_sum_le_inv_one_sub (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ 1 / (1 - x) := by
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) h0 h1
  rwa [← Finset.range_eq_Ico, pow_zero] at this

theorem sum_inv_squares_le_two_sub_inv (n : ℕ) (hn : 1 ≤ n) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) ^ 2) ≤ 2 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.sum_range_succ]
    have hn' : (0:ℝ) < n := Nat.cast_pos.2 hn
    have key : 1 / ((n:ℝ) + 1) ^ 2 ≤ 1 / (n:ℝ) - 1 / ((n:ℝ) + 1) := by
      rw [div_sub_div _ _ hn'.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast
    linarith

theorem sum_first_even_numbers (n : ℕ) : ∑ i ∈ Finset.range (n + 1), 2 * i = n * (n + 1) := by rw [← Finset.mul_sum]; exact two_mul_sum_range_succ_id n

theorem three_mul_sum_consecutive_products (n : ℕ) : 3 * (∑ i ∈ Finset.range n, (i + 1) * (i + 2)) = n * (n + 1) * (n + 2) := by
  induction n <;> simp [Finset.sum_range_succ, Nat.mul_add 3, *] <;> ring

theorem geometric_sum_one_half (n : ℕ) : ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ i = 2 - 2 * ((1 : ℝ) / 2) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

theorem two_mul_sum_Icc_one_eq (n : ℕ) : 2 * (∑ i ∈ Finset.Icc 1 n, i) = n * (n + 1) := by
  induction n <;> simp_all [Finset.sum_Icc_succ_top, mul_add] <;> ring

theorem prod_succ_ratio_telescopes (n : ℕ) : ∏ i ∈ Finset.range n, (((i : ℝ) + 2) / ((i : ℝ) + 1)) = (n : ℝ) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp
    ring

theorem prod_one_sub_inv_telescopes (n : ℕ) : ∏ i ∈ Finset.range n, (1 - 1 / ((i : ℝ) + 2)) = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    push_cast
    first
      | (field_simp; ring)
      | field_simp

theorem three_mul_sum_odd_squares_add (n : ℕ) : 3 * (∑ i ∈ Finset.range n, (2 * i + 1) ^ 2) + n = 4 * n ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith

theorem fib_cassini_identity (n : ℕ) : (Nat.fib (n + 2) : ℤ) * (Nat.fib n : ℤ) - (Nat.fib (n + 1) : ℤ) ^ 2 = (-1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    show (Nat.fib (n+3) : ℤ) * (Nat.fib (n+1) : ℤ) - (Nat.fib (n+2) : ℤ) ^ 2 = (-1) ^ (n+2)
    have h1 : (Nat.fib (n+3) : ℤ) = Nat.fib (n+1) + Nat.fib (n+2) := mod_cast Nat.fib_add_two
    have h2 : (Nat.fib (n+2) : ℤ) = Nat.fib n + Nat.fib (n+1) := mod_cast Nat.fib_add_two
    linear_combination (Nat.fib (n+1) : ℤ) * h1 - (Nat.fib (n+2) : ℤ) * h2 - ih

theorem sum_choose_mul_two_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), n.choose i * 2 ^ i = 3 ^ n := by simpa [mul_comm] using (add_pow (2:ℕ) 1 n).symm

theorem quadratic_recurrence_closed_form (a : ℕ → ℤ) (h : ∀ n, a (n + 1) = a n + (n : ℤ)) (n : ℕ) : 2 * a n = 2 * a 0 + (n : ℤ) * ((n : ℤ) - 1) := by
  induction n <;> simp [h] <;> linarith

end FiniteSums
