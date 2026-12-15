import Mathlib

namespace FiniteSums

theorem two_mul_sum_range_succ_id (n : ℕ) : 2 * (∑ i ∈ Finset.range (n + 1), i) = n * (n + 1) := by rw [mul_comm 2, Finset.sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]

theorem sum_first_odd_numbers_eq_square (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem six_mul_sum_squares (n : ℕ) : 6 * (∑ i ∈ Finset.range (n + 1), i ^ 2) = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith

theorem sum_cubes_eq_square_of_sum (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i ^ 3 = (∑ i ∈ Finset.range (n + 1), i) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun i => i) (k + 1)]
    have h := Finset.sum_range_id_mul_two (k + 1)
    rw [Nat.add_sub_cancel] at h
    have h2 : (∑ i ∈ Finset.range (k + 1), i) * 2 * (k + 1) = (k + 1) * k * (k + 1) := by
      rw [h]
    nlinarith [h2]

theorem geometric_sum_real_closed_form (x : ℝ) (hx : x ≠ 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i = (x ^ n - 1) / (x - 1) := geom_sum_eq hx n

theorem sum_powers_of_two_add_one (n : ℕ) : (∑ i ∈ Finset.range n, 2 ^ i) + 1 = 2 ^ n := by
  induction n <;> simp [Finset.sum_range_succ, pow_succ] <;> omega

theorem telescoping_sum_inv_consecutive_products (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem arithmetic_progression_sum_real (a d : ℝ) (n : ℕ) : ∑ i ∈ Finset.range n, (a + (i : ℝ) * d) = (n : ℝ) * a + d * ((n : ℝ) * ((n : ℝ) - 1)) / 2 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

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
    rw [Finset.sum_range_succ]
    have := @Nat.fib_add_two n
    show _ = Nat.fib (n+2)
    omega

theorem sum_fib_squares (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (Nat.fib i) ^ 2 = Nat.fib n * Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.fib_add_two (n := n)]
    ring

theorem sum_fib_odd_indices (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (2 * i + 1) = Nat.fib (2 * n) := by
  induction n <;> simp [Finset.sum_range_succ, *, Nat.mul_succ, Nat.fib_add_two]

theorem hockey_stick_choose_two (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i.choose 2 = (n + 1).choose 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, add_comm]
    exact (Nat.choose_succ_succ _ 2).symm

theorem arithmetic_recurrence_closed_form (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : a n = a 0 + (n : ℝ) * d := by
  induction n <;> simp [*] <;> ring

theorem geometric_recurrence_closed_form (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : a n = a 0 * r ^ n := by
  induction n <;> simp [*] <;> ring

theorem linear_recurrence_two_three_closed_form (a : ℕ → ℤ) (h0 : a 0 = 2) (h1 : a 1 = 5) (h : ∀ n, a (n + 2) = 5 * a (n + 1) - 6 * a n) (n : ℕ) : a n = 2 ^ n + 3 ^ n := by
  induction n using Nat.twoStepInduction
  · norm_num [h0]
  · norm_num [h1]
  · rename_i p q
    rw [h, p, q]
    ring

theorem recurrence_double_plus_one_closed_form (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 1) (n : ℕ) : a n = 2 ^ n - 1 := by induction n <;> simp [*, pow_succ] <;> ring

theorem sum_mul_two_pow_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℤ) * 2 ^ i = ((n : ℤ) - 2) * 2 ^ n + 2 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem geometric_sum_le_inv_one_sub (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
  linarith [pow_nonneg h0 n]

theorem sum_inv_squares_le_two_sub_inv (n : ℕ) (hn : 1 ≤ n) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) ^ 2) ≤ 2 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hnpos : (0:ℝ) < n := by exact_mod_cast hn
    rw [Finset.sum_range_succ]
    push_cast
    have h : 1/((n:ℝ)+1)^2 ≤ 1/(n:ℝ) - 1/((n:ℝ)+1) := by
      rw [div_sub_div _ _ hnpos.ne' (by positivity), div_le_div_iff₀ (by positivity) (by nlinarith)]
      nlinarith
    linarith

theorem sum_first_even_numbers (n : ℕ) : ∑ i ∈ Finset.range (n + 1), 2 * i = n * (n + 1) := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem three_mul_sum_consecutive_products (n : ℕ) : 3 * (∑ i ∈ Finset.range n, (i + 1) * (i + 2)) = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem geometric_sum_one_half (n : ℕ) : ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ i = 2 - 2 * ((1 : ℝ) / 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem two_mul_sum_Icc_one_eq (n : ℕ) : 2 * (∑ i ∈ Finset.Icc 1 n, i) = n * (n + 1) := by
  induction n <;> simp_all [Finset.sum_Icc_succ_top, mul_add] <;> ring

theorem prod_succ_ratio_telescopes (n : ℕ) : ∏ i ∈ Finset.range n, (((i : ℝ) + 2) / ((i : ℝ) + 1)) = (n : ℝ) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have hne : (n:ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp <;> ring

theorem prod_one_sub_inv_telescopes (n : ℕ) : ∏ i ∈ Finset.range n, (1 - 1 / ((i : ℝ) + 2)) = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp <;> ring_nf

theorem three_mul_sum_odd_squares_add (n : ℕ) : 3 * (∑ i ∈ Finset.range n, (2 * i + 1) ^ 2) + n = 4 * n ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem fib_cassini_identity (n : ℕ) : (Nat.fib (n + 2) : ℤ) * (Nat.fib n : ℤ) - (Nat.fib (n + 1) : ℤ) ^ 2 = (-1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (Nat.fib (n+2) : ℤ) = Nat.fib n + Nat.fib (n+1) := by exact_mod_cast Nat.fib_add_two
    have h2 : (Nat.fib (n+1+2) : ℤ) = Nat.fib (n+1) + Nat.fib (n+2) := by exact_mod_cast Nat.fib_add_two
    rw [h2, show n+1+1 = n+2 from rfl, h1]
    rw [h1] at ih
    linear_combination -ih

theorem sum_choose_mul_two_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), n.choose i * 2 ^ i = 3 ^ n := by rw [show 3 = 2 + 1 by rfl, add_pow]; simp [mul_comm]

theorem quadratic_recurrence_closed_form (a : ℕ → ℤ) (h : ∀ n, a (n + 1) = a n + (n : ℤ)) (n : ℕ) : 2 * a n = 2 * a 0 + (n : ℤ) * ((n : ℤ) - 1) := by
  induction n <;> simp [*] <;> linarith

end FiniteSums
