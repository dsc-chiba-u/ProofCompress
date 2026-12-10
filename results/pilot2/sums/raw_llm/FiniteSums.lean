import Mathlib

namespace FiniteSums

theorem two_mul_sum_range_succ_id (n : ℕ) : 2 * (∑ i ∈ Finset.range (n + 1), i) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_first_odd_numbers_eq_square (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem six_mul_sum_squares (n : ℕ) : 6 * (∑ i ∈ Finset.range (n + 1), i ^ 2) = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_cubes_eq_square_of_sum (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i ^ 3 = (∑ i ∈ Finset.range (n + 1), i) ^ 2 := by
  have key : ∀ n : ℕ, (∑ i ∈ Finset.range (n + 1), i) * 2 = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      ring
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h := key k
    have h2 : (∑ i ∈ Finset.range (k + 1), i) * 2 * (k + 1) = k * (k + 1) * (k + 1) := by
      rw [h]
    rw [Finset.sum_range_succ (fun i => i) (k + 1)]
    nlinarith [h2]

theorem geometric_sum_real_closed_form (x : ℝ) (hx : x ≠ 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i = (x ^ n - 1) / (x - 1) := by
  exact geom_sum_eq hx n

theorem sum_powers_of_two_add_one (n : ℕ) : (∑ i ∈ Finset.range n, 2 ^ i) + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem telescoping_sum_inv_consecutive_products (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : (n:ℝ)+1 ≠ 0 := by positivity
    have h2 : (n:ℝ)+2 ≠ 0 := by positivity
    have h3 : (n:ℝ)+1+1 ≠ 0 := by positivity
    field_simp
    ring

theorem arithmetic_progression_sum_real (a d : ℝ) (n : ℕ) : ∑ i ∈ Finset.range n, (a + (i : ℝ) * d) = (n : ℝ) * a + d * ((n : ℝ) * ((n : ℝ) - 1)) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_mul_factorial_add_one (n : ℕ) : (∑ i ∈ Finset.range n, i * Nat.factorial i) + 1 = Nat.factorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ]
    have h : (n+1) * Nat.factorial n = n * Nat.factorial n + Nat.factorial n := by ring
    rw [h]
    linarith

theorem sum_fib_range_add_one (n : ℕ) : (∑ i ∈ Finset.range n, Nat.fib i) + 1 = Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := Nat.fib_add_two (n := n)
    show _ = Nat.fib (n+2)
    omega

theorem sum_fib_squares (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (Nat.fib i) ^ 2 = Nat.fib n * Nat.fib (n + 1) := by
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
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : 2 * (n + 1) = 2 * n + 2 := by ring
    rw [h, Nat.fib_add_two]

theorem hockey_stick_choose_two (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i.choose 2 = (n + 1).choose 3 := by
  induction n with
  | zero => first | decide | rfl | simp [Nat.choose]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : (n+1+1).choose 3 = (n+1).choose 2 + (n+1).choose 3 :=
      Nat.choose_succ_succ (n+1) 2
    rw [h]
    ring

theorem arithmetic_recurrence_closed_form (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : a n = a 0 + (n : ℝ) * d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n, ih]
    push_cast
    ring

theorem geometric_recurrence_closed_form (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : a n = a 0 * r ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [h k, ih]
    ring

theorem linear_recurrence_two_three_closed_form (a : ℕ → ℤ) (h0 : a 0 = 2) (h1 : a 1 = 5) (h : ∀ n, a (n + 2) = 5 * a (n + 1) - 6 * a n) (n : ℕ) : a n = 2 ^ n + 3 ^ n := by
  have key : ∀ n, a n = 2 ^ n + 3 ^ n ∧ a (n + 1) = 2 ^ (n + 1) + 3 ^ (n + 1) := by
    intro n
    induction n with
    | zero => 
      constructor
      · norm_num [h0]
      · norm_num [h1]
    | succ k ih =>
      obtain ⟨h2, h3⟩ := ih
      refine ⟨h3, ?_⟩
      rw [h k, h2, h3]
      ring
  exact (key n).1

theorem recurrence_double_plus_one_closed_form (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 1) (n : ℕ) : a n = 2 ^ n - 1 := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih]
    ring

theorem sum_mul_two_pow_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℤ) * 2 ^ i = ((n : ℤ) - 2) * 2 ^ n + 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem geometric_sum_le_inv_one_sub (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ 1 / (1 - x) := by
  have h : 0 < 1 - x := by linarith
  have e : (∑ i ∈ Finset.range n, x ^ i) * (1 - x) = 1 - x ^ n := geom_sum_mul_neg x n
  rw [le_div_iff₀ h, e]
  have := pow_nonneg h0 n
  linarith

theorem sum_inv_squares_le_two_sub_inv (n : ℕ) (hn : 1 ≤ n) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) ^ 2) ≤ 2 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hnpos : (0:ℝ) < n := by exact_mod_cast hn
    have hn0 : (n:ℝ) ≠ 0 := ne_of_gt hnpos
    have hn1 : (n:ℝ) + 1 ≠ 0 := by positivity
    rw [Finset.sum_range_succ]
    push_cast
    have e : 1/(n:ℝ) - 1/((n:ℝ)+1) = 1/((n:ℝ)*((n:ℝ)+1)) := by
      field_simp <;> ring
    have h : 1/((n:ℝ)+1)^2 ≤ 1/(n:ℝ) - 1/((n:ℝ)+1) := by
      rw [e]
      apply one_div_le_one_div_of_le
      · positivity
      · nlinarith
    linarith

theorem sum_first_even_numbers (n : ℕ) : ∑ i ∈ Finset.range (n + 1), 2 * i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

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
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem two_mul_sum_Icc_one_eq (n : ℕ) : 2 * (∑ i ∈ Finset.Icc 1 n, i) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

theorem prod_succ_ratio_telescopes (n : ℕ) : ∏ i ∈ Finset.range n, (((i : ℝ) + 2) / ((i : ℝ) + 1)) = (n : ℝ) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have hne : (n:ℝ) + 1 ≠ 0 := by positivity
    have h : ((n:ℝ)+1) * (((n:ℝ)+2)/((n:ℝ)+1)) = (n:ℝ)+2 := by
      field_simp <;> ring
    push_cast
    linarith

theorem prod_one_sub_inv_telescopes (n : ℕ) : ∏ i ∈ Finset.range n, (1 - 1 / ((i : ℝ) + 2)) = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    have h1 : (n:ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n:ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n:ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp <;> ring_nf

theorem three_mul_sum_odd_squares_add (n : ℕ) : 3 * (∑ i ∈ Finset.range n, (2 * i + 1) ^ 2) + n = 4 * n ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [ih]

theorem fib_cassini_identity (n : ℕ) : (Nat.fib (n + 2) : ℤ) * (Nat.fib n : ℤ) - (Nat.fib (n + 1) : ℤ) ^ 2 = (-1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (Nat.fib (n + 2) : ℤ) = (Nat.fib n : ℤ) + (Nat.fib (n + 1) : ℤ) := by
      rw [Nat.fib_add_two]; push_cast; ring
    have h2 : (Nat.fib (n + 1 + 2) : ℤ) = (Nat.fib (n + 2) : ℤ) + (Nat.fib (n + 1) : ℤ) := by
      have : Nat.fib (n + 1 + 2) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
      rw [this]; push_cast; ring
    have h3 : (Nat.fib (n + 1 + 1) : ℤ) = (Nat.fib (n + 2) : ℤ) := by
      rfl
    rw [h2, h3]
    have h4 : ((-1 : ℤ)) ^ (n + 1 + 1) = -((-1) ^ (n + 1)) := by
      rw [pow_succ]; ring
    rw [h4, ← ih]
    rw [h1]
    ring

theorem sum_choose_mul_two_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), n.choose i * 2 ^ i = 3 ^ n := by
  rw [show (3:ℕ)^n = (2+1)^n by norm_num, add_pow]
  apply Finset.sum_congr rfl
  intro i _
  simp only [one_pow, mul_one, Nat.cast_id]
  ring

theorem quadratic_recurrence_closed_form (a : ℕ → ℤ) (h : ∀ n, a (n + 1) = a n + (n : ℤ)) (n : ℕ) : 2 * a n = 2 * a 0 + (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n]
    push_cast
    nlinarith [ih]

end FiniteSums
