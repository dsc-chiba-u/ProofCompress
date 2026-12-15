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
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem sum_cubes_eq_square_of_sum (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i ^ 3 = (∑ i ∈ Finset.range (n + 1), i) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (∑ i ∈ Finset.range (n + 1), i) * 2 = (n + 1) * n := by
      have := Finset.sum_range_id_mul_two (n + 1)
      simpa using this
    rw [Finset.sum_range_succ (fun i => i ^ 3) (n+1), Finset.sum_range_succ (fun i => i) (n+1), ih]
    generalize (∑ i ∈ Finset.range (n + 1), i) = S at h ⊢
    have h2 : S * 2 * (n + 1) = (n + 1) * n * (n + 1) := by rw [h]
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
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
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
    have h : (n + 1) * Nat.factorial n = n * Nat.factorial n + Nat.factorial n := by ring
    rw [h]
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
  | succ n ih =>
    have h : Nat.fib (n+1+1) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
    rw [Finset.sum_range_succ, ih, h]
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
  | zero => simp <;> decide
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : (n+1+1).choose 3 = (n+1).choose 2 + (n+1).choose 3 := Nat.choose_succ_succ (n+1) 2
    rw [h]
    omega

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
  have key : ∀ n : ℕ, a n = 2 ^ n + 3 ^ n ∧ a (n+1) = 2 ^ (n+1) + 3 ^ (n+1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    | succ n ih =>
      obtain ⟨h2, h3⟩ := ih
      refine ⟨h3, ?_⟩
      have h4 := h n
      rw [show n + 1 + 1 = n + 2 from rfl, h4, h3, h2]
      ring
  exact (key n).1

theorem recurrence_double_plus_one_closed_form (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 1) (n : ℕ) : a n = 2 ^ n - 1 := by
  induction n with
  | zero => simp [h0]
  | succ k ih =>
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
  have hx : x ≠ 1 := ne_of_lt h1
  have hpos : 0 < 1 - x := by linarith
  rw [geom_sum_eq hx]
  have h : (x^n - 1)/(x - 1) = (1 - x^n)/(1 - x) := by
    have h1' : x - 1 = -(1 - x) := by ring
    have h2 : x^n - 1 = -(1 - x^n) := by ring
    rw [h1', h2, neg_div_neg_eq]
  rw [h]
  have hn : 0 ≤ x ^ n := pow_nonneg h0 n
  have : 1 - x ^ n ≤ 1 := by linarith
  exact div_le_div_of_nonneg_right this hpos.le

theorem sum_inv_squares_le_two_sub_inv (n : ℕ) (hn : 1 ≤ n) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) ^ 2) ≤ 2 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.sum_range_succ]
    have hx : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hx0 : (0 : ℝ) < (n : ℝ) := by linarith
    have key : 1 / (((n : ℝ) + 1) ^ 2) ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
      have h : 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) - 1 / (((n : ℝ) + 1) ^ 2)
          = 1 / ((n : ℝ) * ((n : ℝ) + 1) ^ 2) := by
        field_simp
        ring
      have : 0 < 1 / ((n : ℝ) * ((n : ℝ) + 1) ^ 2) := by positivity
      linarith
    push_cast
    linarith

theorem sum_first_even_numbers (n : ℕ) : ∑ i ∈ Finset.range (n + 1), 2 * i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem three_mul_sum_consecutive_products (n : ℕ) : 3 * (∑ i ∈ Finset.range n, (i + 1) * (i + 2)) = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem geometric_sum_one_half (n : ℕ) : ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ i = 2 - 2 * ((1 : ℝ) / 2) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem two_mul_sum_Icc_one_eq (n : ℕ) : 2 * (∑ i ∈ Finset.Icc 1 n, i) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    nlinarith [ih]

theorem prod_succ_ratio_telescopes (n : ℕ) : ∏ i ∈ Finset.range n, (((i : ℝ) + 2) / ((i : ℝ) + 1)) = (n : ℝ) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have h : (n:ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp <;> ring_nf

theorem prod_one_sub_inv_telescopes (n : ℕ) : ∏ i ∈ Finset.range n, (1 - 1 / ((i : ℝ) + 2)) = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have h1 : (n:ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n:ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n:ℝ) + 1 + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring_nf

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
    have h1 : Nat.fib (n+2) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
    have h2 : Nat.fib (n+3) = Nat.fib (n+1) + Nat.fib (n+2) := Nat.fib_add_two
    have h1' : (Nat.fib (n+2) : ℤ) = Nat.fib n + Nat.fib (n+1) := by exact_mod_cast h1
    have h2' : (Nat.fib (n+3) : ℤ) = Nat.fib (n+1) + Nat.fib (n+2) := by exact_mod_cast h2
    have e : (-1 : ℤ) ^ (n + 1 + 1) = -((-1) ^ (n + 1)) := by
      rw [pow_succ]; ring
    rw [e, ← ih]
    show (Nat.fib (n+3) : ℤ) * (Nat.fib (n+1) : ℤ) - (Nat.fib (n+2) : ℤ) ^ 2 = _
    rw [h2', h1']
    ring

theorem sum_choose_mul_two_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), n.choose i * 2 ^ i = 3 ^ n := by
  rw [show (3:ℕ)^n = (2+1)^n by norm_num, add_pow]
  apply Finset.sum_congr rfl
  intro i _
  simp only [one_pow, mul_one, Nat.cast_id]
  exact mul_comm _ _

theorem quadratic_recurrence_closed_form (a : ℕ → ℤ) (h : ∀ n, a (n + 1) = a n + (n : ℤ)) (n : ℕ) : 2 * a n = 2 * a 0 + (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n]
    push_cast
    nlinarith [ih]

end FiniteSums
