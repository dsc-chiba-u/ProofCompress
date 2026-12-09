import Mathlib

namespace FiniteSums

theorem sum_range_id_double (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
  induction n <;> first | rw [Finset.sum_range_succ]; nlinarith | simp

theorem sum_first_odd_numbers (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> ring

theorem sum_squares_closed_form (n : ℕ) : 6 * ∑ i ∈ Finset.range (n + 1), i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n <;> try decide
  rename_i ih
  rw [Finset.sum_range_succ, mul_add, ih]
  ring

theorem sum_cubes_closed_form (n : ℕ) : 4 * ∑ i ∈ Finset.range (n + 1), i ^ 3 = n ^ 2 * (n + 1) ^ 2 := by
  induction n <;> rw [Finset.sum_range_succ, mul_add] <;> simp_all <;> ring

theorem geom_sum_real_closed_form (x : ℝ) (hx : x ≠ 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i = (x ^ n - 1) / (x - 1) := geom_sum_eq hx n

theorem sum_powers_of_two (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n := by
  induction n <;> simp [Finset.sum_range_succ, pow_succ] <;> omega

theorem arithmetic_sum_real (a d : ℝ) (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (a + (i : ℝ) * d) = (n : ℝ) * (2 * a + ((n : ℝ) - 1) * d) := by
  induction n <;> simp_all [Finset.sum_range_succ, mul_add] <;> push_cast <;> ring

theorem telescoping_sum_reciprocal_products (n : ℕ) : ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp (disch := positivity) <;> ring

theorem sum_mul_factorial (n : ℕ) : ∑ i ∈ Finset.range n, i * Nat.factorial i + 1 = Nat.factorial n := by
  induction n <;> try rfl
  rw [Finset.sum_range_succ, Nat.factorial_succ]
  nlinarith

theorem sum_fib_range (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib i + 1 = Nat.fib (n + 1) := by
  induction n
  · simp
  · rw [Finset.sum_range_succ, Nat.fib_add_two]
    omega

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
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.fib_add_two]; ring

theorem sum_mul_choose (n : ℕ) : ∑ i ∈ Finset.range (n + 2), i * Nat.choose (n + 1) i = (n + 1) * 2 ^ n := by
  rw [Finset.sum_range_succ', zero_mul, add_zero,
    Finset.sum_congr rfl (fun i _ =>
      (mul_comm _ _).trans (Nat.add_one_mul_choose_eq n i).symm),
    ← Finset.mul_sum, Nat.sum_range_choose]

theorem geometric_recurrence_closed_form (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : a n = a 0 * r ^ n := by
  induction n with
  | zero => simp
  | succ _ ih =>
    rw [h, ih]
    ring

theorem arithmetic_recurrence_closed_form (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : a n = a 0 + (n : ℝ) * d := by
  induction n with
  | zero => simp
  | succ _ ih =>
    rw [h, ih]
    push_cast
    ring

theorem linear_recurrence_order_two_closed_form (a : ℕ → ℝ) (h0 : a 0 = 2) (h1 : a 1 = 5) (h : ∀ n, a (n + 2) = 5 * a (n + 1) - 6 * a n) (n : ℕ) : a n = 2 ^ n + 3 ^ n := by
  suffices a n = 2 ^ n + 3 ^ n ∧ a (n+1) = 2 ^ (n+1) + 3 ^ (n+1) from this.1
  induction n with
  | zero => norm_num [h0, h1]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [h k, ih.1, ih.2]
    ring

theorem recurrence_double_plus_one (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 1) (n : ℕ) : a n + 1 = 2 ^ n := by
  induction n <;> first
  | simpa [h0]
  | rw [h, pow_succ]
    omega

theorem arithmetic_sequence_sum_formula (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), a i = ((n : ℝ) + 1) * (a 0 + a n) := by
  have ha (k : ℕ) : a k = a 0 + k * d := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [h k, ih]
      push_cast
      ring
  induction n with
  | zero => simp <;> ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, h n, ha n]
    push_cast
    ring

theorem tsum_geometric_half_shifted : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = 1 := by norm_num [pow_succ, tsum_mul_right, tsum_geometric_two]

theorem sum_succ_mul_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) * 2 ^ i + 2 ^ n = n * 2 ^ n + 1 := by
  induction n <;> try rfl
  rw [Finset.sum_range_succ, pow_succ]
  nlinarith

theorem sum_inverse_squares_bound (n : ℕ) : ∑ i ∈ Finset.range (n + 1), 1 / ((i : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    suffices 1 / ((k : ℝ) + 1 + 1)^2 ≤
        1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 + 1) by linarith
    field_simp (disch := positivity) <;>
      nlinarith [show 0 ≤ (k : ℝ) by positivity]

theorem sum_consecutive_products (n : ℕ) : 3 * ∑ i ∈ Finset.range (n + 1), i * (i + 1) = n * (n + 1) * (n + 2) := by
  induction n <;> try rfl
  rename_i h
  rw [Finset.sum_range_succ, mul_add, h]
  ring

theorem sum_first_even_numbers (n : ℕ) : ∑ i ∈ Finset.range (n + 1), 2 * i = n * (n + 1) := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> ring

theorem sum_odd_squares (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * i + 1) ^ 2 + n = 4 * n ^ 3 := by
  induction n <;> simp [Finset.sum_range_succ] <;> nlinarith

theorem geom_sum_half_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ n := by
  induction n <;> simp_all [Finset.sum_range_succ, pow_succ] <;> ring

theorem recurrence_odd_increments_square (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 2 * n + 1) (n : ℕ) : a n = n ^ 2 := by
  induction n with
  | zero => exact h0
  | succ k ih => rw [h, ih]; ring

theorem alternating_sign_sum_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), (-1 : ℤ) ^ i = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, pow_succ, pow_mul]
    norm_num

theorem fibonacci_recurrence_unique (a : ℕ → ℕ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) (n : ℕ) : a n = Nat.fib n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | k <;> try assumption
    rw [h, ih, ih, Nat.fib_add_two] <;> omega

theorem geometric_sequence_partial_sum (a : ℕ → ℝ) (r : ℝ) (hr : r ≠ 1) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : ∑ i ∈ Finset.range n, a i = a 0 * (r ^ n - 1) / (r - 1) := by
  have ha (i : ℕ) : a i = a 0 * r ^ i := by
    induction i with
    | zero => simp
    | succ i ih => rw [h, ih]; ring
  rw [Finset.sum_congr rfl fun i _ => ha i, ← Finset.mul_sum, geom_sum_eq hr, mul_div_assoc]

end FiniteSums
