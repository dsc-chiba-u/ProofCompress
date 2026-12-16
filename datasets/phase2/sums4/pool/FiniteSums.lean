import Mathlib

namespace FiniteSums

theorem sum_range_id_double (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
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

theorem six_mul_sum_squares (n : ℕ) : 6 * ∑ i ∈ Finset.range (n + 1), i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem four_mul_sum_cubes (n : ℕ) : 4 * ∑ i ∈ Finset.range (n + 1), i ^ 3 = n ^ 2 * (n + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem geom_sum_two_pow_add_one (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem two_mul_geom_sum_three_add_one (n : ℕ) : 2 * ∑ i ∈ Finset.range n, 3 ^ i + 1 = 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    first
      | omega
      | linarith

theorem sum_inv_consecutive_products (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = (n : ℝ) / ((n : ℝ) + 1) := by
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

theorem sum_mul_factorial_add_one (n : ℕ) : ∑ i ∈ Finset.range n, i * Nat.factorial i + 1 = Nat.factorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ]
    nlinarith [ih]

theorem sum_fib_sq_eq_mul (n : ℕ) : ∑ i ∈ Finset.range (n + 1), Nat.fib i ^ 2 = Nat.fib n * Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : Nat.fib (n+2) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
    rw [Finset.sum_range_succ, ih]
    rw [show n+1+1 = n+2 from rfl, h]
    ring

theorem sum_fib_odd_index (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (2 * i + 1) = Nat.fib (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : 2 * (n + 1) = 2 * n + 2 := by ring
    rw [h, Nat.fib_add_two]

theorem sum_fib_even_index_add_one (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (2 * i + 2) + 1 = Nat.fib (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have e1 : 2*(n+1)+1 = 2*n+1+2 := by ring
    have e2 : 2*n+2 = 2*n+1+1 := by ring
    have h := Nat.fib_add_two (n := 2*n+1)
    rw [e1, h, ← e2]
    omega

theorem fib_cassini_int (n : ℕ) : (Nat.fib (n + 2) : ℤ) * Nat.fib n - (Nat.fib (n + 1) : ℤ) ^ 2 = (-1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : (Nat.fib (k+1+2) : ℤ) = Nat.fib (k+1) + Nat.fib (k+1+1) := by
      rw [Nat.fib_add_two]; push_cast; ring
    have h2 : (Nat.fib (k+2) : ℤ) = Nat.fib k + Nat.fib (k+1) := by
      rw [Nat.fib_add_two]; push_cast; ring
    have h2' : (Nat.fib (k+1+1) : ℤ) = Nat.fib k + Nat.fib (k+1) := by
      rw [show k+1+1 = k+2 from rfl, Nat.fib_add_two]; push_cast; ring
    rw [h1, h2']
    rw [h2] at ih
    linear_combination (-1) * ih

theorem arithmetic_progression_sum_closed_form (a d : ℝ) (n : ℕ) : ∑ i ∈ Finset.range n, (a + i * d) = n * a + d * (n * (n - 1) / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem geometric_progression_sum_mul (a r : ℝ) (n : ℕ) : (r - 1) * ∑ i ∈ Finset.range n, a * r ^ i = a * (r ^ n - 1) := by
  rw [← Finset.mul_sum]
  have h := mul_geom_sum r n
  calc (r - 1) * (a * ∑ i ∈ Finset.range n, r ^ i)
      = a * ((r - 1) * ∑ i ∈ Finset.range n, r ^ i) := by ring
    _ = a * (r ^ n - 1) := by rw [h]

theorem tsum_half_pow_succ_eq_one : ∑' n : ℕ, ((1 : ℝ) / 2) ^ (n + 1) = 1 := by
  have h : (fun n : ℕ => ((1 : ℝ) / 2) ^ (n + 1)) = fun n : ℕ => ((1 : ℝ) / 2) ^ n * (1 / 2) := by
    funext n
    exact pow_succ _ _
  rw [h, tsum_mul_right, tsum_geometric_two]
  norm_num

theorem tendsto_partial_sums_half_pow : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ i) Filter.atTop (nhds 2) := by
  exact hasSum_geometric_two.tendsto_sum_nat

theorem recurrence_doubling_closed_form (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * a n) (n : ℕ) : a n = 2 ^ n := by
  induction n with
  | zero => simp [h0]
  | succ k ih => rw [h k, ih]; ring

theorem recurrence_arithmetic_closed_form (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : a n = a 0 + n * d := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [h k, ih]
    push_cast
    ring

theorem recurrence_affine_closed_form (a : ℕ → ℝ) (r c : ℝ) (hr : r ≠ 1) (h : ∀ n, a (n + 1) = r * a n + c) (n : ℕ) : a n = r ^ n * (a 0 - c / (1 - r)) + c / (1 - r) := by
  have h1 : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  obtain ⟨k, hkdef⟩ : ∃ k, k = c / (1 - r) := ⟨_, rfl⟩
  have hk2 : (1 - r) * k = c := by
    rw [hkdef]
    field_simp
  have hk : k = r * k + c := by linarith
  rw [← hkdef]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [h m, ih]
    have : r * (r ^ m * (a 0 - k) + k) + c = r ^ (m + 1) * (a 0 - k) + (r * k + c) := by ring
    rw [this, ← hk]

theorem recurrence_halving_closed_form (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = a n / 2) (n : ℕ) : a n = a 0 / 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc a (n+1) = a n / 2 := h n
      _ = a 0 / 2 ^ n / 2 := by rw [← ih]
      _ = a 0 / 2 ^ (n+1) := by rw [div_div, pow_succ]

theorem recurrence_two_pow_sub_one (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 1) (n : ℕ) : a n + 1 = 2 ^ n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, pow_succ]
    omega

theorem recurrence_odd_increments_square (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 2 * n + 1) (n : ℕ) : a n = n ^ 2 := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    ring

theorem recurrence_factorial_closed_form (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = (n + 1) * a n) (n : ℕ) : a n = Nat.factorial n := by
  induction n with
  | zero => simp [h0]
  | succ k ih => rw [h k, ih, Nat.factorial_succ]

theorem recurrence_triangular_closed_form (a : ℕ → ℕ) (h : ∀ n, a (n + 1) = a n + (n + 1)) (n : ℕ) : 2 * a n = 2 * a 0 + n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n]
    nlinarith [ih]

theorem recurrence_fibonacci_eq_fib (a : ℕ → ℕ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) (n : ℕ) : a n = Nat.fib n := by
  have key : ∀ n, a n = Nat.fib n ∧ a (n+1) = Nat.fib (n+1) := by
    intro n
    induction n with
    | zero => simp [h0, h1]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      show a (k+2) = Nat.fib (k+2)
      have e1 := h k
      have e2 : Nat.fib (k+2) = Nat.fib k + Nat.fib (k+1) := Nat.fib_add_two
      rw [e1, e2, ih.1, ih.2]
      omega
  exact (key n).1

theorem recurrence_three_pow_sub_two_pow (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 5 * a (n + 1) - 6 * a n) (n : ℕ) : a n = 3 ^ n - 2 ^ n := by
  have key : ∀ n : ℕ, a n = 3 ^ n - 2 ^ n ∧ a (n+1) = 3 ^ (n+1) - 2 ^ (n+1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [h k, ih.1, ih.2]
      ring
  exact (key n).1

theorem recurrence_second_order_arithmetic (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = 2 * a (n + 1) - a n) (n : ℕ) : a n = a 0 + n * (a 1 - a 0) := by
  have key : ∀ n : ℕ, a n = a 0 + n * (a 1 - a 0) ∧ a (n+1) = a 0 + ((n:ℝ)+1) * (a 1 - a 0) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp
      · simp
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      constructor
      · push_cast
        exact h2
      · have h3 : a (n+2) = 2 * a (n+1) - a n := h n
        show a (n+2) = _
        rw [h3, h1, h2]
        push_cast
        ring
  exact (key n).1

theorem arithmetic_sequence_sum_formula (a : ℕ → ℝ) (d : ℝ) (h : ∀ k, a (k + 1) = a k + d) (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), a i = ((n : ℝ) + 1) * (a 0 + a n) := by
  have closed : ∀ k : ℕ, a k = a 0 + (k : ℝ) * d := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [h k, ih]
      push_cast
      ring
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn := closed n
    have hn1 := closed (n+1)
    rw [hn] at ih
    rw [hn1]
    push_cast
    nlinarith [ih]

theorem geometric_sequence_sum_formula (a : ℕ → ℝ) (r : ℝ) (h : ∀ k, a (k + 1) = r * a k) (n : ℕ) : (r - 1) * ∑ i ∈ Finset.range n, a i = a n - a 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, h n]
    have : (r - 1) * (∑ i ∈ Finset.range n, a i + a n) = (r - 1) * ∑ i ∈ Finset.range n, a i + (r - 1) * a n := by ring
    rw [this, ih]
    ring

theorem sum_choose_hockey_stick (n k : ℕ) : ∑ i ∈ Finset.range (n + 1), i.choose k = (n + 1).choose (k + 1) := by
  induction n with
  | zero =>
    cases k with
    | zero => simp
    | succ m =>
      simp
      exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ (n + 1) k]
    ring

theorem sum_mul_choose_eq (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i * n.choose i = n * 2 ^ (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    have h : ∀ i ∈ Finset.range (m+1), (i+1) * (m+1).choose (i+1) = (m+1) * m.choose i := by
      intro i _
      linarith [Nat.add_one_mul_choose_eq m i]
    rw [Finset.sum_range_succ', Finset.sum_congr rfl h]
    simp only [zero_mul, add_zero]
    rw [← Finset.mul_sum, Nat.sum_range_choose]
    simp

theorem sum_mul_two_pow_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℤ) * 2 ^ i = ((n : ℤ) - 2) * 2 ^ n + 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [pow_succ]
    ring

theorem three_mul_sum_odd_squares (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * (i : ℤ) + 1) ^ 2 = n * (4 * (n : ℤ) ^ 2 - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem three_mul_sum_even_squares (n : ℕ) : 3 * ∑ i ∈ Finset.range (n + 1), (2 * i) ^ 2 = 2 * n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_first_even_numbers (n : ℕ) : ∑ i ∈ Finset.range (n + 1), 2 * i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem sum_square_differences_telescope (n : ℕ) : ∑ i ∈ Finset.range n, (((i : ℤ) + 1) ^ 2 - (i : ℤ) ^ 2) = (n : ℤ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem two_mul_sum_Icc_id (n : ℕ) : 2 * ∑ i ∈ Finset.Icc 1 n, i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

theorem three_dvd_four_pow_sub_one (n : ℕ) : (3 : ℤ) ∣ 4 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨4 * k + 1, by rw [pow_succ]; linarith⟩

theorem prod_one_add_inv_succ (n : ℕ) : ∏ i ∈ Finset.range n, (1 + 1 / ((i : ℝ) + 1)) = (n : ℝ) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have h : (n:ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    <;> ring

theorem prod_one_sub_inv_add_two (n : ℕ) : ∏ i ∈ Finset.range n, (1 - 1 / ((i : ℝ) + 2)) = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    push_cast
    have h3 : ((n : ℝ) + 1 + 1) = (n : ℝ) + 2 := by ring
    rw [h3]
    field_simp
    ring

theorem three_mul_sum_pronic (n : ℕ) : 3 * ∑ i ∈ Finset.range (n + 1), i * (i + 1) = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem four_mul_sum_triple_products (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i + 1) * (i + 2) * (i + 3) = n * (n + 1) * (n + 2) * (n + 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem geom_sum_half_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ i = 2 - 2 * ((1 : ℝ) / 2) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem alternating_sum_even_length_zero (n : ℕ) : ∑ i ∈ Finset.range (2 * n), (-1 : ℤ) ^ i = 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : 2 * (k+1) = 2*k + 1 + 1 := by ring
    have h1 : ((-1:ℤ))^(2*k) = 1 := by
      rw [pow_mul]; simp
    have h2 : ((-1:ℤ))^(2*k+1) = -1 := by
      rw [pow_succ, h1]; simp
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih, h1, h2]
    norm_num

theorem alternating_sum_id_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), (-1 : ℤ) ^ i * (i : ℤ) = -(n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (-1:ℤ)^(2*n) = 1 := by
      rw [pow_mul]; simp
    have e : 2 * (n+1) = 2*n+1+1 := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, ih, pow_succ, h]
    push_cast
    ring

theorem double_sum_triangular (n : ℕ) : 2 * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (i + 1), (1 : ℕ) = n * (n + 1) := by
  have h : ∀ m : ℕ, 2 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range (i + 1), (1 : ℕ) = m * (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hs : ∑ j ∈ Finset.range (m + 1), (1 : ℕ) = m + 1 := by simp
      rw [Finset.sum_range_succ, mul_add, ih, hs]
      ring
  exact h n

theorem sum_inv_odd_consecutive_products (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 3)) = (n : ℝ) / (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
    have h3 : (2 * ((n : ℝ) + 1) + 1) ≠ 0 := by positivity
    field_simp
    ring

theorem sum_cubes_eq_sq_sum (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i ^ 3 = (∑ i ∈ Finset.range (n + 1), i) ^ 2 := by
  have h : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  induction n with
  | zero => simp
  | succ n ih =>
    have e3 : ∑ i ∈ Finset.range (n + 1 + 1), i ^ 3 = ∑ i ∈ Finset.range (n + 1), i ^ 3 + (n + 1) ^ 3 := Finset.sum_range_succ _ _
    have e : ∑ i ∈ Finset.range (n + 1 + 1), i = ∑ i ∈ Finset.range (n + 1), i + (n + 1) := Finset.sum_range_succ _ _
    rw [e3, e, ih]
    have h2 : 2 * (∑ i ∈ Finset.range (n + 1), i) * (n + 1) = n * (n + 1) * (n + 1) := by
      rw [h n]
    nlinarith [h2]

theorem sum_range_id_nat_div (n : ℕ) : ∑ i ∈ Finset.range n, i = n * (n - 1) / 2 := by
  first
  | exact Finset.sum_range_id n
  | (have h := Finset.sum_range_id_mul_two n
     rw [← h]
     simp)

theorem thirty_mul_sum_fourth_powers (n : ℕ) : 30 * ∑ i ∈ Finset.range (n + 1), (i : ℤ) ^ 4 = (n : ℤ) * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) * (3 * (n : ℤ) ^ 2 + 3 * (n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem sum_succ_mul_two_pow_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, ((i : ℤ) + 1) * 2 ^ i = ((n : ℤ) - 1) * 2 ^ n + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_inv_triple_consecutive_products (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2) * ((i : ℝ) + 3)) = (n : ℝ) * ((n : ℝ) + 3) / (4 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    have h3 : ((n : ℝ) + 3) ≠ 0 := by positivity
    field_simp
    ring

theorem sum_sqrt_telescope (n : ℕ) : ∑ i ∈ Finset.range n, (Real.sqrt ((i : ℝ) + 1) - Real.sqrt (i : ℝ)) = Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sq_sum_range_le_mul_sum_sq (n : ℕ) : (∑ i ∈ Finset.range n, (i : ℝ)) ^ 2 ≤ (n : ℝ) * ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1:ℝ)) (fun i : ℕ => (i:ℝ))
  simpa using h

theorem sum_odd_cubes_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, (2 * (i : ℤ) + 1) ^ 3 = (n : ℤ) ^ 2 * (2 * (n : ℤ) ^ 2 - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_div_factorial_succ_telescope (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) / ((Nat.factorial (i + 1) : ℕ) : ℝ) = 1 - 1 / ((Nat.factorial n : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ]
    have ha : (0:ℝ) < (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.factorial_pos n
    push_cast
    have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
    field_simp
    ring

theorem recurrence_add_two_pow (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 2 ^ n) (n : ℕ) : a n + 1 = 2 ^ n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, pow_succ]
    omega

theorem recurrence_geometric_closed_form (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : a n = a 0 * r ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [h k, ih]
    ring

theorem recurrence_two_pow_minus_neg_one_pow (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + 2 * a n) (n : ℕ) : 3 * a n = 2 ^ n - (-1) ^ n := by
  have key : ∀ n : ℕ, 3 * a n = 2 ^ n - (-1) ^ n ∧ 3 * a (n+1) = 2 ^ (n+1) - (-1) ^ (n+1) := by
    intro n
    induction n with
    | zero => 
      constructor
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨ih2, ?_⟩
      rw [h k]
      have e1 : (2:ℤ) ^ (k+1+1) = 2 * 2 ^ (k+1) := by ring
      have e2 : (2:ℤ) ^ (k+1) = 2 * 2 ^ k := by ring
      have e3 : ((-1):ℤ) ^ (k+1+1) = (-1) * (-1) ^ (k+1) := by ring
      have e4 : ((-1):ℤ) ^ (k+1) = (-1) * (-1) ^ k := by ring
      rw [show k + 1 + 1 = k + 2 from rfl] at *
      linarith
  exact (key n).1

theorem recurrence_lucas_closed_form (a : ℕ → ℕ) (h0 : a 0 = 2) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) (n : ℕ) : (a n : ℤ) = 2 * (Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ) := by
  have key : ∀ n, (a n : ℤ) = 2 * (Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ) ∧
      (a (n+1) : ℤ) = 2 * (Nat.fib (n + 1 + 1) : ℤ) - (Nat.fib (n+1) : ℤ) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [h0]
      · simp [h1, Nat.fib_add_two]
    | succ n ih =>
      obtain ⟨hn, hn1⟩ := ih
      refine ⟨hn1, ?_⟩
      show (a (n+2) : ℤ) = 2 * (Nat.fib (n + 3) : ℤ) - (Nat.fib (n+2) : ℤ)
      have e1 : (Nat.fib (n+2) : ℤ) = (Nat.fib n : ℤ) + (Nat.fib (n+1) : ℤ) := by
        exact_mod_cast (Nat.fib_add_two : Nat.fib (n+2) = Nat.fib n + Nat.fib (n+1))
      have e2 : (Nat.fib (n+3) : ℤ) = (Nat.fib (n+1) : ℤ) + (Nat.fib (n+2) : ℤ) := by
        exact_mod_cast (Nat.fib_add_two : Nat.fib (n+1+2) = Nat.fib (n+1) + Nat.fib (n+1+1))
      have e3 : (a (n+2) : ℤ) = (a (n+1) : ℤ) + (a n : ℤ) := by
        exact_mod_cast h n
      have hn1' : (a (n+1) : ℤ) = 2 * (Nat.fib (n + 2) : ℤ) - (Nat.fib (n+1) : ℤ) := hn1
      rw [e3, hn, hn1', e2]
      linarith
  exact (key n).1

theorem recurrence_cube_increments (a : ℕ → ℤ) (h : ∀ n, a (n + 1) = a n + 3 * (n : ℤ) ^ 2 + 3 * (n : ℤ) + 1) (n : ℕ) : a n = a 0 + (n : ℤ) ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n, ih]
    push_cast
    ring

theorem recurrence_inv_add_one (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n / (1 + a n)) (n : ℕ) : a n = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih]
    push_cast
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    have h3 : (1 : ℝ) + 1 / ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    <;> ring

theorem recurrence_squaring_double_exponential (a : ℕ → ℕ) (h0 : a 0 = 2) (h : ∀ n, a (n + 1) = a n ^ 2) (n : ℕ) : a n = 2 ^ (2 ^ n) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih]
    first
      | (rw [← pow_mul, pow_succ])
      | (rw [← pow_mul]; ring_nf)
      | (simp [pow_succ, pow_mul])

theorem arithmetic_sequence_mean (a : ℕ → ℝ) (d : ℝ) (h : ∀ k, a (k + 1) = a k + d) (k : ℕ) : a k + a (k + 2) = 2 * a (k + 1) := by
  have h2 : a (k+2) = a (k+1) + d := h (k+1)
  have h1 := h k
  linarith

theorem geometric_sequence_mean_sq (a : ℕ → ℝ) (r : ℝ) (h : ∀ k, a (k + 1) = r * a k) (k : ℕ) : a k * a (k + 2) = a (k + 1) ^ 2 := by
  have h2 : a (k+2) = r * a (k+1) := h (k+1)
  rw [h2, h k]
  ring

theorem prod_one_sub_inv_sq_add_two (n : ℕ) : ∏ i ∈ Finset.range n, (1 - 1 / ((i : ℝ) + 2) ^ 2) = ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    have h1 : (k:ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k:ℝ) + 2 ≠ 0 := by positivity
    have h3 : (k:ℝ) + 1 + 1 ≠ 0 := by positivity
    have h4 : (k:ℝ) + 1 + 2 ≠ 0 := by positivity
    field_simp
    ring

theorem sum_choose_diagonal_hockey_stick (n m : ℕ) : ∑ i ∈ Finset.range (m + 1), (n + i).choose i = (n + m + 1).choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h : (n+m+1+1).choose (m+1) = (n+m+1).choose m + (n+m+1).choose (m+1) :=
      Nat.choose_succ_succ _ _
    have e : n + (m+1) = n+m+1 := by ring
    rw [e, h]

theorem sum_choose_mul_two_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), n.choose i * 2 ^ i = 3 ^ n := by
  rw [show (3:ℕ)^n = (2+1)^n by norm_num, add_pow]
  apply Finset.sum_congr rfl
  intro i _
  simp only [one_pow, mul_one, Nat.cast_id]
  ring

theorem sum_range_choose_two (n : ℕ) : ∑ i ∈ Finset.range n, i.choose 2 = n.choose 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : (n+1).choose 3 = n.choose 2 + n.choose 3 := Nat.choose_succ_succ n 2
    rw [h]
    omega

theorem nine_dvd_four_pow_add_six_mul_sub_one (n : ℕ) : (9 : ℤ) ∣ 4 ^ n + 6 * (n : ℤ) - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨4*m - 2*k + 1, by push_cast; rw [pow_succ]; linarith⟩

theorem two_pow_le_factorial_succ (n : ℕ) : 2 ^ n ≤ Nat.factorial (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : Nat.factorial (n + 1 + 1) = (n + 2) * Nat.factorial (n + 1) := by
      rw [Nat.factorial_succ (n + 1)]
    rw [h, pow_succ]
    calc 2 ^ n * 2 ≤ Nat.factorial (n + 1) * (n + 2) := Nat.mul_le_mul ih (by omega)
      _ = (n + 2) * Nat.factorial (n + 1) := by ring

theorem sum_half_pow_succ_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ (i + 1) = 1 - ((1 : ℝ) / 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem tsum_geometric_third : ∑' n : ℕ, ((1 : ℝ) / 3) ^ n = 3 / 2 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem tsum_mul_half_pow : ∑' n : ℕ, (n : ℝ) * ((1 : ℝ) / 2) ^ n = 2 := by
  have h := tsum_coe_mul_geometric_of_norm_lt_one (r := (1/2:ℝ)) (by
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num)
  rw [h]; norm_num

theorem tsum_inv_consecutive_products : ∑' n : ℕ, (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) = 1 := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1:ℝ)/(((i:ℝ)+1)*((i:ℝ)+2)) = 1 - 1/((n:ℝ)+1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  have hs : HasSum (fun n:ℕ => (1:ℝ)/(((n:ℝ)+1)*((n:ℝ)+2))) 1 := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity) 1).mpr ?_
    have h2 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h3 := (tendsto_const_nhds (x := (1:ℝ)) (f := Filter.atTop (α := ℕ))).sub h2
    rw [sub_zero] at h3
    exact h3.congr (fun n => (h n).symm)
  exact hs.tsum_eq

theorem two_mul_alternating_sum_sq (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (i : ℤ) ^ 2 = (-1) ^ n * ((n : ℤ) * ((n : ℤ) + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem sum_range_two_mul_split (f : ℕ → ℝ) (n : ℕ) : ∑ i ∈ Finset.range (2 * n), f i = ∑ i ∈ Finset.range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

theorem three_mul_sum_neg_two_pow (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (-2 : ℤ) ^ i = 1 - (-2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

theorem geom_sum_le_inv_one_sub (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ 1 / (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  rw [le_div_iff₀ hpos, geom_sum_mul_neg]
  have := pow_nonneg h0 n
  linarith

theorem strictMono_of_arithmetic_pos_diff (a : ℕ → ℝ) (d : ℝ) (hd : 0 < d) (h : ∀ k, a (k + 1) = a k + d) : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [h n]
  linarith

theorem strictMono_of_geometric_gt_one (a : ℕ → ℝ) (r : ℝ) (hr : 1 < r) (h0 : 0 < a 0) (h : ∀ k, a (k + 1) = r * a k) : StrictMono a := by
  have hpos : ∀ k, 0 < a k := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      rw [h k]
      exact mul_pos (lt_trans zero_lt_one hr) ih
  apply strictMono_nat_of_lt_succ
  intro k
  rw [h k]
  nlinarith [hpos k, hr]

theorem two_mul_sum_three_mul_add_two (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (3 * i + 2) = n * (3 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem six_mul_sum_Icc_sq (n : ℕ) : 6 * ∑ i ∈ Finset.Icc 1 n, i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

theorem six_mul_sum_mul_sub_self (n : ℕ) : 6 * ∑ i ∈ Finset.range n, (i : ℤ) * ((n : ℤ) - (i : ℤ)) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) + 1) := by
  have h1 : ∀ m : ℕ, 2 * ∑ i ∈ Finset.range m, (i : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have h2 : ∀ m : ℕ, 6 * ∑ i ∈ Finset.range m, (i : ℤ)^2 = (m : ℤ) * ((m : ℤ) - 1) * (2 * (m : ℤ) - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have h3 : ∑ i ∈ Finset.range n, (i : ℤ) * ((n : ℤ) - (i : ℤ))
      = (n : ℤ) * ∑ i ∈ Finset.range n, (i : ℤ) - ∑ i ∈ Finset.range n, (i : ℤ)^2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h3]
  have a := h1 n
  have b := h2 n
  linear_combination (3 * (n : ℤ)) * a - b

theorem two_dvd_fib_three_mul (n : ℕ) : 2 ∣ Nat.fib (3 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : Nat.fib (3*n+3) = Nat.fib (3*n+1) + Nat.fib (3*n+2) := Nat.fib_add_two (n := 3*n+1)
    have h2 : Nat.fib (3*n+2) = Nat.fib (3*n) + Nat.fib (3*n+1) := Nat.fib_add_two (n := 3*n)
    have h3 : 3*(n+1) = 3*n+3 := by ring
    rw [h3]
    omega

theorem fib_sq_succ_succ_eq (n : ℕ) : Nat.fib (n + 2) ^ 2 = Nat.fib (n + 1) ^ 2 + Nat.fib n * Nat.fib (n + 3) := by
  have h2 : Nat.fib (n+2) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
  have h3 : Nat.fib (n+3) = Nat.fib (n+1) + Nat.fib (n+2) := Nat.fib_add_two (n := n+1)
  rw [h3, h2]
  ring

theorem fib_le_two_pow (n : ℕ) : Nat.fib n ≤ 2 ^ n := by
  have h : ∀ n : ℕ, Nat.fib n ≤ 2 ^ n ∧ Nat.fib (n+1) ≤ 2 ^ (n+1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨h2, ?_⟩
      show Nat.fib (n+2) ≤ 2^(n+2)
      have e1 : 2^(n+1) = 2*2^n := by ring
      have e2 : 2^(n+2) = 4*2^n := by ring
      rw [Nat.fib_add_two]
      omega
  exact (h n).1

theorem int_sub_one_dvd_pow_sub_one (a : ℤ) (n : ℕ) : a - 1 ∣ a ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : a ^ (k+1) - 1 = a * (a ^ k - 1) + (a - 1) := by ring
    rw [h]
    exact dvd_add (dvd_mul_of_dvd_right ih a) (dvd_refl _)

theorem sum_cube_differences_telescope (n : ℕ) : ∑ i ∈ Finset.range n, (((i : ℤ) + 1) ^ 3 - (i : ℤ) ^ 3) = (n : ℤ) ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem mul_prod_one_add_pow_two_pow (x : ℝ) (n : ℕ) : (1 - x) * ∏ i ∈ Finset.range n, (1 + x ^ (2 ^ i)) = 1 - x ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih]
    have : x ^ (2 ^ (n+1)) = (x ^ (2 ^ n))^2 := by
      rw [pow_succ, pow_mul]
    rw [this]; ring

theorem sum_succ_mul_factorial_succ_add_one (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) * Nat.factorial (i + 1) + 1 = Nat.factorial (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ (n+1)]
    nlinarith [ih]

theorem double_sum_mul_eq_sq_sum (n : ℕ) : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, i * j = (∑ i ∈ Finset.range n, i) ^ 2 := by
  rw [sq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

theorem recurrence_double_root_closed_form (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 2) (h : ∀ n, a (n + 2) = 4 * a (n + 1) - 4 * a n) (n : ℕ) : a n = (n : ℝ) * 2 ^ n := by
  have key : ∀ n : ℕ, a n = (n : ℝ) * 2 ^ n ∧ a (n+1) = ((n+1 : ℕ) : ℝ) * 2 ^ (n+1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [h0]
      · simp [h1]
    | succ k ih =>
      obtain ⟨h₁, h₂⟩ := ih
      refine ⟨h₂, ?_⟩
      rw [h k, h₁, h₂]
      push_cast
      ring
  exact (key n).1

theorem triangular_consecutive_sum_sq (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i + ∑ i ∈ Finset.range n, i = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [Finset.sum_range_succ] at ih ⊢
    nlinarith [ih]

theorem sum_mul_three_pow_closed_form (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i : ℤ) * 3 ^ i = (2 * (n : ℤ) - 3) * 3 ^ n + 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem sum_sq_mul_two_pow_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℤ) ^ 2 * 2 ^ i = ((n : ℤ) ^ 2 - 4 * (n : ℤ) + 6) * 2 ^ n - 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [pow_succ]
    ring

theorem three_mul_geom_sum_four_add_one (n : ℕ) : 3 * (∑ i ∈ Finset.range n, 4 ^ i) + 1 = 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem alternating_sum_odd_numbers (n : ℕ) : ∑ i ∈ Finset.range n, (-1 : ℤ) ^ i * (2 * (i : ℤ) + 1) = (-1) ^ (n + 1) * (n : ℤ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_succ_div_two_pow_succ (n : ℕ) : ∑ i ∈ Finset.range n, ((i : ℝ) + 1) / 2 ^ (i + 1) = 2 - ((n : ℝ) + 2) / 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem sum_inv_sq_difference_telescope (n : ℕ) : ∑ i ∈ Finset.range n, (2 * (i : ℝ) + 3) / (((i : ℝ) + 1) ^ 2 * ((i : ℝ) + 2) ^ 2) = 1 - 1 / ((n : ℝ) + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : (n:ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n:ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n:ℝ) + 1 + 1 ≠ 0 := by positivity
    have e : (n:ℝ) + 1 + 1 = (n:ℝ) + 2 := by ring
    rw [e]
    field_simp
    ring

theorem six_mul_sum_range_sq_real (n : ℕ) : 6 * ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linear_combination ih

theorem sum_even_cubes_closed_form (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (2 * i) ^ 3 = 2 * n ^ 2 * (n + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem four_mul_sum_Icc_cubes (n : ℕ) : 4 * ∑ i ∈ Finset.Icc 1 n, i ^ 3 = n ^ 2 * (n + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

theorem three_mul_sum_Icc_pronic (n : ℕ) : 3 * ∑ i ∈ Finset.Icc 1 n, i * (i + 1) = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

theorem sum_Icc_odd_numbers (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (2 * i - 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have h : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    rw [h]
    ring

theorem two_mul_sum_range_add_offset (a : ℤ) (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (a + (i : ℤ)) = (n : ℤ) * (2 * a + (n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem sum_four_mul_add_one (n : ℕ) : ∑ i ∈ Finset.range n, (4 * (i : ℤ) + 1) = (n : ℤ) * (2 * (n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_choose_mul_three_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), n.choose i * 3 ^ i = 4 ^ n := by
  calc ∑ i ∈ Finset.range (n + 1), n.choose i * 3 ^ i
      = ∑ i ∈ Finset.range (n + 1), (3:ℕ) ^ i * 1 ^ (n - i) * (n.choose i : ℕ) := by
        apply Finset.sum_congr rfl
        intro i _
        simp [mul_comm]
    _ = (3 + 1) ^ n := (add_pow 3 1 n).symm
    _ = 4 ^ n := by norm_num

theorem seven_dvd_eight_pow_sub_one (n : ℕ) : (7 : ℤ) ∣ 8 ^ n - 1 := by
  have h := sub_dvd_pow_sub_pow (8:ℤ) 1 n
  rw [one_pow] at h
  have e : (8:ℤ) - 1 = 7 := by norm_num
  rw [e] at h
  exact h

theorem dvd_133_eleven_twelve_pow (n : ℕ) : (133 : ℤ) ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨11 * k + 12 ^ (2 * n + 1), ?_⟩
    have h1 : (11:ℤ) ^ (n + 1 + 2) = 11 ^ (n + 2) * 11 := by ring
    have h2 : (12:ℤ) ^ (2 * (n + 1) + 1) = 12 ^ (2 * n + 1) * 144 := by ring
    rw [h1, h2]
    linarith

theorem six_dvd_triple_consecutive_product (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  apply Nat.dvd_of_mod_eq_zero
  have h : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases this with h | h | h | h | h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem recurrence_three_mul_add_two_pow (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 3 * a n + 2 ^ n) (n : ℕ) : a n = 3 ^ n - 2 ^ n := by
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, ih]
    ring

theorem recurrence_two_mul_add_three_pow (a : ℕ → ℤ) (h0 : a 0 = 2) (h : ∀ n, a (n + 1) = 2 * a n + 3 ^ n) (n : ℕ) : a n = 2 ^ n + 3 ^ n := by
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, ih]
    ring

theorem recurrence_two_mul_add_index (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + (n : ℤ)) (n : ℕ) : a n = 2 ^ n - (n : ℤ) - 1 := by
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, ih]
    push_cast
    ring

theorem recurrence_roots_one_three (a : ℕ → ℝ) (h0 : a 0 = 2) (h1 : a 1 = 4) (h : ∀ n, a (n + 2) = 4 * a (n + 1) - 3 * a n) (n : ℕ) : a n = 3 ^ n + 1 := by
  have key : ∀ n, a n = 3 ^ n + 1 ∧ a (n + 1) = 3 ^ (n + 1) + 1 := by
    intro n
    induction n with
    | zero =>
      constructor
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨ih2, ?_⟩
      rw [h k, ih1, ih2]
      ring
  exact (key n).1

theorem recurrence_roots_three_neg_two (a : ℕ → ℤ) (h0 : a 0 = 2) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + 6 * a n) (n : ℕ) : a n = 3 ^ n + (-2) ^ n := by
  have key : ∀ n, a n = 3 ^ n + (-2) ^ n ∧ a (n + 1) = 3 ^ (n + 1) + (-2) ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · norm_num [h0]
      · norm_num [h1]
    | succ k ih =>
      obtain ⟨h2, h3⟩ := ih
      refine ⟨h3, ?_⟩
      have e := h k
      rw [show k + 1 + 1 = k + 2 from rfl, e, h3, h2]
      ring
  exact (key n).1

theorem recurrence_square_increments_closed_form (a : ℕ → ℕ) (h : ∀ n, a (n + 1) = a n + (n + 1) ^ 2) (n : ℕ) : 6 * a n = 6 * a 0 + n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n]
    nlinarith [ih]

theorem recurrence_even_increments_closed_form (a : ℕ → ℤ) (h : ∀ n, a (n + 1) = a n + 2 * (n : ℤ)) (n : ℕ) : a n = a 0 + (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [h k, ih]
    push_cast
    ring

theorem recurrence_sum_of_previous_terms (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = ∑ i ∈ Finset.range (n + 1), a i) (n : ℕ) : a (n + 1) = 2 ^ n := by
  induction n with
  | zero =>
    have := h 0
    simpa [h0] using this
  | succ n ih =>
    have h1 := h (n+1)
    rw [Finset.sum_range_succ, ← h n, ih] at h1
    rw [h1]
    ring

theorem recurrence_inv_odd_numbers (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n / (1 + 2 * a n)) (n : ℕ) : a n = 1 / (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih]
    have h1 : (2*(n:ℝ)+1) ≠ 0 := by positivity
    have h3 : (2*(n:ℝ)+3) ≠ 0 := by positivity
    have h2 : 1 + 2*(1/(2*(n:ℝ)+1)) = (2*n+3)/(2*n+1) := by
      field_simp
      ring
    rw [h2]
    push_cast
    have h4 : (2*((n:ℝ)+1)+1) = 2*n+3 := by ring
    rw [h4]
    field_simp

theorem arithmetic_sequence_add_index (a : ℕ → ℝ) (d : ℝ) (h : ∀ k, a (k + 1) = a k + d) (m k : ℕ) : a (m + k) = a m + (k : ℝ) * d := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : a (m + (k+1)) = a (m+k+1) := rfl
    rw [e, h, ih]
    push_cast
    ring

theorem geometric_sequence_add_index (a : ℕ → ℝ) (r : ℝ) (h : ∀ k, a (k + 1) = r * a k) (m k : ℕ) : a (m + k) = a m * r ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, h, ih]
    ring

theorem arithmetic_sequence_index_sum_eq (a : ℕ → ℝ) (d : ℝ) (h : ∀ k, a (k + 1) = a k + d) (m n p q : ℕ) (hmn : m + n = p + q) : a m + a n = a p + a q := by
  have key : ∀ k : ℕ, a k = a 0 + (k : ℝ) * d := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [h k, ih]
      push_cast
      ring
  have hc : (m : ℝ) + n = p + q := by exact_mod_cast hmn
  rw [key m, key n, key p, key q]
  linear_combination d * hc

theorem geometric_sequence_index_prod_eq (a : ℕ → ℝ) (r : ℝ) (h : ∀ k, a (k + 1) = r * a k) (m n p q : ℕ) (hmn : m + n = p + q) : a m * a n = a p * a q := by
  have hk : ∀ k, a k = a 0 * r ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [h, ih]; ring
  rw [hk m, hk n, hk p, hk q]
  have : a 0 * r ^ m * (a 0 * r ^ n) = a 0 * a 0 * r ^ (m + n) := by ring
  have h2 : a 0 * r ^ p * (a 0 * r ^ q) = a 0 * a 0 * r ^ (p + q) := by ring
  rw [this, h2, hmn]

theorem prod_odd_mul_even_eq_factorial (n : ℕ) : ∏ i ∈ Finset.range n, ((2 * i + 1) * (2 * i + 2)) = Nat.factorial (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have h : 2 * (n + 1) = (2 * n + 1) + 1 := by ring
    rw [h, Nat.factorial_succ (2 * n + 1), Nat.factorial_succ (2 * n)]
    ring

theorem prod_two_mul_succ_eq_two_pow_mul_factorial (n : ℕ) : ∏ i ∈ Finset.range n, (2 * (i + 1)) = 2 ^ n * Nat.factorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, pow_succ]
    ring

theorem prod_fermat_numbers_add_one (n : ℕ) : (∏ i ∈ Finset.range n, (2 ^ (2 ^ i) + 1)) + 1 = 2 ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : (2:ℕ)^(2^(n+1)) = (2^(2^n))^2 := by
      rw [pow_succ, pow_mul]
    rw [Finset.prod_range_succ, h2, ← ih]
    ring

theorem prod_two_pow_range_eq (n : ℕ) : ∏ i ∈ Finset.range n, (2 : ℕ) ^ i = 2 ^ (n * (n - 1) / 2) := by
  first
  | rw [Finset.prod_pow_eq_pow_sum, Finset.sum_range_id]
  | (rw [← Finset.sum_range_id]; exact Finset.prod_pow_eq_pow_sum _ _ _)

theorem fib_add_three_eq (n : ℕ) : Nat.fib (n + 3) = 2 * Nat.fib (n + 1) + Nat.fib n := by
  have h1 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two (n := n + 1)
  have h2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  omega

theorem five_dvd_fib_five_mul (n : ℕ) : 5 ∣ Nat.fib (5 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 5 * (n + 1) = 5 * n + 5 := by ring
    rw [h]
    have e1 : Nat.fib (5*n+2) = Nat.fib (5*n) + Nat.fib (5*n+1) := Nat.fib_add_two
    have e3 : Nat.fib (5*n+3) = Nat.fib (5*n+1) + Nat.fib (5*n+2) := by
      rw [show 5*n+3 = (5*n+1)+2 by omega]
      exact Nat.fib_add_two
    have e4 : Nat.fib (5*n+4) = Nat.fib (5*n+2) + Nat.fib (5*n+3) := by
      rw [show 5*n+4 = (5*n+2)+2 by omega]
      exact Nat.fib_add_two
    have e5 : Nat.fib (5*n+5) = Nat.fib (5*n+3) + Nat.fib (5*n+4) := by
      rw [show 5*n+5 = (5*n+3)+2 by omega]
      exact Nat.fib_add_two
    omega

theorem fib_add_two_le_two_mul_fib_succ (n : ℕ) : Nat.fib (n + 2) ≤ 2 * Nat.fib (n + 1) := by
  have h : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_mono (Nat.le_succ n)
  rw [Nat.fib_add_two]
  omega

theorem tendsto_partial_sums_third_pow : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, ((1 : ℝ) / 3) ^ i) Filter.atTop (nhds (3 / 2)) := by
  have h := hasSum_geometric_of_lt_one (r := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  have h2 := h.tendsto_sum_nat
  have e : (1 - (1 : ℝ) / 3)⁻¹ = 3 / 2 := by norm_num
  rw [e] at h2
  exact h2

theorem tendsto_div_succ_nat : Filter.Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 1) := by
  first
  | exact tendsto_natCast_div_add_atTop (1:ℝ)
  | (have h := (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
     rw [sub_zero] at h
     refine h.congr (fun n => ?_)
     have : ((n:ℝ) + 1) ≠ 0 := by positivity
     field_simp
     ring)

theorem tsum_neg_half_pow : ∑' n : ℕ, ((-1 : ℝ) / 2) ^ n = 2 / 3 := by
  rw [tsum_geometric_of_abs_lt_one]
  · norm_num
  · rw [abs_div]
    norm_num

theorem tsum_mul_third_pow : ∑' n : ℕ, (n : ℝ) * ((1 : ℝ) / 3) ^ n = 3 / 4 := by
  have h : ‖(1/3 : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]
    norm_num
  rw [tsum_coe_mul_geometric_of_norm_lt_one h]
  norm_num

theorem monotone_partial_sums_of_nonneg (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) : Monotone (fun n : ℕ => ∑ i ∈ Finset.range n, f i) := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (fun i _ _ => hf i)

theorem sum_range_sq_le_cube (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih, Nat.zero_le (n^2), Nat.zero_le n]

theorem geom_sum_half_lt_two (n : ℕ) : ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ i < 2 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, ((1 : ℝ) / 2) ^ i = 2 - 2 * ((1 : ℝ) / 2) ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h n]
  have : (0 : ℝ) < ((1 : ℝ) / 2) ^ n := by positivity
  linarith

theorem two_mul_add_one_le_two_pow (n : ℕ) (h : 3 ≤ n) : 2 * n + 1 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    omega

theorem two_pow_le_factorial_of_four_le (n : ℕ) (h : 4 ≤ n) : 2 ^ n ≤ Nat.factorial n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ, pow_succ]
    calc 2 ^ n * 2 ≤ Nat.factorial n * 2 := Nat.mul_le_mul_right 2 ih
      _ ≤ Nat.factorial n * (n + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (n + 1) * Nat.factorial n := by ring

theorem one_sub_sq_mul_geom_sum_sq (x : ℝ) (n : ℕ) : (1 - x ^ 2) * ∑ i ∈ Finset.range n, x ^ (2 * i) = 1 - x ^ (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h : x ^ (2 * (n + 1)) = x ^ (2 * n) * x ^ 2 := by ring
    rw [h]
    ring

theorem geom_sum_neg_one_parity (n : ℕ) : ∑ i ∈ Finset.range n, (-1 : ℤ) ^ i = if Even n then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : Even n
    · have h2 : ¬ Even (n+1) := by
        rw [Nat.even_add_one]; exact not_not.mpr h
      rw [if_pos h, if_neg h2, h.neg_one_pow]
      norm_num
    · have h2 : Even (n+1) := by
        rw [Nat.even_add_one]; exact h
      have h3 : Odd n := Nat.not_even_iff_odd.mp h
      rw [if_neg h, if_pos h2, h3.neg_one_pow]
      norm_num

theorem sum_geom_sum_two (n : ℕ) : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (i + 1), (2 : ℤ) ^ j = 2 ^ (n + 1) - (n : ℤ) - 2 := by
  have h : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), (2 : ℤ) ^ j = 2 ^ (m + 1) - 1 := by
    intro m
    induction m with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, h k]
    push_cast
    ring

theorem one_sub_sq_mul_sum_mul_pow (x : ℝ) (n : ℕ) : (1 - x) ^ 2 * ∑ i ∈ Finset.range n, (i : ℝ) * x ^ i = x - (n : ℝ) * x ^ n + ((n : ℝ) - 1) * x ^ (n + 1) := by
  induction n with
  | zero => simp <;> ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem fib_add_four_eq (n : ℕ) : (Nat.fib (n + 4) : ℤ) = 3 * (Nat.fib (n + 2) : ℤ) - (Nat.fib n : ℤ) := by
  have h1 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have h2 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have h3 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
  have h1' : (Nat.fib (n + 2) : ℤ) = Nat.fib n + Nat.fib (n + 1) := by exact_mod_cast h1
  have h2' : (Nat.fib (n + 3) : ℤ) = Nat.fib (n + 1) + Nat.fib (n + 2) := by exact_mod_cast h2
  have h3' : (Nat.fib (n + 4) : ℤ) = Nat.fib (n + 2) + Nat.fib (n + 3) := by exact_mod_cast h3
  linarith

theorem fib_add_six_eq (n : ℕ) : Nat.fib (n + 6) = 4 * Nat.fib (n + 3) + Nat.fib n := by
  have h2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have h3 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two (n := n + 1)
  have h4 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two (n := n + 2)
  have h5 : Nat.fib (n + 5) = Nat.fib (n + 3) + Nat.fib (n + 4) := Nat.fib_add_two (n := n + 3)
  have h6 : Nat.fib (n + 6) = Nat.fib (n + 4) + Nat.fib (n + 5) := Nat.fib_add_two (n := n + 4)
  omega

theorem dvd_sixty_four_nine_pow_sub_eight_mul_sub_one (n : ℕ) : (64 : ℤ) ∣ 9 ^ n - 8 * (n : ℤ) - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨9 * c + k, ?_⟩
    push_cast
    rw [pow_succ]
    linarith

theorem dvd_twenty_five_six_pow_sub_five_mul_sub_one (n : ℕ) : (25 : ℤ) ∣ 6 ^ n - 5 * (n : ℤ) - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨6*c + k, by push_cast; rw [pow_succ]; linarith⟩

theorem seven_dvd_three_pow_add_two_pow (n : ℕ) : (7 : ℤ) ∣ 3 ^ (2 * n + 1) + 2 ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : (3:ℤ)^(2*(n+1)+1) = 9 * 3^(2*n+1) := by ring
    have h2 : (2:ℤ)^(n+1+2) = 2 * 2^(n+2) := by ring
    rw [h1, h2]
    obtain ⟨k, hk⟩ := ih
    exact ⟨2*k + 3^(2*n+1), by linarith⟩

theorem thirty_dvd_fifth_power_sub_self (n : ℤ) : (30 : ℤ) ∣ n ^ 5 - n := by
  apply Int.dvd_of_emod_eq_zero
  obtain ⟨r, hr⟩ : ∃ r, n % 30 = r := ⟨_, rfl⟩
  have h0 : 0 ≤ r := by omega
  have h1 : r < 30 := by omega
  interval_cases r <;> simp [pow_succ, Int.sub_emod, Int.mul_emod, hr]

theorem recurrence_add_three_pow (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 3 ^ n) (n : ℕ) : 2 * a n = 3 ^ n - 1 := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, pow_succ]
    linarith

theorem recurrence_double_minus_one (a : ℕ → ℤ) (h0 : a 0 = 3) (h : ∀ n, a (n + 1) = 2 * a n - 1) (n : ℕ) : a n = 2 ^ (n + 1) + 1 := by
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, ih]
    ring

theorem recurrence_double_root_three (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 3) (h : ∀ n, a (n + 2) = 6 * a (n + 1) - 9 * a n) (n : ℕ) : a n = (n : ℝ) * 3 ^ n := by
  have key : ∀ n : ℕ, a n = (n : ℝ) * 3 ^ n ∧ a (n+1) = ((n+1 : ℕ) : ℝ) * 3 ^ (n+1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [h0]
      · simp [h1]
    | succ k ih =>
      obtain ⟨e1, e2⟩ := ih
      refine ⟨?_, ?_⟩
      · rw [e2]
      · have : a (k+1+1) = 6 * a (k+1) - 9 * a k := h k
        rw [this, e1, e2]
        push_cast
        ring
  exact (key n).1

theorem recurrence_ratio_succ_closed_form (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = ((n : ℝ) + 2) / ((n : ℝ) + 1) * a n) (n : ℕ) : a n = (n : ℝ) + 1 := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih]
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    push_cast
    field_simp <;> ring

theorem recurrence_double_add_two_pow_closed (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 2 ^ n) (n : ℕ) : 2 * a n = n * 2 ^ n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, pow_succ]
    nlinarith [ih]

theorem recurrence_triple_add_two (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 3 * a n + 2) (n : ℕ) : a n + 1 = 3 ^ n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, pow_succ]
    omega

theorem recurrence_cube_increments_succ (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n + 1) ^ 3) (n : ℕ) : 4 * a n = n ^ 2 * (n + 1) ^ 2 := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h]
    nlinarith [ih]

theorem tendsto_partial_sums_geometric (r : ℝ) (hr : |r| < 1) : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, r ^ i) Filter.atTop (nhds (1 / (1 - r))) := by
  have h := (hasSum_geometric_of_abs_lt_one hr).tendsto_sum_nat
  rw [one_div]
  exact h

theorem tendsto_partial_sums_inv_consecutive_products : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2))) Filter.atTop (nhds 1) := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1:ℝ)/(((i:ℝ)+1)*((i:ℝ)+2)) = 1 - 1/((n:ℝ)+1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  refine (Filter.tendsto_congr h).mpr ?_
  have := (tendsto_const_nhds (x := (1:ℝ)) (f := Filter.atTop (α := ℕ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using this

theorem tendsto_arithmetic_progression_atTop (a d : ℝ) (hd : 0 < d) : Filter.Tendsto (fun n : ℕ => a + (n : ℝ) * d) Filter.atTop Filter.atTop := by
  have h : Filter.Tendsto (fun n : ℕ => (n : ℝ) * d) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_const hd tendsto_natCast_atTop_atTop
  exact Filter.tendsto_atTop_add_const_left _ a h

theorem prod_odd_mul_two_pow_factorial (n : ℕ) : (∏ i ∈ Finset.range n, (2 * i + 1)) * (2 ^ n * Nat.factorial n) = Nat.factorial (2 * n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, show 2*(k+1) = (2*k+1)+1 by ring,
      Nat.factorial_succ (2*k+1), Nat.factorial_succ (2*k), Nat.factorial_succ k, pow_succ]
    rw [← ih]
    ring

theorem sum_range_id_eq_choose_two (n : ℕ) : ∑ i ∈ Finset.range n, i = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : (n+1).choose 2 = n.choose 1 + n.choose 2 := Nat.choose_succ_succ n 1
    have h1 : n.choose 1 = n := Nat.choose_one_right n
    omega

theorem choose_two_add_choose_two_succ (n : ℕ) : n.choose 2 + (n + 1).choose 2 = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : (k+1+1).choose 2 = (k+1).choose 1 + (k+1).choose 2 := Nat.choose_succ_succ _ _
    have h2 : (k+1).choose 2 = k.choose 1 + k.choose 2 := Nat.choose_succ_succ _ _
    rw [Nat.choose_one_right] at h1 h2
    nlinarith

theorem sum_range_id_two_mul_succ (n : ℕ) : ∑ i ∈ Finset.range (2 * n + 1), i = n * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 2*(n+1)+1 = 2*n+1+1+1 := by ring
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

theorem sum_range_mod_two (n : ℕ) : ∑ i ∈ Finset.range n, i % 2 = n / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    omega

theorem sum_range_two_mul_div_two_add (n : ℕ) : ∑ i ∈ Finset.range (2 * n), i / 2 + n = n * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 2*(n+1) = 2*n+1+1 := by ring
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : (2*n)/2 = n := by omega
    have h2 : (2*n+1)/2 = n := by omega
    rw [h1, h2]
    nlinarith [ih]

theorem sum_log_ratio_telescope (n : ℕ) : ∑ i ∈ Finset.range n, Real.log (((i : ℝ) + 2) / ((i : ℝ) + 1)) = Real.log ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : (n:ℝ) + 1 ≠ 0 := by positivity
    have h2 : ((n:ℝ) + 2) / ((n:ℝ) + 1) ≠ 0 := by positivity
    rw [← Real.log_mul h1 h2]
    have h3 : ((n:ℝ)+1) * (((n:ℝ)+2)/((n:ℝ)+1)) = (n:ℝ)+1+1 := by
      field_simp <;> ring_nf
    rw [h3]
    push_cast
    rfl

theorem sum_two_pow_div_telescope (n : ℕ) : ∑ i ∈ Finset.range n, (2 : ℝ) ^ i / ((1 + 2 ^ i) * (1 + 2 ^ (i + 1))) = 1 / 2 - 1 / (1 + 2 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hx : (0:ℝ) < 2 ^ n := by positivity
    have h1 : (1 + (2:ℝ) ^ n) ≠ 0 := by positivity
    have h2 : (1 + (2:ℝ) ^ (n+1)) ≠ 0 := by positivity
    field_simp
    ring

theorem two_mul_sum_range_id_le_sq (n : ℕ) : 2 * ∑ i ∈ Finset.range n, i ≤ n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem four_mul_sum_range_cubes_le (n : ℕ) : 4 * ∑ i ∈ Finset.range n, i ^ 3 ≤ n ^ 4 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih, sq_nonneg k, Nat.zero_le k]

theorem arithmetic_sequence_partial_sum_from_start (a : ℕ → ℝ) (d : ℝ) (h : ∀ k, a (k + 1) = a k + d) (n : ℕ) : 2 * ∑ i ∈ Finset.range n, a i = (n : ℝ) * (2 * a 0 + ((n : ℝ) - 1) * d) := by
  have h2 : ∀ n : ℕ, a n = a 0 + (n : ℝ) * d := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [h k, ih]
      push_cast
      ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, h2 n]
    push_cast
    ring

theorem arithmetic_sequence_injective (a : ℕ → ℝ) (d : ℝ) (hd : d ≠ 0) (h : ∀ k, a (k + 1) = a k + d) : Function.Injective a := by
  have key : ∀ n : ℕ, a n = a 0 + n * d := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [h n, ih]
      push_cast
      ring
  intro m n hmn
  rw [key m, key n] at hmn
  have h1 : (m : ℝ) * d = n * d := by linarith
  have h2 : (m : ℝ) = n := mul_right_cancel₀ hd h1
  exact_mod_cast h2

theorem geometric_sequence_sum_div (a : ℕ → ℝ) (r : ℝ) (hr : r ≠ 1) (h : ∀ k, a (k + 1) = r * a k) (n : ℕ) : ∑ i ∈ Finset.range n, a i = (a n - a 0) / (r - 1) := by
  have hr' : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, h n]
    rw [eq_div_iff hr', add_mul, div_mul_cancel₀ _ hr']
    ring

theorem geometric_sequence_tendsto_zero (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ k, a (k + 1) = r * a k) : Filter.Tendsto a Filter.atTop (nhds 0) := by
  have key : a = fun n => a 0 * r ^ n := by
    funext n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [h k, ih]
      ring
  rw [key]
  have := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).const_mul (a 0)
  simpa using this

theorem geometric_sequence_prod_range (a : ℕ → ℝ) (r : ℝ) (h : ∀ k, a (k + 1) = r * a k) (n : ℕ) : ∏ i ∈ Finset.range n, a i = a 0 ^ n * r ^ (∑ i ∈ Finset.range n, i) := by
  have hk : ∀ k, a k = a 0 * r ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [h k, ih]; ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Finset.sum_range_succ, hk n]
    ring

theorem sum_three_sq_add_three_add_one (n : ℕ) : ∑ i ∈ Finset.range n, (3 * i ^ 2 + 3 * i + 1) = n ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem six_mul_sum_mul_add_two (n : ℕ) : 6 * ∑ i ∈ Finset.range n, (i : ℤ) * ((i : ℤ) + 2) = (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) + 5) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem sum_even_odd_square_differences (n : ℕ) : ∑ i ∈ Finset.range n, ((2 * (i : ℤ) + 2) ^ 2 - (2 * (i : ℤ) + 1) ^ 2) = (n : ℤ) * (2 * (n : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_ite_even_count (n : ℕ) : ∑ i ∈ Finset.range n, (if Even i then (1 : ℕ) else 0) = (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
    · subst hk
      have h : Even (2*k) := even_two_mul k
      rw [if_pos h]
      omega
    · subst hk
      have h : ¬ Even (2*k+1) := by simp [Nat.even_add_one]
      rw [if_neg h]
      omega

theorem two_pow_le_two_mul_factorial (n : ℕ) : 2 ^ n ≤ 2 * Nat.factorial n := by
  induction n with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      rw [pow_succ, Nat.factorial_succ (m+1)]
      nlinarith [Nat.factorial_pos (m+1), Nat.zero_le (m * (m+1).factorial)]

theorem sum_two_pow_lt_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem alternating_sum_succ_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), (-1 : ℤ) ^ i * ((i : ℤ) + 1) = -(n : ℤ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : 2 * (k+1) = 2*k+1+1 := by ring
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : ((-1 : ℤ))^(2*k) = 1 := by rw [pow_mul]; simp
    have h2 : ((-1 : ℤ))^(2*k+1) = -1 := by rw [pow_succ, h1]; ring
    rw [h1, h2]
    push_cast
    ring

theorem alternating_sum_sq_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), (-1 : ℤ) ^ i * (i : ℤ) ^ 2 = -((n : ℤ) * (2 * (n : ℤ) - 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : (-1:ℤ)^(2*k) = 1 := by
      rw [pow_mul]; simp
    have h2 : (-1:ℤ)^(2*k+1) = -1 := by
      rw [pow_succ, h1]; simp
    rw [show 2*(k+1) = 2*k+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp only [h1, h2]
    push_cast
    ring

theorem double_sum_add_range (n : ℕ) : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ((i : ℤ) + (j : ℤ)) = (n : ℤ) ^ 2 * ((n : ℤ) - 1) := by
  have h : ∀ m : ℕ, 2 * ∑ i ∈ Finset.range m, (i:ℤ) = (m:ℤ) * ((m:ℤ) - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have h2 : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ((i:ℤ) + (j:ℤ))
      = 2 * (n:ℤ) * ∑ i ∈ Finset.range n, (i:ℤ) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [h2]
  linear_combination (n:ℤ) * h n

theorem two_mul_sum_fib_three_mul_add_one (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), Nat.fib (3 * i) + 1 = Nat.fib (3 * n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have e1 : 3 * (n + 1) = 3 * n + 3 := by ring
    have e2 : 3 * (n + 1) + 2 = 3 * n + 5 := by ring
    rw [e2, e1]
    have h1 : Nat.fib (3 * n + 5) = Nat.fib (3 * n + 3) + Nat.fib (3 * n + 4) :=
      Nat.fib_add_two
    have h2 : Nat.fib (3 * n + 4) = Nat.fib (3 * n + 2) + Nat.fib (3 * n + 3) :=
      Nat.fib_add_two
    omega

theorem self_le_fib_succ (n : ℕ) : n ≤ Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : Nat.fib (k+2) = Nat.fib k + Nat.fib (k+1) := Nat.fib_add_two
    show k + 1 ≤ Nat.fib (k+2)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have := Nat.fib_pos.mpr hk
      omega

theorem recurrence_four_mul_add_one_closed (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 4 * n + 1) (n : ℕ) : a n + n = 2 * n ^ 2 := by
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k]
    nlinarith [ih]

theorem tsum_geometric_quarter : ∑' n : ℕ, ((1 : ℝ) / 4) ^ n = 4 / 3 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem two_mul_sum_arith_int (a d : ℤ) (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (a + d * (i : ℤ)) = (n : ℤ) * (2 * a + ((n : ℤ) - 1) * d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem three_mul_sum_mul_pred_int (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (i : ℤ) * ((i : ℤ) - 1) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem twelve_mul_sum_fifth_powers (n : ℕ) : 12 * ∑ i ∈ Finset.range (n + 1), (i : ℤ) ^ 5 = (n : ℤ) ^ 2 * ((n : ℤ) + 1) ^ 2 * (2 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem two_mul_sum_Ico_id (m n : ℕ) (h : m ≤ n) : 2 * ∑ i ∈ Finset.Ico m n, (i : ℤ) = ((n : ℤ) - (m : ℤ)) * ((n : ℤ) + (m : ℤ) - 1) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn]
    push_cast
    linear_combination ih

theorem sum_Ico_odd_numbers (m n : ℕ) (h : m ≤ n) : ∑ i ∈ Finset.Ico m n, (2 * (i : ℤ) + 1) = (n : ℤ) ^ 2 - (m : ℤ) ^ 2 := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn, ih]
    push_cast
    ring

theorem sum_inv_step_two_products (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 3)) = 3 / 4 - (2 * (n : ℝ) + 3) / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    have h3 : ((n : ℝ) + 3) ≠ 0 := by positivity
    push_cast
    have h4 : ((n : ℝ) + 1 + 1) = (n : ℝ) + 2 := by ring
    have h5 : ((n : ℝ) + 1 + 2) = (n : ℝ) + 3 := by ring
    rw [h4, h5]
    field_simp
    ring

theorem tendsto_partial_sums_inv_odd_consecutive_products : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 : ℝ) / ((2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 3))) Filter.atTop (nhds (1 / 2)) := by
  have key : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 : ℝ) / ((2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 3)) = (1/2) * (1 - 1 / (2 * (n:ℝ) + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : (2 * (n:ℝ) + 1) ≠ 0 := by positivity
      have h2 : (2 * (n:ℝ) + 3) ≠ 0 := by positivity
      have h3 : (2 * ((n:ℝ) + 1) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
  have h1 : Filter.Tendsto (fun n : ℕ => 2 * (n:ℝ) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ _
      (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
  have h : Filter.Tendsto (fun n : ℕ => (1:ℝ) / (2 * (n:ℝ) + 1)) Filter.atTop (nhds 0) := by
    refine Filter.Tendsto.congr (fun n => ?_) h1.inv_tendsto_atTop
    simp [one_div]
  have h2 := ((tendsto_const_nhds (x := (1:ℝ))).sub h).const_mul (1/2 : ℝ)
  have h3 : (1/2:ℝ) * (1 - 0) = 1/2 := by norm_num
  rw [h3] at h2
  refine (Filter.tendsto_congr key).mpr ?_
  exact h2

theorem recurrence_add_inv_consecutive_products (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n + 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) (n : ℕ) : a n = 2 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero =>
    rw [h0]
    norm_num
  | succ n ih =>
    rw [h n, ih]
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    have h3 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem recurrence_roots_one_two (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 3 * a (n + 1) - 2 * a n) (n : ℕ) : a n = 2 ^ n - 1 := by
  have key : ∀ n : ℕ, a n = 2 ^ n - 1 ∧ a (n+1) = 2 ^ (n+1) - 1 := by
    intro n
    induction n with
    | zero =>
      constructor
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hk : a (k + 2) = 3 * a (k + 1) - 2 * a k := h k
      show a (k + 2) = 2 ^ (k + 2) - 1
      rw [hk, ih.1, ih.2]
      ring
  exact (key n).1

theorem recurrence_roots_three_four (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 7 * a (n + 1) - 12 * a n) (n : ℕ) : a n = 4 ^ n - 3 ^ n := by
  have key : ∀ n, a n = 4 ^ n - 3 ^ n ∧ a (n + 1) = 4 ^ (n + 1) - 3 ^ (n + 1) := by
    intro n
    induction n with
    | zero => 
      constructor
      · simp [h0]
      · simp [h1]; norm_num
    | succ k ih =>
      obtain ⟨h2, h3⟩ := ih
      refine ⟨h3, ?_⟩
      rw [h k, h2, h3]
      ring
  exact (key n).1

theorem recurrence_period_four (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = - a n) (n : ℕ) : a (n + 4) = a n := by
  have h1 : a (n + 2 + 2) = - a (n + 2) := h (n + 2)
  have h2 : a (n + 2) = - a n := h n
  have h3 : a (n + 4) = a (n + 2 + 2) := rfl
  rw [h3, h1, h2]
  ring

theorem recurrence_double_plus_one_from_one (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * a n + 1) (n : ℕ) : a n + 1 = 2 ^ (n + 1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, pow_succ 2 (n+1)]
    omega

theorem recurrence_odd_shift_square (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n + 2 * n + 3) (n : ℕ) : a n = (n + 1) ^ 2 := by
  induction n with
  | zero => simp [h0]
  | succ k ih => rw [h, ih]; ring

theorem recurrence_half_add_one_tendsto (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = a n / 2 + 1) : Filter.Tendsto a Filter.atTop (nhds 2) := by
  have hb : ∀ n, a n = 2 + (a 0 - 2) * (1/2:ℝ)^n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [h k, ih, pow_succ]
      ring
  have ht : Filter.Tendsto (fun n : ℕ => (1/2:ℝ)^n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h2 : Filter.Tendsto (fun n : ℕ => 2 + (a 0 - 2) * (1/2:ℝ)^n) Filter.atTop
      (nhds (2 + (a 0 - 2) * 0)) := (ht.const_mul (a 0 - 2)).const_add 2
  rw [mul_zero, add_zero] at h2
  exact h2.congr (fun n => (hb n).symm)

theorem recurrence_index_increments_closed_form (a : ℕ → ℤ) (h : ∀ n, a (n + 1) = a n + (n : ℤ)) (n : ℕ) : 2 * a n = 2 * a 0 + (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [h k]
    push_cast
    nlinarith [ih]

theorem strictAnti_of_geometric_lt_one (a : ℕ → ℝ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (h0 : 0 < a 0) (h : ∀ k, a (k + 1) = r * a k) : StrictAnti a := by
  have hpos : ∀ k, 0 < a k := by
    intro k
    induction k with
    | zero => exact h0
    | succ n ih => rw [h n]; exact mul_pos hr0 ih
  apply strictAnti_nat_of_succ_lt
  intro k
  rw [h k]
  have := hpos k
  nlinarith

theorem strictAnti_of_arithmetic_neg_diff (a : ℕ → ℝ) (d : ℝ) (hd : d < 0) (h : ∀ k, a (k + 1) = a k + d) : StrictAnti a := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [h n]
  linarith

theorem arithmetic_sequence_mul_le_sq (a : ℕ → ℝ) (d : ℝ) (h : ∀ k, a (k + 1) = a k + d) (k : ℕ) : a k * a (k + 2) ≤ a (k + 1) ^ 2 := by
  have h1 := h k
  have h2 : a (k+2) = a k + 2*d := by
    have h3 := h (k+1)
    rw [h1] at h3
    show a (k+1+1) = _
    linarith
  rw [h2, h1]
  nlinarith [sq_nonneg d]

theorem geometric_sequence_sq_sum (a : ℕ → ℝ) (r : ℝ) (h : ∀ k, a (k + 1) = r * a k) (n : ℕ) : (r ^ 2 - 1) * ∑ i ∈ Finset.range n, a i ^ 2 = a n ^ 2 - a 0 ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, h n]
    ring

theorem term_eq_of_partial_sums_sq (a : ℕ → ℕ) (h : ∀ n, ∑ i ∈ Finset.range n, a i = n ^ 2) (n : ℕ) : a n = 2 * n + 1 := by
  have h1 := h (n+1)
  rw [Finset.sum_range_succ, h n] at h1
  nlinarith [h1]

theorem term_eq_of_partial_sums_two_pow (a : ℕ → ℕ) (h : ∀ n, ∑ i ∈ Finset.range n, a i + 1 = 2 ^ n) (n : ℕ) : a n = 2 ^ n := by
  have h1 := h (n+1)
  have h0 := h n
  rw [Finset.sum_range_succ] at h1
  rw [pow_succ] at h1
  omega

theorem one_add_mul_geom_sum_neg (x : ℝ) (n : ℕ) : (1 + x) * ∑ i ∈ Finset.range n, (-x) ^ i = 1 - (-x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

theorem one_sub_sq_mul_geom_sum_odd_pow (x : ℝ) (n : ℕ) : (1 - x ^ 2) * ∑ i ∈ Finset.range n, x ^ (2 * i + 1) = x - x ^ (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem exp_sub_one_mul_sum_exp (n : ℕ) : (Real.exp 1 - 1) * ∑ i ∈ Finset.range n, Real.exp (i : ℝ) = Real.exp (n : ℝ) - 1 := by
  have h : ∀ i : ℕ, Real.exp (i:ℝ) = (Real.exp 1)^i := by
    intro i
    rw [← Real.exp_nat_mul]
    simp
  rw [Finset.sum_congr rfl (fun i _ => h i), h n, mul_comm, geom_sum_mul]

theorem two_mul_sqrt_sub_one_le_sum_inv_sqrt (n : ℕ) : 2 * (Real.sqrt ((n : ℝ) + 1) - 1) ≤ ∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have ha : 0 < Real.sqrt ((k:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
    have ha2 : Real.sqrt ((k:ℝ)+1)^2 = (k:ℝ)+1 := Real.sq_sqrt (by positivity)
    have hb2 : Real.sqrt (((k+1:ℕ):ℝ)+1)^2 = (k:ℝ)+1+1 := by
      push_cast
      exact Real.sq_sqrt (by positivity)
    have key : 2*(Real.sqrt (((k+1:ℕ):ℝ)+1) - Real.sqrt ((k:ℝ)+1)) ≤ 1/Real.sqrt ((k:ℝ)+1) := by
      rw [le_div_iff₀ ha]
      nlinarith [sq_nonneg (Real.sqrt (((k+1:ℕ):ℝ)+1) - Real.sqrt ((k:ℝ)+1))]
    linarith

theorem pow_three_le_three_pow (n : ℕ) : n ^ 3 ≤ 3 ^ n := by
  rcases lt_or_ge n 3 with h | h
  · interval_cases n <;> norm_num
  · induction n, h using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have h1 : (k+1)^3 ≤ 3*k^3 := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
        ring_nf
        nlinarith [Nat.zero_le (m^2), Nat.zero_le (m^3), Nat.zero_le m]
      calc (k+1)^3 ≤ 3*k^3 := h1
        _ ≤ 3*3^k := by linarith
        _ = 3^(k+1) := by ring

theorem three_dvd_fib_four_mul (n : ℕ) : 3 ∣ Nat.fib (4 * n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h4 : Nat.fib (4*k+4) = 2*Nat.fib (4*k) + 3*Nat.fib (4*k+1) := by
      have h1 : Nat.fib (4*k+2) = Nat.fib (4*k) + Nat.fib (4*k+1) := Nat.fib_add_two
      have h2 : Nat.fib (4*k+3) = Nat.fib (4*k+1) + Nat.fib (4*k+2) := Nat.fib_add_two
      have h3 : Nat.fib (4*k+4) = Nat.fib (4*k+2) + Nat.fib (4*k+3) := Nat.fib_add_two
      omega
    have e : 4*(k+1) = 4*k+4 := by ring
    rw [e, h4]
    omega

theorem fib_add_five_eq (n : ℕ) : Nat.fib (n + 5) = 5 * Nat.fib (n + 1) + 3 * Nat.fib n := by
  have h2 : Nat.fib (n+2) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
  have h3 : Nat.fib (n+3) = Nat.fib (n+1) + Nat.fib (n+2) := Nat.fib_add_two
  have h4 : Nat.fib (n+4) = Nat.fib (n+2) + Nat.fib (n+3) := Nat.fib_add_two
  have h5 : Nat.fib (n+5) = Nat.fib (n+3) + Nat.fib (n+4) := Nat.fib_add_two
  omega

theorem fib_add_four_nat_eq (n : ℕ) : Nat.fib (n + 4) = 3 * Nat.fib (n + 1) + 2 * Nat.fib n := by
  have h2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have h3 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two (n := n + 1)
  have h4 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two (n := n + 2)
  omega

theorem prod_succ_mul_succ_succ_eq_factorial (n : ℕ) : ∏ i ∈ Finset.range n, ((i + 1) * (i + 2)) = Nat.factorial n * Nat.factorial (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ (n+1), Nat.factorial_succ n]
    ring

theorem prod_succ_sq_eq_factorial_sq (n : ℕ) : ∏ i ∈ Finset.range n, (i + 1) ^ 2 = (Nat.factorial n) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    ring

theorem tsum_two_div_three_pow : ∑' n : ℕ, (2 : ℝ) / 3 ^ n = 3 := by
  have h : (fun n : ℕ => (2:ℝ) / 3 ^ n) = fun n => 2 * ((1/3 : ℝ))^n := by
    funext n
    rw [one_div, inv_pow, div_eq_mul_inv]
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem three_dvd_two_pow_sub_neg_one_pow (n : ℕ) : (3 : ℤ) ∣ 2 ^ n - (-1) ^ n := by
  have h := sub_dvd_pow_sub_pow (2 : ℤ) (-1) n
  have e : (2 : ℤ) - (-1) = 3 := by norm_num
  rw [e] at h
  exact h

theorem seven_dvd_three_add_four_odd_pow (n : ℕ) : (7 : ℤ) ∣ 3 ^ (2 * n + 1) + 4 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    have h3 : (3:ℤ)^(2*(n+1)+1) = 3^(2*n+1)*9 := by ring
    have h4 : (4:ℤ)^(2*(n+1)+1) = 4^(2*n+1)*16 := by ring
    rw [h3, h4]
    exact ⟨9*k + 4^(2*n+1), by linarith⟩

theorem eight_dvd_odd_sq_sub_one (n : ℤ) : (8 : ℤ) ∣ (2 * n + 1) ^ 2 - 1 := by
  obtain ⟨k, hk⟩ := Int.even_mul_succ_self n
  refine ⟨k, ?_⟩
  nlinarith [hk]

theorem six_dvd_cube_add_five_mul (n : ℤ) : (6 : ℤ) ∣ n ^ 3 + 5 * n := by
  rw [Int.dvd_iff_emod_eq_zero]
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;>
    simp [h, pow_succ, Int.add_emod, Int.mul_emod]

theorem sum_fib_succ_add_one (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (i + 1) + 1 = Nat.fib (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h : Nat.fib (n+3) = Nat.fib (n+1) + Nat.fib (n+2) := Nat.fib_add_two
    show _ + Nat.fib (n+1) + 1 = Nat.fib (n+3)
    omega

theorem twelve_mul_sum_mul_succ_sq (n : ℕ) : 12 * ∑ i ∈ Finset.range (n + 1), i * (i + 1) ^ 2 = n * (n + 1) * (n + 2) * (3 * n + 5) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_Icc_two_pow_add_two (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, 2 ^ i + 2 = 2 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), pow_succ 2 (k+1)]
    omega

theorem one_sub_sq_mul_sum_succ_mul_pow (x : ℝ) (n : ℕ) : (1 - x) ^ 2 * ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * x ^ i = 1 - ((n : ℝ) + 1) * x ^ n + (n : ℝ) * x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem two_mul_sum_Icc_three_pow_add_three (n : ℕ) : 2 * ∑ i ∈ Finset.Icc 1 n, 3 ^ i + 3 = 3 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, pow_succ 3 (k+1)]
    omega

theorem alternating_sum_succ_sq_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), (-1 : ℤ) ^ i * ((i : ℤ) + 1) ^ 2 = -((n : ℤ) * (2 * (n : ℤ) + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : (-1 : ℤ) ^ (2 * k) = 1 := by
      rw [pow_mul]; simp
    have h1 : (-1 : ℤ) ^ (2 * k + 1) = -1 := by
      rw [pow_succ, h, one_mul]
    have e : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, ih, h, h1]
    push_cast
    ring

theorem arithmetic_sequence_sq_diff (a : ℕ → ℝ) (d : ℝ) (h : ∀ k, a (k + 1) = a k + d) (k : ℕ) : a (k + 1) ^ 2 - a k ^ 2 = d * (a k + a (k + 1)) := by
  rw [h k]
  ring

theorem geometric_sequence_tendsto_partial_sums (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ k, a (k + 1) = r * a k) : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, a i) Filter.atTop (nhds (a 0 / (1 - r))) := by
  have ha : ∀ k, a k = a 0 * r ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [h, ih]; ring
  have h1 := ((hasSum_geometric_of_abs_lt_one hr).mul_left (a 0)).tendsto_sum_nat
  have h2 : (fun n : ℕ => ∑ i ∈ Finset.range n, a i) = (fun n : ℕ => ∑ i ∈ Finset.range n, a 0 * r ^ i) := by
    funext n
    exact Finset.sum_congr rfl (fun i _ => ha i)
  rw [h2, div_eq_mul_inv]
  exact h1

theorem geometric_sequence_summable (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ k, a (k + 1) = r * a k) : Summable a := by
  have hform : ∀ n, a n = a 0 * r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [h n, ih]
      ring
  have hs : Summable (fun n : ℕ => a 0 * r ^ n) :=
    (summable_geometric_of_abs_lt_one hr).mul_left (a 0)
  exact hs.congr (fun n => (hform n).symm)

theorem recurrence_factorial_minus_one (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = (n + 1) * a n + n) (n : ℕ) : a n + 1 = Nat.factorial n := by
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, Nat.factorial_succ, ← ih]
    ring

theorem recurrence_second_difference_two (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 2 * a (n + 1) - a n + 2) (n : ℕ) : a n = (n : ℤ) ^ 2 := by
  have key : ∀ n : ℕ, a n = (n : ℤ) ^ 2 ∧ a (n + 1) = ((n : ℤ) + 1) ^ 2 := by
    intro n
    induction n with
    | zero => simp [h0, h1]
    | succ k ih =>
      obtain ⟨h2, h3⟩ := ih
      refine ⟨by push_cast; exact h3, ?_⟩
      have := h k
      push_cast
      rw [show k + 1 + 1 = k + 2 by ring, this, h2, h3]
      ring
  exact (key n).1

theorem recurrence_alternating_sign (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = - a n) (n : ℕ) : a n = (-1) ^ n * a 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n, pow_succ]
    linarith

theorem six_mul_sum_range_succ_sq (n : ℕ) : 6 * ∑ i ∈ Finset.range n, (i + 1) ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem two_mul_sum_five_mul_add_three (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (5 * i + 3) = n * (5 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem two_mul_sum_Icc_three_mul_sub_two (n : ℕ) : 2 * ∑ i ∈ Finset.Icc 1 n, (3 * (i : ℤ) - 2) = (n : ℤ) * (3 * (n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    push_cast
    ring

theorem sum_Icc_inv_mul_succ (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / ((i : ℝ) * ((i : ℝ) + 1)) = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    have h1 : (n:ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n:ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

theorem sum_inv_three_step_products (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((3 * (i : ℝ) + 1) * (3 * (i : ℝ) + 4)) = (n : ℝ) / (3 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hk : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
    have h1 : (3 * (k:ℝ) + 1) ≠ 0 := by positivity
    have h2 : (3 * (k:ℝ) + 4) ≠ 0 := by positivity
    have h3 : (3 * ((k:ℝ) + 1) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem prod_succ_div_add_two (n : ℕ) : ∏ i ∈ Finset.range n, (((i : ℝ) + 1) / ((i : ℝ) + 2)) = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    have h1 : (n:ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n:ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n:ℝ) + 1 + 1 = n + 2 := by ring
    rw [h3]
    field_simp

theorem sum_Ico_two_pow (m n : ℕ) (h : m ≤ n) : ∑ i ∈ Finset.Ico m n, (2 : ℤ) ^ i = 2 ^ n - 2 ^ m := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn, ih]
    ring

theorem sum_fib_even_index_range_succ (n : ℕ) : ∑ i ∈ Finset.range (n + 1), Nat.fib (2 * i) + 1 = Nat.fib (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h : Nat.fib (2*k+3) = Nat.fib (2*k+1) + Nat.fib (2*k+2) := Nat.fib_add_two (n := 2*k+1)
    have e1 : 2*(k+1) = 2*k+2 := by ring
    have e2 : 2*(k+1)+1 = 2*k+3 := by ring
    rw [e2, e1]
    omega

theorem sum_choose_mul_neg_two_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℤ) * (-2) ^ i = (-1) ^ n := by
  rw [show (-1 : ℤ)^n = (-2 + 1)^n by norm_num, add_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [one_pow, mul_one, mul_comm]

theorem dvd_eleven_nine_pow_two_pow (n : ℕ) : (11 : ℤ) ∣ 3 ^ (2 * n + 2) + 2 ^ (6 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h : (3:ℤ)^(2*(k+1)+2) + 2^(6*(k+1)+1) = 9*(3^(2*k+2)+2^(6*k+1)) + 11*(5*2^(6*k+1)) := by ring
    rw [h]
    exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_right _ _)

theorem recurrence_double_add_three (a : ℕ → ℤ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * a n + 3) (n : ℕ) : a n = 2 ^ (n + 2) - 3 := by
  induction n with
  | zero => rw [h0]; norm_num
  | succ k ih =>
    rw [h k, ih]
    ring

theorem recurrence_triple_sub_two (a : ℕ → ℤ) (h0 : a 0 = 2) (h : ∀ n, a (n + 1) = 3 * a n - 2) (n : ℕ) : a n = 3 ^ n + 1 := by
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, ih]
    ring

theorem recurrence_roots_two_four (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 2) (h : ∀ n, a (n + 2) = 6 * a (n + 1) - 8 * a n) (n : ℕ) : a n = 4 ^ n - 2 ^ n := by
  have key : ∀ n : ℕ, a n = 4 ^ n - 2 ^ n ∧ a (n + 1) = 4 ^ (n + 1) - 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [h0]
      · rw [h1]; norm_num
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨ih2, ?_⟩
      rw [h k, ih1, ih2]
      ring
  exact (key n).1

theorem recurrence_roots_four_neg_two (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 6) (h : ∀ n, a (n + 2) = 2 * a (n + 1) + 8 * a n) (n : ℕ) : a n = 4 ^ n - (-2) ^ n := by
  have key : ∀ n, a n = 4 ^ n - (-2) ^ n ∧ a (n+1) = 4 ^ (n+1) - (-2) ^ (n+1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [h0]
      · norm_num [h1]
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨ih2, ?_⟩
      rw [h k, ih1, ih2]
      ring
  exact (key n).1

theorem recurrence_fib_shift (a : ℕ → ℕ) (h0 : a 0 = 1) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) (n : ℕ) : a n = Nat.fib (n + 1) := by
  have key : ∀ n, a n = Nat.fib (n + 1) ∧ a (n + 1) = Nat.fib (n + 2) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp [h0]
      · simp [h1]
    | succ k ih =>
      obtain ⟨h1', h2'⟩ := ih
      refine ⟨h2', ?_⟩
      have e : a (k + 1 + 1) = a (k + 1) + a k := h k
      rw [e, h1', h2']
      have f : Nat.fib (k + 1 + 2) = Nat.fib (k + 1) + Nat.fib (k + 1 + 1) := Nat.fib_add_two
      rw [f]
      ring
  exact (key n).1

theorem recurrence_square_increments_int (a : ℕ → ℤ) (h : ∀ n, a (n + 1) = a n + (n : ℤ) ^ 2) (n : ℕ) : 6 * a n = 6 * a 0 + (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n]
    push_cast
    linear_combination ih

theorem recurrence_one_sub (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 1 - a n) (n : ℕ) : 2 * a n = 1 - (-1) ^ n := by
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, pow_succ]
    linarith

theorem recurrence_harmonic_two (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * a n / (2 + a n)) (n : ℕ) : a n = 2 / ((n : ℝ) + 2) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih]
    push_cast
    have h1 : (n:ℝ) + 2 ≠ 0 := by positivity
    have h2 : 2 * ((n:ℝ) + 2) + 2 ≠ 0 := by positivity
    have h3 : (n:ℝ) + 1 + 2 ≠ 0 := by positivity
    field_simp
    ring

theorem recurrence_double_mul_factorial (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * (n + 1) * a n) (n : ℕ) : a n = 2 ^ n * Nat.factorial n := by
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, ih, Nat.factorial_succ, pow_succ]
    ring

theorem recurrence_factorial_sub_one_mul (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + n * Nat.factorial n) (n : ℕ) : a n + 1 = Nat.factorial n := by
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h, Nat.factorial_succ]
    nlinarith [ih]

theorem recurrence_three_mul_add_three_pow (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 3 * a n + 3 ^ n) (n : ℕ) : 3 * a n = n * 3 ^ n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, pow_succ]
    nlinarith [ih]

theorem recurrence_le_geometric_bound (a : ℕ → ℝ) (r : ℝ) (hr : 0 ≤ r) (h : ∀ n, a (n + 1) ≤ r * a n) (n : ℕ) : a n ≤ a 0 * r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc a (n+1) ≤ r * a n := h n
      _ ≤ r * (a 0 * r^n) := mul_le_mul_of_nonneg_left ih hr
      _ = a 0 * r^(n+1) := by ring

theorem recurrence_ge_arithmetic_bound (a : ℕ → ℝ) (h : ∀ n, a n + 1 ≤ a (n + 1)) (n : ℕ) : a 0 + (n : ℝ) ≤ a n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have := h k
    push_cast
    linarith

theorem arithmetic_sequence_three_sum (a : ℕ → ℝ) (d : ℝ) (h : ∀ k, a (k + 1) = a k + d) (k : ℕ) : a k + a (k + 1) + a (k + 2) = 3 * a (k + 1) := by
  have h1 := h k
  have h2 : a (k+2) = a (k+1) + d := h (k+1)
  linarith

theorem arithmetic_sequence_even_subsequence (a : ℕ → ℝ) (d : ℝ) (h : ∀ k, a (k + 1) = a k + d) (k : ℕ) : a (2 * (k + 1)) = a (2 * k) + 2 * d := by
  have e : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
  rw [e, h (2*k+1), h (2*k)]
  ring

theorem geometric_sequence_even_subsequence (a : ℕ → ℝ) (r : ℝ) (h : ∀ k, a (k + 1) = r * a k) (k : ℕ) : a (2 * (k + 1)) = r ^ 2 * a (2 * k) := by
  have e : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
  rw [e, h (2*k+1), h (2*k)]
  ring

theorem geometric_sequence_mul_symmetric (a : ℕ → ℝ) (r : ℝ) (h : ∀ k, a (k + 1) = r * a k) (k : ℕ) : a k * a (k + 3) = a (k + 1) * a (k + 2) := by
  have h1 : a (k + 1) = r * a k := h k
  have h2 : a (k + 2) = r * a (k + 1) := h (k + 1)
  have h3 : a (k + 3) = r * a (k + 2) := h (k + 2)
  rw [h3, h2, h1]
  ring

theorem arithmetic_sequence_partial_sum_second_difference (a : ℕ → ℝ) (d : ℝ) (h : ∀ k, a (k + 1) = a k + d) (n : ℕ) : ∑ i ∈ Finset.range (n + 2), a i - 2 * ∑ i ∈ Finset.range (n + 1), a i + ∑ i ∈ Finset.range n, a i = d := by
  have h2 : ∑ i ∈ Finset.range (n+2), a i = ∑ i ∈ Finset.range (n+1), a i + a (n+1) := Finset.sum_range_succ a (n+1)
  have h1 : ∑ i ∈ Finset.range (n+1), a i = ∑ i ∈ Finset.range n, a i + a n := Finset.sum_range_succ a n
  have h3 := h n
  rw [h2, h1]
  linarith

theorem arithmetic_sequence_sum_inv_telescope (a : ℕ → ℝ) (d : ℝ) (h : ∀ k, a (k + 1) = a k + d) (hne : ∀ k, a k ≠ 0) (n : ℕ) : ∑ i ∈ Finset.range n, d / (a i * a (i + 1)) = 1 / a 0 - 1 / a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 := hne n
    have h2 := hne (n+1)
    have hd : d = a (n+1) - a n := by rw [h n]; ring
    have key : d / (a n * a (n+1)) = 1 / a n - 1 / a (n+1) := by
      rw [hd]
      field_simp
    rw [key]
    ring

theorem geometric_sequence_tendsto_atTop (a : ℕ → ℝ) (r : ℝ) (hr : 1 < r) (h0 : 0 < a 0) (h : ∀ k, a (k + 1) = r * a k) : Filter.Tendsto a Filter.atTop Filter.atTop := by
  have key : ∀ n, a n = a 0 * r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [h, ih, pow_succ]
      ring
  have : a = fun n => a 0 * r ^ n := funext key
  rw [this]
  exact Filter.Tendsto.const_mul_atTop h0 (tendsto_pow_atTop_atTop_of_one_lt hr)

theorem tsum_succ_mul_half_pow : ∑' n : ℕ, ((n : ℝ) + 1) * ((1 : ℝ) / 2) ^ n = 4 := by
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := (1/2:ℝ))
    (by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num)
  have h2 := hasSum_geometric_two
  have h3 := h1.add h2
  have h4 : ∀ n : ℕ, ((n : ℝ) + 1) * ((1 : ℝ) / 2) ^ n
      = (n : ℝ) * ((1 : ℝ) / 2) ^ n + ((1 : ℝ) / 2) ^ n := by
    intro n; ring
  calc ∑' n : ℕ, ((n : ℝ) + 1) * ((1 : ℝ) / 2) ^ n
      = ∑' n : ℕ, ((n : ℝ) * ((1 : ℝ) / 2) ^ n + ((1 : ℝ) / 2) ^ n) := tsum_congr h4
    _ = (1/2:ℝ) / (1 - 1/2) ^ 2 + 2 := h3.tsum_eq
    _ = 4 := by norm_num

theorem tsum_half_pow_two_mul : ∑' n : ℕ, ((1 : ℝ) / 2) ^ (2 * n) = 4 / 3 := by
  have h : ∀ n : ℕ, ((1:ℝ)/2)^(2*n) = (1/4:ℝ)^n := by
    intro n
    rw [pow_mul]
    norm_num
  rw [tsum_congr h, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem geom_sum_ge_card (x : ℝ) (hx : 1 ≤ x) (n : ℕ) : (n : ℝ) ≤ ∑ i ∈ Finset.range n, x ^ i := by
  have h : ∑ i ∈ Finset.range n, (1:ℝ) ≤ ∑ i ∈ Finset.range n, x ^ i :=
    Finset.sum_le_sum (fun i _ => by
      first
        | exact one_le_pow₀ hx
        | exact one_le_pow_of_one_le' hx i
        | exact one_le_pow_of_one_le hx i)
  simpa using h

theorem geom_sum_le_card (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ (n : ℝ) := by
  have h := Finset.sum_le_card_nsmul (Finset.range n) (fun i => x ^ i) (1:ℝ)
    (fun i _ => pow_le_one₀ h0 h1)
  simpa using h

theorem five_mul_sum_quad_products (n : ℕ) : 5 * ∑ i ∈ Finset.range n, (i + 1) * (i + 2) * (i + 3) * (i + 4) = n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem two_mul_sum_succ_mul_choose (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), (i + 1) * n.choose i = (n + 2) * 2 ^ n := by
  have h : ∑ j ∈ Finset.range (n+1), (n+1-1-j+1) * n.choose (n+1-1-j)
      = ∑ j ∈ Finset.range (n+1), (j+1) * n.choose j :=
    Finset.sum_range_reflect (fun i => (i+1) * n.choose i) (n+1)
  calc 2 * ∑ i ∈ Finset.range (n + 1), (i + 1) * n.choose i
      = (∑ j ∈ Finset.range (n+1), (n+1-1-j+1) * n.choose (n+1-1-j))
        + ∑ j ∈ Finset.range (n+1), (j+1) * n.choose j := by
        rw [h]; ring
    _ = ∑ j ∈ Finset.range (n+1), (n+2) * n.choose j := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        have hjn : j ≤ n := by
          simp at hj; omega
        have e : n+1-1-j = n-j := by omega
        rw [e, Nat.choose_symm hjn, ← add_mul]
        congr 1
        omega
    _ = (n+2) * 2^n := by
        rw [← Finset.mul_sum, Nat.sum_range_choose]

theorem fib_sq_add_two_sub_sq (n : ℕ) : (Nat.fib (n + 2) : ℤ) ^ 2 - (Nat.fib n : ℤ) ^ 2 = (Nat.fib (2 * n + 2) : ℤ) := by
  have e : n + 1 + n + 1 = 2 * n + 2 := by ring
  have h : Nat.fib (2 * n + 2) = Nat.fib (n + 1) * Nat.fib n + Nat.fib (n + 2) * Nat.fib (n + 1) := by
    have := Nat.fib_add (n + 1) n
    rw [e] at this
    exact this
  have h2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have h3 : (Nat.fib (2 * n + 2) : ℤ) = (Nat.fib (n + 1) : ℤ) * Nat.fib n + (Nat.fib (n + 2) : ℤ) * Nat.fib (n + 1) := by
    exact_mod_cast h
  have h2' : (Nat.fib (n + 2) : ℤ) = (Nat.fib n : ℤ) + Nat.fib (n + 1) := by
    exact_mod_cast h2
  rw [h3, h2']
  ring

theorem two_mul_fib_le_fib_add_two (n : ℕ) : 2 * Nat.fib n ≤ Nat.fib (n + 2) := by
  have h : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_mono (Nat.le_succ n)
  rw [Nat.fib_add_two]
  omega

theorem sum_range_succ_div_two_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (i : ℝ) / 2 ^ i = 2 - ((n : ℝ) + 2) / 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [pow_succ]
    field_simp
    ring

theorem geom_sum_third_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, ((1 : ℝ) / 3) ^ i = 3 / 2 * (1 - ((1 : ℝ) / 3) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem sum_inv_sqrt_add_telescope (n : ℕ) : ∑ i ∈ Finset.range n, 1 / (Real.sqrt ((i : ℝ) + 1) + Real.sqrt ((i : ℝ) + 2)) = Real.sqrt ((n : ℝ) + 1) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h2 : (n:ℝ) + 1 + 1 = n + 2 := by ring
    rw [h2]
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have ha : 0 < Real.sqrt ((n:ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
    have hb : 0 < Real.sqrt ((n:ℝ) + 2) := Real.sqrt_pos.mpr (by linarith)
    have ha2 : Real.sqrt ((n:ℝ) + 1) ^ 2 = (n:ℝ) + 1 := Real.sq_sqrt (by linarith)
    have hb2 : Real.sqrt ((n:ℝ) + 2) ^ 2 = (n:ℝ) + 2 := Real.sq_sqrt (by linarith)
    have key : 1 / (Real.sqrt ((n:ℝ) + 1) + Real.sqrt ((n:ℝ) + 2)) = Real.sqrt ((n:ℝ) + 2) - Real.sqrt ((n:ℝ) + 1) := by
      rw [div_eq_iff (by linarith)]
      nlinarith
    rw [key]
    ring

theorem two_mul_double_sum_add_rect (m n : ℕ) : 2 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, ((i : ℤ) + (j : ℤ)) = (m : ℤ) * (n : ℤ) * ((m : ℤ) + (n : ℤ) - 2) := by
  have h1 : ∀ n : ℕ, 2 * ∑ j ∈ Finset.range n, (j:ℤ) = (n:ℤ) * ((n:ℤ) - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  induction m with
  | zero => simp
  | succ k ih =>
    have h2 : 2 * ∑ j ∈ Finset.range n, ((k:ℤ) + (j:ℤ)) = 2 * (n:ℤ) * (k:ℤ) + (n:ℤ) * ((n:ℤ) - 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add, h1]
      ring
    rw [Finset.sum_range_succ, mul_add, ih, h2]
    push_cast
    ring

theorem recurrence_sqrt_two_bound (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = Real.sqrt (2 + a n)) (n : ℕ) : a n ≤ 2 := by
  induction n with
  | zero => rw [h0]; norm_num
  | succ k ih =>
    rw [h k]
    rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · nlinarith

theorem tendsto_partial_sums_half_pow_succ : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ (i + 1)) Filter.atTop (nhds 1) := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ (i + 1) = 1 - ((1 : ℝ) / 2) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hf : (fun n : ℕ => ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ (i + 1)) = fun n : ℕ => 1 - ((1 : ℝ) / 2) ^ n := funext h
  rw [hf]
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
  have h3 := (tendsto_const_nhds (x := (1:ℝ)) (f := Filter.atTop (α := ℕ))).sub h2
  simpa using h3

theorem four_mul_sum_triple_products_range (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i : ℤ) * ((i : ℤ) + 1) * ((i : ℤ) + 2) = ((n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) + 1) * ((n : ℤ) + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem three_mul_sum_neg_half_pow (n : ℕ) : 3 * ∑ i ∈ Finset.range n, ((-1 : ℝ) / 2) ^ i = 2 * (1 - ((-1 : ℝ) / 2) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem two_pow_mul_factorial_le_factorial_two_mul (n : ℕ) : 2 ^ n * Nat.factorial n ≤ Nat.factorial (2 * n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by ring, Nat.factorial_succ (2*k+1), Nat.factorial_succ (2*k), pow_succ, Nat.factorial_succ k]
    have h1 : 2*(k+1) * (2^k * Nat.factorial k) ≤ 2*(k+1) * Nat.factorial (2*k) :=
      Nat.mul_le_mul_left _ ih
    have h2 : (2*k+1+1)*(1*Nat.factorial (2*k)) ≤ (2*k+1+1)*((2*k+1)*Nat.factorial (2*k)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    nlinarith [h1, h2]

end FiniteSums
