import Mathlib

namespace FiniteSums

theorem geometric_sum_le_inv (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) : ∑ i ∈ Finset.range n, r ^ i ≤ 1 / (1 - r) := by
  have h : 0 < 1 - r := by linarith
  rw [le_div_iff₀ h, geom_sum_mul_neg]
  have := pow_nonneg h0 n
  linarith

theorem geom_hasSum_of {r s : ℝ} (h : |r| < 1 ∧ (1 - r)⁻¹ = s) :
    HasSum (fun n : ℕ => r ^ n) s :=
  h.2 ▸ hasSum_geometric_of_abs_lt_one h.1

theorem tsum_geometric_neg_half : ∑' n : ℕ, (-1 / 2 : ℝ) ^ n = 2 / 3 := (geom_hasSum_of (by norm_num [abs_lt])).tsum_eq

theorem geom_closed_form (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) : ∀ n, a n = r ^ n * a 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n, ih]
    ring

theorem recurrence_alternating_sign (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = -a n) : ∀ n, a n = (-1) ^ n * a 0 := geom_closed_form a (-1) (fun n => by rw [h n]; ring)

theorem telescoping_sum_log_ratio (n : ℕ) : ∑ i ∈ Finset.range n, Real.log (((i : ℝ) + 2) / ((i : ℝ) + 1)) = Real.log ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [Finset.sum_range_succ, ih, ← Real.log_mul hn (by positivity)]
    congr 1
    push_cast
    field_simp <;> ring

theorem recurrence_double_minus_one (a : ℕ → ℤ) (h0 : a 0 = 3) (h : ∀ n, a (n + 1) = 2 * a n - 1) : ∀ n, a n = 2 ^ (n + 1) + 1 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    ring

theorem recurrence_triple_plus_two_pow (a : ℕ → ℤ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 3 * a n + 2 ^ n) : ∀ n, a n = 2 * 3 ^ n - 2 ^ n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    ring

theorem sum_choose_mul_three_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), n.choose i * 3 ^ i = 4 ^ n := by
  rw [show (4:ℕ)^n = (3+1)^n by norm_num, add_pow]
  apply Finset.sum_congr rfl
  intro i _
  simp only [one_pow, mul_one, Nat.cast_id]
  ring

theorem recurrence_geometric_tendsto_zero (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ n, a (n + 1) = r * a n) : Filter.Tendsto a Filter.atTop (nhds 0) := by
  have hform := geom_closed_form a r h
  have h1 := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr
  have hlim := h1.mul_const (a 0)
  rw [zero_mul] at hlim
  exact hlim.congr (fun n => (hform n).symm)

theorem telescoping_sum_fourth_power_differences (n : ℕ) : ∑ i ∈ Finset.range n, (((i : ℤ) + 1) ^ 4 - (i : ℤ) ^ 4) = (n : ℤ) ^ 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem two_pow_le_two_mul_factorial (n : ℕ) : 2 ^ n ≤ 2 * Nat.factorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Nat.factorial_succ, pow_succ]
      have h1 : 1 * n.factorial ≤ n * n.factorial :=
        Nat.mul_le_mul_right n.factorial (show 1 ≤ n from hn)
      nlinarith [Nat.factorial_pos n]

theorem sum_sq_mul_two_pow_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℤ) ^ 2 * 2 ^ i = ((n : ℤ) ^ 2 - 4 * (n : ℤ) + 6) * 2 ^ n - 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_odd_squares_closed_form (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * (i : ℤ) + 1) ^ 2 = (n : ℤ) * (4 * (n : ℤ) ^ 2 - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem choose_two_double (n : ℕ) : (2 * n).choose 2 = n * (2 * n - 1) := by
  rw [Nat.choose_two_right, mul_assoc]
  exact Nat.mul_div_cancel_left _ (by norm_num)

theorem recurrence_averaging_invariant (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = (a (n + 1) + a n) / 2) : ∀ n, 2 * a (n + 1) + a n = 2 * a 1 + a 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : a (n + 1 + 1) = (a (n + 1) + a n) / 2 := h n
    rw [h2]
    linarith

theorem geom_sum_mul_add_one_eq {R} [CommSemiring R] (x : R) (n : ℕ) :
    (∑ i ∈ Finset.range n, x ^ i) * x + 1 = ∑ i ∈ Finset.range n, x ^ i + x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, add_right_comm, ih, pow_succ]

theorem sum_two_pow_lt_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := by
  have := geom_sum_mul_add_one_eq 2 n
  omega

theorem recurrence_double_plus_three_pow (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 3 ^ n) : ∀ n, a n = 3 ^ n - 2 ^ n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    ring

theorem factorial_dvd_consecutive_prod (n k : ℕ) :
    Nat.factorial k ∣ ∏ i ∈ Finset.range k, (n + i) := by
  have h : ∀ k, n.ascFactorial k = ∏ i ∈ Finset.range k, (n + i) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.prod_range_succ, Nat.ascFactorial_succ, ih, mul_comm]
  rw [← h]
  exact Nat.factorial_dvd_ascFactorial n k

theorem twentyfour_dvd_four_consecutive_product (n : ℕ) : 24 ∣ n * (n + 1) * (n + 2) * (n + 3) := by
  have := factorial_dvd_consecutive_prod n 4
  rw [show Nat.factorial 4 = 24 by rfl] at this
  simpa [Finset.prod_range_succ, mul_assoc] using this

theorem recurrence_three_and_minus_one (a : ℕ → ℤ) (h0 : a 0 = 2) (h1 : a 1 = 2) (h : ∀ n, a (n + 2) = 2 * a (n + 1) + 3 * a n) : ∀ n, a n = 3 ^ n + (-1) ^ n := by
  have key : ∀ n, a n = 3 ^ n + (-1) ^ n ∧ a (n + 1) = 3 ^ (n + 1) + (-1) ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · norm_num [h0]
      · norm_num [h1]
    | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨ih2, ?_⟩
      rw [h n, ih1, ih2]
      ring
  intro n
  exact (key n).1

theorem geometric_sum_neg_two_int (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (-2 : ℤ) ^ i = 1 - (-2) ^ n := by
  linarith [geom_sum_mul_add_one_eq (-2 : ℤ) n]

theorem sum_range_two_mul_pairs {M : Type*} [AddCommMonoid M] (f : ℕ → M) (c : M)
    (h : ∀ k, f (2 * k) + f (2 * k + 1) = c) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n), f i = n • c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      add_assoc, ih, h, succ_nsmul]

theorem sum_mod_two_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), i % 2 = n := by
  rw [sum_range_two_mul_pairs _ 1 (fun k => by omega)]
  simp

theorem sum_fib_add_one (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib i + 1 = Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.fib_add_two]
    omega

theorem sum_geometric_half_lt_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i < 2 := by
  linarith [geom_sum_mul_add_one_eq (1 / 2 : ℝ) n, pow_pos (by norm_num : (0:ℝ) < 1 / 2) n]

theorem fib_add_four_int (n : ℕ) : (Nat.fib (n + 4) : ℤ) = 3 * (Nat.fib (n + 2) : ℤ) - (Nat.fib n : ℤ) := by
  have h1 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have h2 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have h3 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
  have g1 : (Nat.fib (n + 2) : ℤ) = Nat.fib n + Nat.fib (n + 1) := by exact_mod_cast h1
  have g2 : (Nat.fib (n + 3) : ℤ) = Nat.fib (n + 1) + Nat.fib (n + 2) := by exact_mod_cast h2
  have g3 : (Nat.fib (n + 4) : ℤ) = Nat.fib (n + 2) + Nat.fib (n + 3) := by exact_mod_cast h3
  linarith

theorem recurrence_add_three_pow (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 3 ^ n) : ∀ n, 2 * a n = 3 ^ n - 1 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, mul_add, ih]
    ring

theorem sum_range_succ_eq_choose_two_succ (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) = (n + 1).choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : (n + 2).choose 2 = (n + 1).choose 1 + (n + 1).choose 2 :=
      Nat.choose_succ_succ (n + 1) 1
    rw [Nat.choose_one_right] at h
    show (n + 1).choose 2 + (n + 1) = (n + 2).choose 2
    omega

theorem geometric_progression_prod_sq (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : (∏ i ∈ Finset.range n, a i) ^ 2 = (a 0) ^ (2 * n) * r ^ (n * (n - 1)) := by
  have hform := geom_closed_form a r h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, mul_pow, ih, hform n]
    have e : (n+1)*(n+1-1) = n*(n-1) + 2*n := by
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        ring
    rw [e]
    ring

theorem recurrence_period_two (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = 1 - a n) : ∀ n, a (n + 2) = a n := by
  intro n
  rw [h (n + 1), h n]
  ring

theorem six_dvd_triple_product (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  have := factorial_dvd_consecutive_prod n 3
  rw [show Nat.factorial 3 = 6 by rfl] at this
  simpa [Finset.prod_range_succ, mul_assoc] using this

theorem geometric_progression_sum_formula (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : (r - 1) * ∑ i ∈ Finset.range n, a i = a 0 * (r ^ n - 1) := by
  have hform := geom_closed_form a r h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, hform n]
    ring

theorem tendsto_geometric_partial_sums_half : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i) Filter.atTop (nhds 2) := (geom_hasSum_of (by norm_num [abs_lt])).tendsto_sum_nat

theorem alternating_sum_index_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), ((-1 : ℤ) ^ i) * (i : ℤ) = -(n : ℤ) := by
  rw [sum_range_two_mul_pairs _ (-1) fun k => by simp [pow_succ, pow_mul] <;> ring]
  simp

theorem tendsto_geometric_partial_sums_third : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 / 3 : ℝ) ^ i) Filter.atTop (nhds (3 / 2)) := (geom_hasSum_of (by norm_num [abs_lt])).tendsto_sum_nat

end FiniteSums
