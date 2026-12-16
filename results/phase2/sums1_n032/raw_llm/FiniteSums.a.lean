import Mathlib

namespace FiniteSums

theorem sum_odd_squares_closed_form (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * (i : ℤ) + 1) ^ 2 = (n : ℤ) * (4 * (n : ℤ) ^ 2 - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem geom_closed {M : Type*} [Monoid M] (a : ℕ → M) (r : M) (h : ∀ n, a (n + 1) = r * a n) : ∀ n, a n = r ^ n * a 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [h, ih, pow_succ', mul_assoc]

theorem geometric_progression_sum_formula (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : (r - 1) * ∑ i ∈ Finset.range n, a i = a 0 * (r ^ n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, geom_closed a r h n]
    ring

theorem two_pow_le_two_mul_factorial (n : ℕ) : 2 ^ n ≤ 2 * Nat.factorial n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [pow_succ, Nat.factorial_succ]
      have h2 : 2 ≤ k + 1 := by omega
      have h3 := Nat.mul_le_mul_right (Nat.factorial k) h2
      nlinarith [h3, ih]

theorem recurrence_three_and_minus_one (a : ℕ → ℤ) (h0 : a 0 = 2) (h1 : a 1 = 2) (h : ∀ n, a (n + 2) = 2 * a (n + 1) + 3 * a n) : ∀ n, a n = 3 ^ n + (-1) ^ n := by
  have key : ∀ n, a n = 3^n + (-1)^n ∧ a (n+1) = 3^(n+1) + (-1)^(n+1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    | succ n ih =>
      obtain ⟨h1', h2'⟩ := ih
      refine ⟨h2', ?_⟩
      rw [show n + 1 + 1 = n + 2 from rfl, h n, h1', h2']
      ring
  intro n
  exact (key n).1

theorem geom_hasSum_of {r a : ℝ} (h : |r| < 1 ∧ (1 - r)⁻¹ = a) :
    HasSum (r ^ · : ℕ → ℝ) a := h.2 ▸ hasSum_geometric_of_abs_lt_one h.1

theorem tendsto_geometric_partial_sums_half : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i) Filter.atTop (nhds 2) := (geom_hasSum_of (by norm_num [abs_lt])).tendsto_sum_nat

theorem geom_sum_eq_div_of_lt_one (r : ℝ) (h1 : r < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, r ^ i = (1 - r ^ n) / (1 - r) := by
  rw [eq_div_iff (sub_pos.2 h1).ne', geom_sum_mul_neg]

theorem sum_geometric_half_lt_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i < 2 := by
  rw [geom_sum_eq_div_of_lt_one _ (by norm_num), div_lt_iff₀ (by norm_num)]
  have : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  linarith

theorem consec_prod_dvd (n k : ℕ) : Nat.factorial k ∣ ∏ i ∈ Finset.range k, (n + i) := by
  rw [← Nat.ascFactorial_eq_prod_range]
  exact Nat.factorial_dvd_ascFactorial n k

theorem six_dvd_triple_product (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  have h : Nat.factorial 3 = 6 := rfl
  simpa [Finset.prod_range_succ, h] using consec_prod_dvd n 3

theorem fib_add_four_int (n : ℕ) : (Nat.fib (n + 4) : ℤ) = 3 * (Nat.fib (n + 2) : ℤ) - (Nat.fib n : ℤ) := by
  have h1 : Nat.fib (n+4) = Nat.fib (n+2) + Nat.fib (n+3) := Nat.fib_add_two
  have h2 : Nat.fib (n+3) = Nat.fib (n+1) + Nat.fib (n+2) := Nat.fib_add_two
  have h3 : Nat.fib (n+2) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
  have h1' : (Nat.fib (n+4) : ℤ) = Nat.fib (n+2) + Nat.fib (n+3) := by exact_mod_cast h1
  have h2' : (Nat.fib (n+3) : ℤ) = Nat.fib (n+1) + Nat.fib (n+2) := by exact_mod_cast h2
  have h3' : (Nat.fib (n+2) : ℤ) = Nat.fib n + Nat.fib (n+1) := by exact_mod_cast h3
  linarith

theorem recurrence_double_minus_one (a : ℕ → ℤ) (h0 : a 0 = 3) (h : ∀ n, a (n + 1) = 2 * a n - 1) : ∀ n, a n = 2 ^ (n + 1) + 1 := by
  intro n
  induction n with
  | zero => rw [h0]; norm_num
  | succ k ih =>
    rw [h k, ih]
    ring

theorem recurrence_double_plus_three_pow (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 3 ^ n) : ∀ n, a n = 3 ^ n - 2 ^ n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h, ih]
    ring

theorem recurrence_geometric_tendsto_zero (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ n, a (n + 1) = r * a n) : Filter.Tendsto a Filter.atTop (nhds 0) := by
  have h2 := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).mul_const (a 0)
  rw [zero_mul] at h2
  rw [funext (geom_closed a r h)]
  exact h2

theorem tendsto_geometric_partial_sums_third : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 / 3 : ℝ) ^ i) Filter.atTop (nhds (3 / 2)) := (geom_hasSum_of (by norm_num [abs_lt])).tendsto_sum_nat

theorem sum_sq_mul_two_pow_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℤ) ^ 2 * 2 ^ i = ((n : ℤ) ^ 2 - 4 * (n : ℤ) + 6) * 2 ^ n - 6 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem alternating_sum_index_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), ((-1 : ℤ) ^ i) * (i : ℤ) = -(n : ℤ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : 2 * (k+1) = 2*k+1+1 := by ring
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : ((-1:ℤ))^(2*k) = 1 := by rw [pow_mul]; simp
    have h2 : ((-1:ℤ))^(2*k+1) = -1 := by rw [pow_succ, h1]; simp
    rw [h1, h2]
    push_cast
    ring

theorem sum_choose_mul_three_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), n.choose i * 3 ^ i = 4 ^ n := by
  rw [show (4:ℕ)^n = (3+1)^n by norm_num, add_pow]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_comm]

theorem geometric_sum_neg_two_int (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (-2 : ℤ) ^ i = 1 - (-2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

theorem twentyfour_dvd_four_consecutive_product (n : ℕ) : 24 ∣ n * (n + 1) * (n + 2) * (n + 3) := by
  have h : Nat.factorial 4 = 24 := rfl
  simpa [Finset.prod_range_succ, h] using consec_prod_dvd n 4

theorem tsum_geometric_neg_half : ∑' n : ℕ, (-1 / 2 : ℝ) ^ n = 2 / 3 := (geom_hasSum_of (by norm_num [abs_lt])).tsum_eq

theorem recurrence_add_three_pow (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 3 ^ n) : ∀ n, 2 * a n = 3 ^ n - 1 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, pow_succ]
    linarith

theorem recurrence_alternating_sign (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = -a n) : ∀ n, a n = (-1) ^ n * a 0 := geom_closed a (-1) (fun n => by rw [h]; ring)

theorem recurrence_triple_plus_two_pow (a : ℕ → ℤ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 3 * a n + 2 ^ n) : ∀ n, a n = 2 * 3 ^ n - 2 ^ n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    ring

theorem telescoping_sum_fourth_power_differences (n : ℕ) : ∑ i ∈ Finset.range n, (((i : ℤ) + 1) ^ 4 - (i : ℤ) ^ 4) = (n : ℤ) ^ 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_range_succ_eq_choose_two_succ (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) = (n + 1).choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : (n+1+1).choose 2 = (n+1).choose 1 + (n+1).choose 2 :=
      Nat.choose_succ_succ (n+1) 1
    rw [Nat.choose_one_right] at h
    omega

theorem telescoping_sum_log_ratio (n : ℕ) : ∑ i ∈ Finset.range n, Real.log (((i : ℝ) + 2) / ((i : ℝ) + 1)) = Real.log ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : ((k:ℝ) + 1) ≠ 0 := by positivity
    have h2 : (((k:ℝ) + 2) / ((k:ℝ) + 1)) ≠ 0 := by positivity
    rw [← Real.log_mul h1 h2]
    push_cast
    congr 1
    field_simp
    try ring

theorem geometric_sum_le_inv (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) : ∑ i ∈ Finset.range n, r ^ i ≤ 1 / (1 - r) := by
  rw [geom_sum_eq_div_of_lt_one r h1, div_le_div_iff_of_pos_right (sub_pos.2 h1)]
  linarith [pow_nonneg h0 n]

theorem choose_two_double (n : ℕ) : (2 * n).choose 2 = n * (2 * n - 1) := by
  rw [Nat.choose_two_right, mul_assoc]
  exact Nat.mul_div_cancel_left _ (by norm_num)

theorem recurrence_period_two (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = 1 - a n) : ∀ n, a (n + 2) = a n := by
  intro n
  rw [h (n + 1), h n]
  ring

theorem geometric_progression_prod_sq (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : (∏ i ∈ Finset.range n, a i) ^ 2 = (a 0) ^ (2 * n) * r ^ (n * (n - 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, mul_pow, ih, geom_closed a r h n]
    have e : (n+1)*(n+1-1) = n*(n-1) + 2*n := by
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        ring
    rw [e]
    ring

theorem sum_mod_two_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), i % 2 = n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : 2 * (k+1) = 2*k+1+1 := by ring
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    omega

theorem recurrence_averaging_invariant (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = (a (n + 1) + a n) / 2) : ∀ n, 2 * a (n + 1) + a n = 2 * a 1 + a 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : a (n+1+1) = (a (n+1) + a n)/2 := h n
    linarith

theorem sum_two_pow_lt_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have := h n
  omega

end FiniteSums
