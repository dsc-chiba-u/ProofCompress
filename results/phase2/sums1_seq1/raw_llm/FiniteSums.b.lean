import Mathlib

namespace FiniteSums

theorem sum_choose_mul_three_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), n.choose i * 3 ^ i = 4 ^ n := by
  rw [show (4:ℕ)^n = (3+1)^n by norm_num, add_pow]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_comm]

theorem geometric_sum_neg_two_int (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (-2 : ℤ) ^ i = 1 - (-2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_range_two_mul_const {M : Type*} [AddCommMonoid M] (f : ℕ → M) (c : M)
    (h : ∀ i, f (2 * i) + f (2 * i + 1) = c) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n), f i = n • c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n+1) = 2*n+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      add_assoc, h, succ_nsmul]

theorem alternating_sum_index_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), ((-1 : ℤ) ^ i) * (i : ℤ) = -(n : ℤ) := (sum_range_two_mul_const _ (-1) (fun i => by push_cast [pow_succ, pow_mul]; ring) n).trans (by simp)

theorem geom_hasSum_of_inv_eq {r s : ℝ} (h : |r| < 1 ∧ (1 - r)⁻¹ = s) :
    HasSum (fun n : ℕ => r ^ n) s := by
  rw [← h.2]; exact hasSum_geometric_of_abs_lt_one h.1

theorem tendsto_geometric_partial_sums_third : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 / 3 : ℝ) ^ i) Filter.atTop (nhds (3 / 2)) := (geom_hasSum_of_inv_eq (r := 1/3) (by norm_num [abs_div])).tendsto_sum_nat

theorem recurrence_geometric_tendsto_zero (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ n, a (n + 1) = r * a n) : Filter.Tendsto a Filter.atTop (nhds 0) := by
  have hform : ∀ n, a n = a 0 * r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [h, ih]
      ring
  have h1 := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).const_mul (a 0)
  rw [mul_zero] at h1
  have : a = fun n => a 0 * r ^ n := funext hform
  rw [this]
  exact h1

theorem recurrence_period_two (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = 1 - a n) : ∀ n, a (n + 2) = a n := by
  intro n
  rw [h (n + 1), h n]
  ring

theorem sum_fib_add_one (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib i + 1 = Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.fib_add_two]
    omega

theorem two_pow_le_two_mul_factorial (n : ℕ) : 2 ^ n ≤ 2 * Nat.factorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h2 : 2 * Nat.factorial n ≤ (n + 1) * Nat.factorial n :=
        Nat.mul_le_mul_right _ (by omega)
      calc 2 ^ n * 2 ≤ (2 * Nat.factorial n) * 2 := Nat.mul_le_mul_right 2 ih
        _ ≤ 2 * ((n + 1) * Nat.factorial n) := by nlinarith

theorem fib_add_four_int (n : ℕ) : (Nat.fib (n + 4) : ℤ) = 3 * (Nat.fib (n + 2) : ℤ) - (Nat.fib n : ℤ) := by
  have h1 : Nat.fib (n+4) = Nat.fib (n+2) + Nat.fib (n+3) := Nat.fib_add_two
  have h2 : Nat.fib (n+3) = Nat.fib (n+1) + Nat.fib (n+2) := Nat.fib_add_two
  have h3 : Nat.fib (n+2) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
  omega

theorem recurrence_add_three_pow (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 3 ^ n) : ∀ n, 2 * a n = 3 ^ n - 1 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, pow_succ]
    linarith

theorem telescoping_sum_fourth_power_differences (n : ℕ) : ∑ i ∈ Finset.range n, (((i : ℤ) + 1) ^ 4 - (i : ℤ) ^ 4) = (n : ℤ) ^ 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma geom_prog_closed_form_aux (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : a n = a 0 * r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h, ih]
    ring

theorem geometric_progression_sum_formula (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : (r - 1) * ∑ i ∈ Finset.range n, a i = a 0 * (r ^ n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, geom_prog_closed_form_aux a r h n]
    ring

theorem recurrence_double_plus_three_pow (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 3 ^ n) : ∀ n, a n = 3 ^ n - 2 ^ n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih, pow_succ, pow_succ]
    ring

theorem factorial_dvd_consecutive_general (n k : ℕ) : Nat.factorial k ∣ n.ascFactorial k :=
  Nat.factorial_dvd_ascFactorial n k

theorem twentyfour_dvd_four_consecutive_product (n : ℕ) : 24 ∣ n * (n + 1) * (n + 2) * (n + 3) := by
  have h := factorial_dvd_consecutive_general n 4
  simp [Nat.ascFactorial_succ, Nat.factorial] at h
  convert h using 1 <;> ring

theorem sum_sq_mul_two_pow_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℤ) ^ 2 * 2 ^ i = ((n : ℤ) ^ 2 - 4 * (n : ℤ) + 6) * 2 ^ n - 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma sum_two_pow_add_one_aux (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem sum_two_pow_lt_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := by
  have := sum_two_pow_add_one_aux n
  omega

lemma geom_sum_mul_one_sub_aux (r : ℝ) (n : ℕ) : (∑ i ∈ Finset.range n, r ^ i) * (1 - r) = 1 - r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    ring

theorem geometric_sum_le_inv (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) : ∑ i ∈ Finset.range n, r ^ i ≤ 1 / (1 - r) := by
  have hpos : 0 < 1 - r := by linarith
  rw [le_div_iff₀ hpos]
  have h := geom_sum_mul_one_sub_aux r n
  have h2 : 0 ≤ r ^ n := pow_nonneg h0 n
  linarith

theorem sum_odd_squares_closed_form (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * (i : ℤ) + 1) ^ 2 = (n : ℤ) * (4 * (n : ℤ) ^ 2 - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem recurrence_alternating_sign (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = -a n) : ∀ n, a n = (-1) ^ n * a 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h, ih, pow_succ]
    ring

theorem sum_geometric_half_lt_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i < 2 := by
  have h := geom_sum_mul_one_sub_aux (1/2 : ℝ) n
  have h2 : 0 < (1/2 : ℝ) ^ n := by positivity
  linarith

theorem recurrence_triple_plus_two_pow (a : ℕ → ℤ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 3 * a n + 2 ^ n) : ∀ n, a n = 2 * 3 ^ n - 2 ^ n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih]
    ring

theorem sum_range_succ_eq_choose_two_succ (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) = (n + 1).choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : (n + 1 + 1).choose 2 = (n + 1).choose 1 + (n + 1).choose 2 :=
      Nat.choose_succ_succ' (n + 1) 1
    rw [h, Nat.choose_one_right]
    omega

theorem choose_two_double (n : ℕ) : (2 * n).choose 2 = n * (2 * n - 1) := by
  rw [Nat.choose_two_right]
  have : 2*n*(2*n-1) = 2*(n*(2*n-1)) := by ring
  rw [this]
  exact Nat.mul_div_cancel_left _ (by norm_num)

theorem geometric_progression_prod_sq (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : (∏ i ∈ Finset.range n, a i) ^ 2 = (a 0) ^ (2 * n) * r ^ (n * (n - 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, mul_pow, ih, geom_prog_closed_form_aux a r h n]
    have e : (n+1)*(n+1-1) = n*(n-1) + 2*n := by
      rcases n with _ | m
      · norm_num
      · simp only [Nat.add_sub_cancel]
        ring
    rw [e, pow_add]
    ring

theorem sum_mod_two_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), i % 2 = n := (sum_range_two_mul_const _ 1 (fun i => by beta_reduce; omega) n).trans (by simp)

theorem tsum_geometric_neg_half : ∑' n : ℕ, (-1 / 2 : ℝ) ^ n = 2 / 3 := by
  rw [tsum_geometric_of_abs_lt_one (by norm_num [abs_div])]
  norm_num

theorem six_dvd_triple_product (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  have h := factorial_dvd_consecutive_general n 3
  simp [Nat.ascFactorial_succ, Nat.factorial] at h
  convert h using 1 <;> ring

theorem recurrence_three_and_minus_one (a : ℕ → ℤ) (h0 : a 0 = 2) (h1 : a 1 = 2) (h : ∀ n, a (n + 2) = 2 * a (n + 1) + 3 * a n) : ∀ n, a n = 3 ^ n + (-1) ^ n := by
  intro n
  have key : ∀ n, a n = 3 ^ n + (-1) ^ n ∧ a (n + 1) = 3 ^ (n + 1) + (-1) ^ (n + 1) := by
    intro n
    induction n with
    | zero => 
      constructor
      · rw [h0]; norm_num
      · norm_num [h1]
    | succ n ih =>
      obtain ⟨h_a, h_b⟩ := ih
      refine ⟨h_b, ?_⟩
      rw [h, h_b, h_a]
      ring
  exact (key n).1

theorem recurrence_averaging_invariant (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = (a (n + 1) + a n) / 2) : ∀ n, 2 * a (n + 1) + a n = 2 * a 1 + a 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : a (n+1+1) = (a (n+1) + a n)/2 := h n
    linarith

theorem recurrence_double_minus_one (a : ℕ → ℤ) (h0 : a 0 = 3) (h : ∀ n, a (n + 1) = 2 * a n - 1) : ∀ n, a n = 2 ^ (n + 1) + 1 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih, pow_succ 2 (n + 1)]
    ring

theorem tendsto_geometric_partial_sums_half : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i) Filter.atTop (nhds 2) := (geom_hasSum_of_inv_eq (r := 1/2) (by norm_num [abs_div])).tendsto_sum_nat

theorem telescoping_sum_log_ratio (n : ℕ) : ∑ i ∈ Finset.range n, Real.log (((i : ℝ) + 2) / ((i : ℝ) + 1)) = Real.log ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : ((n:ℝ)+1) ≠ 0 := by positivity
    have h2 : ((n:ℝ)+2)/((n:ℝ)+1) ≠ 0 := by positivity
    rw [← Real.log_mul h1 h2]
    push_cast
    have h3 : ((n:ℝ)+1) * (((n:ℝ)+2)/((n:ℝ)+1)) = (n:ℝ)+1+1 := by
      field_simp <;> ring
    rw [h3]

end FiniteSums
