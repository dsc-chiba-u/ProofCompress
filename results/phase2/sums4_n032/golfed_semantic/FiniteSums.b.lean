import Mathlib

namespace FiniteSums

theorem tsum_half_pow_succ_eq_one : ∑' n : ℕ, ((1 : ℝ) / 2) ^ (n + 1) = 1 := by
  simp only [pow_succ, tsum_mul_right, tsum_geometric_two]
  norm_num

theorem recurrence_triangular_closed_form (a : ℕ → ℕ) (h : ∀ n, a (n + 1) = a n + (n + 1)) (n : ℕ) : 2 * a n = 2 * a 0 + n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [h]; nlinarith

theorem three_mul_sum_odd_squares (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * (i : ℤ) + 1) ^ 2 = n * (4 * (n : ℤ) ^ 2 - 1) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem recurrence_geometric_closed_form (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : a n = a 0 * r ^ n := by
  induction n <;> simp [*, pow_succ] <;> ring

theorem recurrence_lucas_closed_form (a : ℕ → ℕ) (h0 : a 0 = 2) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) (n : ℕ) : (a n : ℤ) = 2 * (Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ) := by
  induction n using Nat.twoStepInduction
  · simp [h0]
  · simp [h1, Nat.fib_add_two]
  next n h2 h3 =>
    have e0 : (Nat.fib (n+2) : ℤ) = Nat.fib n + Nat.fib (n+1) := by
      exact_mod_cast Nat.fib_add_two
    have e1 : (Nat.fib (n+1+1) : ℤ) = Nat.fib n + Nat.fib (n+1) := by
      exact_mod_cast Nat.fib_add_two
    have e2 : (Nat.fib (n+2+1) : ℤ) = Nat.fib (n+1) + Nat.fib (n+2) := by
      exact_mod_cast Nat.fib_add_two
    have e3 : (a (n+2) : ℤ) = a (n+1) + a n := by exact_mod_cast h n
    linarith

theorem recurrence_cube_increments (a : ℕ → ℤ) (h : ∀ n, a (n + 1) = a n + 3 * (n : ℤ) ^ 2 + 3 * (n : ℤ) + 1) (n : ℕ) : a n = a 0 + (n : ℤ) ^ 3 := by
  induction n <;> simp [h, *] <;> ring

theorem recurrence_squaring_double_exponential (a : ℕ → ℕ) (h0 : a 0 = 2) (h : ∀ n, a (n + 1) = a n ^ 2) (n : ℕ) : a n = 2 ^ (2 ^ n) := by
  induction n <;> simp [*, pow_succ, pow_mul]

theorem sum_choose_mul_two_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), n.choose i * 2 ^ i = 3 ^ n := by
  rw [show (3:ℕ)^n = (2+1)^n by norm_num, add_pow]
  simp [mul_comm]

theorem strictMono_of_arithmetic_pos_diff (a : ℕ → ℝ) (d : ℝ) (hd : 0 < d) (h : ∀ k, a (k + 1) = a k + d) : StrictMono a := strictMono_nat_of_lt_succ fun n => by linarith [h n]

theorem two_step {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h : ∀ n, P n → P (n+1) → P (n+2)) (n : ℕ) : P n := by
  have key : ∀ n, P n ∧ P (n+1) := fun n => by
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ k ih => exact ⟨ih.2, h k ih.1 ih.2⟩
  exact (key n).1

theorem recurrence_double_root_closed_form (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 2) (h : ∀ n, a (n + 2) = 4 * a (n + 1) - 4 * a n) (n : ℕ) : a n = (n : ℝ) * 2 ^ n := by
  induction n using two_step with
  | h0 => simp [h0]
  | h1 => simp [h1]
  | h k ih1 ih2 => rw [h k, ih1, ih2]; push_cast; ring

theorem geometric_sequence_add_index (a : ℕ → ℝ) (r : ℝ) (h : ∀ k, a (k + 1) = r * a k) (m k : ℕ) : a (m + k) = a m * r ^ k := by
  induction k <;> simp [← add_assoc, h, *] <;> ring

theorem tsum_neg_half_pow : ∑' n : ℕ, ((-1 : ℝ) / 2) ^ n = 2 / 3 := by
  rw [tsum_geometric_of_abs_lt_one] <;> norm_num [abs_div]

theorem fib_add_six_eq (n : ℕ) : Nat.fib (n + 6) = 4 * Nat.fib (n + 3) + Nat.fib n := by
  simp only [Nat.fib_add_two]
  ring

theorem hasSum_mul_geometric_of_abs_lt_one' (a r : ℝ) (hr : |r| < 1) :
    HasSum (fun n : ℕ => a * r ^ n) (a / (1 - r)) := by
  rw [div_eq_mul_inv]
  exact (hasSum_geometric_of_abs_lt_one hr).mul_left a

theorem tendsto_partial_sums_geometric (r : ℝ) (hr : |r| < 1) : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, r ^ i) Filter.atTop (nhds (1 / (1 - r))) := by
  simpa using (hasSum_mul_geometric_of_abs_lt_one' 1 r hr).tendsto_sum_nat

theorem sum_range_two_mul_div_two_add (n : ℕ) : ∑ i ∈ Finset.range (2 * n), i / 2 + n = n * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
    nlinarith [show (2*n)/2 = n by omega, show (2*n+1)/2 = n by omega]

theorem sum_ite_even_count (n : ℕ) : ∑ i ∈ Finset.range n, (if Even i then (1 : ℕ) else 0) = (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs with h <;> rw [Nat.even_iff] at h <;> omega

theorem two_mul_sum_fib_three_mul_add_one (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), Nat.fib (3 * i) + 1 = Nat.fib (3 * n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : Nat.fib (3 * (n + 1) + 2) = Nat.fib (3 * (n + 1)) + Nat.fib (3 * n + 4) :=
      Nat.fib_add_two
    have h2 : Nat.fib (3 * n + 4) = Nat.fib (3 * n + 2) + Nat.fib (3 * (n + 1)) :=
      Nat.fib_add_two
    rw [Finset.sum_range_succ]
    omega

theorem recurrence_add_inv_consecutive_products (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n + 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) (n : ℕ) : a n = 2 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num [h0]
  | succ n ih =>
    rw [h, ih]
    push_cast
    field_simp
    ring

theorem recurrence_roots_one_two (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 3 * a (n + 1) - 2 * a n) (n : ℕ) : a n = 2 ^ n - 1 := by
  induction n using two_step with
  | h0 => norm_num [h0]
  | h1 => norm_num [h1]
  | h k ih1 ih2 => rw [h k, ih1, ih2]; ring

theorem strictAnti_of_geometric_lt_one (a : ℕ → ℝ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (h0 : 0 < a 0) (h : ∀ k, a (k + 1) = r * a k) : StrictAnti a := strictAnti_nat_of_succ_lt fun k => by
  have : 0 < a k := by induction k <;> simp_all [mul_pos]
  rw [h k]; nlinarith

theorem term_eq_of_partial_sums_sq (a : ℕ → ℕ) (h : ∀ n, ∑ i ∈ Finset.range n, a i = n ^ 2) (n : ℕ) : a n = 2 * n + 1 := by
  have := h (n+1)
  rw [Finset.sum_range_succ, h] at this
  nlinarith

theorem fib_add_four_nat_eq (n : ℕ) : Nat.fib (n + 4) = 3 * Nat.fib (n + 1) + 2 * Nat.fib n := by simp [Nat.fib_add_two]; omega

theorem geometric_sequence_tendsto_partial_sums (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ k, a (k + 1) = r * a k) : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, a i) Filter.atTop (nhds (a 0 / (1 - r))) := by
  have ha : ∀ k, a k = a 0 * r ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [h, ih]; ring
  convert (hasSum_mul_geometric_of_abs_lt_one' (a 0) r hr).tendsto_sum_nat using 2 with n
  exact Finset.sum_congr rfl fun i _ => ha i

theorem recurrence_alternating_sign (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = - a n) (n : ℕ) : a n = (-1) ^ n * a 0 := by
  induction n <;> simp_all [pow_succ]

theorem recurrence_double_add_three (a : ℕ → ℤ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * a n + 3) (n : ℕ) : a n = 2 ^ (n + 2) - 3 := by
  induction n with
  | zero => simp [h0]
  | succ k ih => rw [h, ih]; ring

theorem tsum_succ_mul_half_pow : ∑' n : ℕ, ((n : ℝ) + 1) * ((1 : ℝ) / 2) ^ n = 4 := by
  simp_rw [add_one_mul]
  rw [((hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1/2) (by rw [Real.norm_eq_abs, abs_of_pos] <;> norm_num)).add hasSum_geometric_two).tsum_eq]
  norm_num

theorem five_mul_sum_quad_products (n : ℕ) : 5 * ∑ i ∈ Finset.range n, (i + 1) * (i + 2) * (i + 3) * (i + 4) = n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem two_mul_fib_le_fib_add_two (n : ℕ) : 2 * Nat.fib n ≤ Nat.fib (n + 2) := by
  have := @Nat.fib_le_fib_succ n
  rw [Nat.fib_add_two]
  omega

theorem geom_sum_third_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, ((1 : ℝ) / 3) ^ i = 3 / 2 * (1 - ((1 : ℝ) / 3) ^ n) := by
  rw [geom_sum_eq (by norm_num)]
  ring

theorem tendsto_partial_sums_half_pow_succ : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ (i + 1)) Filter.atTop (nhds 1) := by
  convert (hasSum_mul_geometric_of_abs_lt_one' ((1 : ℝ) / 2) ((1 : ℝ) / 2) (by norm_num [abs_of_pos])).tendsto_sum_nat using 2 <;>
    first
    | exact Finset.sum_congr rfl fun i _ => by ring
    | norm_num

theorem four_mul_sum_triple_products_range (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i : ℤ) * ((i : ℤ) + 1) * ((i : ℤ) + 2) = ((n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) + 1) * ((n : ℤ) + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

end FiniteSums
