import Mathlib

namespace FiniteSums

theorem recurrence_add_inv_consecutive_products (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n + 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) (n : ℕ) : a n = 2 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => rw [h0]; norm_num
  | succ n ih =>
    rw [h, ih]
    push_cast
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

theorem recurrence_lucas_closed_form (a : ℕ → ℕ) (h0 : a 0 = 2) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) (n : ℕ) : (a n : ℤ) = 2 * (Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ) := by
  have key : ∀ n, (a n : ℤ) = 2 * (Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ) ∧
      (a (n + 1) : ℤ) = 2 * (Nat.fib (n + 2) : ℤ) - (Nat.fib (n + 1) : ℤ) := by
    intro n
    induction n with
    | zero => simp [h0, h1]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have e1 : (a (k+2) : ℤ) = a (k+1) + a k := by
        rw [h k]; push_cast; ring
      have f1 : (Nat.fib (k+3) : ℤ) = Nat.fib (k+1) + Nat.fib (k+2) := by
        rw [show k+3 = (k+1)+2 from rfl, Nat.fib_add_two]; push_cast; ring
      have f2 : (Nat.fib (k+2) : ℤ) = Nat.fib k + Nat.fib (k+1) := by
        rw [Nat.fib_add_two]; push_cast; ring
      show (a (k+2) : ℤ) = 2 * (Nat.fib (k + 3) : ℤ) - (Nat.fib (k + 2) : ℤ)
      linarith [ih.1, ih.2, e1, f1, f2]
  exact (key n).1

theorem recurrence_squaring_double_exponential (a : ℕ → ℕ) (h0 : a 0 = 2) (h : ∀ n, a (n + 1) = a n ^ 2) (n : ℕ) : a n = 2 ^ (2 ^ n) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih, ← pow_mul, pow_succ 2 n]

theorem geom_sum_third_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, ((1 : ℝ) / 3) ^ i = 3 / 2 * (1 - ((1 : ℝ) / 3) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem sum_range_two_mul_div_two_add (n : ℕ) : ∑ i ∈ Finset.range (2 * n), i / 2 + n = n * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : (2 * n) / 2 = n := by omega
    have h2 : (2 * n + 1) / 2 = n := by omega
    rw [h1, h2]
    nlinarith [ih]

theorem two_mul_sum_fib_three_mul_add_one (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), Nat.fib (3 * i) + 1 = Nat.fib (3 * n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h1 : Nat.fib (3*(n+1)+2) = Nat.fib (3*n+3) + Nat.fib (3*n+4) := by
      rw [show 3*(n+1)+2 = (3*n+3)+2 by ring]
      exact Nat.fib_add_two
    have h2 : Nat.fib (3*n+4) = Nat.fib (3*n+2) + Nat.fib (3*n+3) := by
      rw [show 3*n+4 = (3*n+2)+2 by ring]
      exact Nat.fib_add_two
    have h0 : Nat.fib (3*(n+1)) = Nat.fib (3*n+3) := by
      rw [show 3*(n+1) = 3*n+3 by ring]
    omega

theorem strictAnti_of_geometric_lt_one (a : ℕ → ℝ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (h0 : 0 < a 0) (h : ∀ k, a (k + 1) = r * a k) : StrictAnti a := by
  have pos : ∀ k, 0 < a k := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih => rw [h]; exact mul_pos hr0 ih
  apply strictAnti_nat_of_succ_lt
  intro k
  rw [h]
  nlinarith [pos k]

theorem recurrence_double_root_closed_form (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 2) (h : ∀ n, a (n + 2) = 4 * a (n + 1) - 4 * a n) (n : ℕ) : a n = (n : ℝ) * 2 ^ n := by
  have key : ∀ n : ℕ, a n = (n : ℝ) * 2 ^ n ∧ a (n + 1) = ((n + 1 : ℕ) : ℝ) * 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [h0]
      · norm_num [h1]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [h k, ih.1, ih.2]
      push_cast
      ring
  exact (key n).1

lemma half_pow_succ_partial_sum_aux (n : ℕ) : ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ (i + 1) = 1 - ((1 : ℝ) / 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem tendsto_partial_sums_half_pow_succ : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ (i + 1)) Filter.atTop (nhds 1) := by
  have hpow : Filter.Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h2 := (tendsto_const_nhds (x := (1:ℝ))).sub hpow
  rw [sub_zero] at h2
  have : (fun n : ℕ => ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ (i + 1)) = fun n : ℕ => 1 - ((1 : ℝ) / 2) ^ n :=
    funext half_pow_succ_partial_sum_aux
  rw [this]
  exact h2

theorem three_mul_sum_odd_squares (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * (i : ℤ) + 1) ^ 2 = n * (4 * (n : ℤ) ^ 2 - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem tendsto_partial_sums_geometric (r : ℝ) (hr : |r| < 1) : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, r ^ i) Filter.atTop (nhds (1 / (1 - r))) := by
  have h := (hasSum_geometric_of_abs_lt_one hr).tendsto_sum_nat
  rw [one_div]
  exact h

theorem tsum_neg_half_pow : ∑' n : ℕ, ((-1 : ℝ) / 2) ^ n = 2 / 3 := by
  have h : |((-1 : ℝ) / 2)| < 1 := by
    rw [abs_lt]; constructor <;> norm_num
  rw [tsum_geometric_of_abs_lt_one h]
  norm_num

theorem tsum_succ_mul_half_pow : ∑' n : ℕ, ((n : ℝ) + 1) * ((1 : ℝ) / 2) ^ n = 4 := by
  have hn : ‖(1/2 : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hn
  have h3 := h1.add hasSum_geometric_two
  have : (fun n : ℕ => ((n : ℝ) + 1) * ((1 : ℝ) / 2) ^ n) = fun n : ℕ => (n : ℝ) * ((1 : ℝ) / 2) ^ n + ((1 : ℝ) / 2) ^ n := by
    funext n; ring
  rw [this, h3.tsum_eq]
  norm_num

theorem sum_choose_mul_two_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), n.choose i * 2 ^ i = 3 ^ n := by
  rw [show (3:ℕ)^n = (2+1)^n by norm_num, add_pow]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_comm]

theorem strictMono_of_arithmetic_pos_diff (a : ℕ → ℝ) (d : ℝ) (hd : 0 < d) (h : ∀ k, a (k + 1) = a k + d) : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [h]
  linarith

theorem recurrence_triangular_closed_form (a : ℕ → ℕ) (h : ∀ n, a (n + 1) = a n + (n + 1)) (n : ℕ) : 2 * a n = 2 * a 0 + n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n]
    nlinarith [ih]

theorem five_mul_sum_quad_products (n : ℕ) : 5 * ∑ i ∈ Finset.range n, (i + 1) * (i + 2) * (i + 3) * (i + 4) = n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem tsum_half_pow_succ_eq_one : ∑' n : ℕ, ((1 : ℝ) / 2) ^ (n + 1) = 1 := by
  have : (fun n : ℕ => ((1 : ℝ) / 2) ^ (n + 1)) = fun n : ℕ => ((1 : ℝ) / 2) ^ n * (1 / 2) := by
    funext n; rw [pow_succ]
  rw [this, tsum_mul_right, tsum_geometric_two]
  norm_num

theorem term_eq_of_partial_sums_sq (a : ℕ → ℕ) (h : ∀ n, ∑ i ∈ Finset.range n, a i = n ^ 2) (n : ℕ) : a n = 2 * n + 1 := by
  have h1 := h (n + 1)
  rw [Finset.sum_range_succ, h n] at h1
  nlinarith [h1]

theorem recurrence_geometric_closed_form (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : a n = a 0 * r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h, ih]
    ring

theorem recurrence_double_add_three (a : ℕ → ℤ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * a n + 3) (n : ℕ) : a n = 2 ^ (n + 2) - 3 := by
  induction n with
  | zero => rw [h0]; norm_num
  | succ n ih =>
    rw [h, ih]
    ring

theorem recurrence_alternating_sign (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = - a n) (n : ℕ) : a n = (-1) ^ n * a 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h, ih]
    ring

theorem fib_add_four_nat_eq (n : ℕ) : Nat.fib (n + 4) = 3 * Nat.fib (n + 1) + 2 * Nat.fib n := by
  have h1 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := by
    rw [show n + 4 = (n + 2) + 2 by ring]
    exact Nat.fib_add_two
  have h2 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := by
    rw [show n + 3 = (n + 1) + 2 by ring]
    exact Nat.fib_add_two
  have h3 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  omega

theorem two_mul_fib_le_fib_add_two (n : ℕ) : 2 * Nat.fib n ≤ Nat.fib (n + 2) := by
  have h := Nat.fib_add_two (n := n)
  have h2 : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_le_fib_succ
  omega

theorem recurrence_roots_one_two (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 3 * a (n + 1) - 2 * a n) (n : ℕ) : a n = 2 ^ n - 1 := by
  have key : ∀ n : ℕ, a n = 2 ^ n - 1 ∧ a (n + 1) = 2 ^ (n + 1) - 1 := by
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

theorem geometric_sequence_tendsto_partial_sums (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ k, a (k + 1) = r * a k) : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, a i) Filter.atTop (nhds (a 0 / (1 - r))) := by
  have hf : (fun n : ℕ => ∑ i ∈ Finset.range n, a i) = fun n : ℕ => a 0 * ∑ i ∈ Finset.range n, r ^ i := by
    funext n
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact recurrence_geometric_closed_form a r h i
  rw [hf]
  have := (tendsto_partial_sums_geometric r hr).const_mul (a 0)
  rw [mul_one_div] at this
  exact this

theorem sum_ite_even_count (n : ℕ) : ∑ i ∈ Finset.range n, (if Even i then (1 : ℕ) else 0) = (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases he : Even n
    · rw [if_pos he]
      have := Nat.even_iff.mp he
      omega
    · rw [if_neg he]
      have : ¬ n % 2 = 0 := fun h => he (Nat.even_iff.mpr h)
      omega

theorem fib_add_six_eq (n : ℕ) : Nat.fib (n + 6) = 4 * Nat.fib (n + 3) + Nat.fib n := by
  have e0 : Nat.fib (n + 6) = Nat.fib (n + 4) + Nat.fib (n + 5) := by
    rw [show n + 6 = (n + 4) + 2 by ring]
    exact Nat.fib_add_two
  have e1 : Nat.fib (n + 5) = Nat.fib (n + 3) + Nat.fib (n + 4) := by
    rw [show n + 5 = (n + 3) + 2 by ring]
    exact Nat.fib_add_two
  have e2 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := by
    rw [show n + 4 = (n + 2) + 2 by ring]
    exact Nat.fib_add_two
  have e3 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := by
    rw [show n + 3 = (n + 1) + 2 by ring]
    exact Nat.fib_add_two
  have e4 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  omega

theorem four_mul_sum_triple_products_range (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i : ℤ) * ((i : ℤ) + 1) * ((i : ℤ) + 2) = ((n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) + 1) * ((n : ℤ) + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem recurrence_cube_increments (a : ℕ → ℤ) (h : ∀ n, a (n + 1) = a n + 3 * (n : ℤ) ^ 2 + 3 * (n : ℤ) + 1) (n : ℕ) : a n = a 0 + (n : ℤ) ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h, ih]
    push_cast
    ring

theorem geometric_sequence_add_index (a : ℕ → ℝ) (r : ℝ) (h : ∀ k, a (k + 1) = r * a k) (m k : ℕ) : a (m + k) = a m * r ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show m + (k + 1) = (m + k) + 1 from rfl, h, ih]
    ring

end FiniteSums
