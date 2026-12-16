import Mathlib

namespace FiniteSums

theorem three_mul_sum_odd_squares (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * (i : ℤ) + 1) ^ 2 = n * (4 * (n : ℤ) ^ 2 - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem fib_shift (n k : ℕ) :
    Nat.fib (n + (k + 1)) = Nat.fib k * Nat.fib n + Nat.fib (k + 1) * Nat.fib (n + 1) := by
  rw [← add_assoc, Nat.fib_add]; ring

theorem fib_add_six_eq (n : ℕ) : Nat.fib (n + 6) = 4 * Nat.fib (n + 3) + Nat.fib n := by
  have h1 := fib_shift n 5
  have h2 := fib_shift n 2
  rw [show Nat.fib 5 = 5 from rfl, show Nat.fib (5 + 1) = 8 from rfl] at h1
  rw [show Nat.fib 2 = 1 from rfl, show Nat.fib (2 + 1) = 2 from rfl] at h2
  rw [show n + 6 = n + (5 + 1) from rfl, show n + 3 = n + (2 + 1) from rfl, h1, h2]
  ring

theorem recurrence_cube_increments (a : ℕ → ℤ) (h : ∀ n, a (n + 1) = a n + 3 * (n : ℤ) ^ 2 + 3 * (n : ℤ) + 1) (n : ℕ) : a n = a 0 + (n : ℤ) ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n, ih]
    push_cast
    ring

theorem linrec2_unique {R : Type*} [CommSemiring R] (a b : ℕ → R) (p q : R)
    (ha : ∀ n, a (n + 2) = p * a (n + 1) + q * a n)
    (hb : ∀ n, b (n + 2) = p * b (n + 1) + q * b n)
    (h0 : a 0 = b 0) (h1 : a 1 = b 1) : ∀ n, a n = b n := by
  have key : ∀ n, a n = b n ∧ a (n + 1) = b (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [show n + 1 + 1 = n + 2 from rfl, ha, hb, ih.1, ih.2]
  exact fun n => (key n).1

theorem recurrence_roots_one_two (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 3 * a (n + 1) - 2 * a n) (n : ℕ) : a n = 2 ^ n - 1 := by
  exact linrec2_unique a (fun n => (2:ℝ) ^ n - 1) 3 (-2) (fun n => by rw [h]; ring)
    (fun n => by beta_reduce; ring) (by norm_num [h0]) (by norm_num [h1]) n

theorem five_mul_sum_quad_products (n : ℕ) : 5 * ∑ i ∈ Finset.range n, (i + 1) * (i + 2) * (i + 3) * (i + 4) = n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem recurrence_geometric_closed_form (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : a n = a 0 * r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n, ih]
    ring

theorem strictMono_of_arithmetic_pos_diff (a : ℕ → ℝ) (d : ℝ) (hd : 0 < d) (h : ∀ k, a (k + 1) = a k + d) : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [h n]
  linarith

theorem recurrence_double_root_closed_form (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 2) (h : ∀ n, a (n + 2) = 4 * a (n + 1) - 4 * a n) (n : ℕ) : a n = (n : ℝ) * 2 ^ n := by
  exact linrec2_unique a (fun n => (n : ℝ) * 2 ^ n) 4 (-4) (fun n => by rw [h]; ring)
    (fun n => by beta_reduce; push_cast; ring) (by simp [h0]) (by norm_num [h1]) n

theorem geom_sum_third_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, ((1 : ℝ) / 3) ^ i = 3 / 2 * (1 - ((1 : ℝ) / 3) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem geom_rec_hasSum_general (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ k, a (k + 1) = r * a k) : HasSum a (a 0 / (1 - r)) := by
  have t := (hasSum_geometric_of_abs_lt_one hr).mul_left (a 0)
  rw [← div_eq_mul_inv] at t
  convert t using 1
  funext i
  exact recurrence_geometric_closed_form a r h i

theorem tendsto_partial_sums_half_pow_succ : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ (i + 1)) Filter.atTop (nhds 1) := by
  have t := (geom_rec_hasSum_general (fun i => ((1:ℝ)/2)^(i+1)) (1/2) (by rw [abs_of_pos] <;> norm_num) (fun k => by ring)).tendsto_sum_nat
  convert t using 2
  norm_num

theorem recurrence_alternating_sign (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = - a n) (n : ℕ) : a n = (-1) ^ n * a 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n, ih]
    ring

theorem recurrence_lucas_closed_form (a : ℕ → ℕ) (h0 : a 0 = 2) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) (n : ℕ) : (a n : ℤ) = 2 * (Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ) := by
  exact linrec2_unique (fun n => (a n : ℤ)) (fun n => 2 * (Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ)) 1 1
    (fun n => by beta_reduce; rw [h]; push_cast; ring)
    (fun n => by
      have f2 : (Nat.fib (n + 2) : ℤ) = Nat.fib n + Nat.fib (n + 1) := by
        exact_mod_cast Nat.fib_add_two
      have f3 : (Nat.fib (n + 3) : ℤ) = Nat.fib (n + 1) + Nat.fib (n + 2) := by
        exact_mod_cast Nat.fib_add_two (n := n + 1)
      show 2 * (Nat.fib (n + 3) : ℤ) - Nat.fib (n + 2)
        = 1 * (2 * (Nat.fib (n + 2) : ℤ) - Nat.fib (n + 1)) + 1 * (2 * (Nat.fib (n + 1) : ℤ) - Nat.fib n)
      linarith)
    (by simp [h0]) (by simp [h1, Nat.fib_two]) n

theorem sum_choose_mul_two_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), n.choose i * 2 ^ i = 3 ^ n := by
  rw [show (3:ℕ)^n = (2+1)^n by norm_num, add_pow]
  apply Finset.sum_congr rfl
  intro i _
  simp only [one_pow, mul_one, Nat.cast_id]
  ring

theorem sum_range_two_mul_div_two_add (n : ℕ) : ∑ i ∈ Finset.range (2 * n), i / 2 + n = n * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : (2 * n) / 2 = n := by omega
    have h2 : (2 * n + 1) / 2 = n := by omega
    rw [h1, h2]
    nlinarith [ih]

theorem fib_add_four_nat_eq (n : ℕ) : Nat.fib (n + 4) = 3 * Nat.fib (n + 1) + 2 * Nat.fib n := by
  have h1 := fib_shift n 3
  rw [show Nat.fib 3 = 2 from rfl, show Nat.fib (3 + 1) = 3 from rfl] at h1
  rw [show n + 4 = n + (3 + 1) from rfl, h1]
  ring

theorem term_eq_of_partial_sums_sq (a : ℕ → ℕ) (h : ∀ n, ∑ i ∈ Finset.range n, a i = n ^ 2) (n : ℕ) : a n = 2 * n + 1 := by
  have h1 := h (n + 1)
  rw [Finset.sum_range_succ, h n] at h1
  nlinarith [h1]

theorem tsum_succ_mul_half_pow : ∑' n : ℕ, ((n : ℝ) + 1) * ((1 : ℝ) / 2) ^ n = 4 := by
  have hr : ‖(1/2:ℝ)‖ < 1 := by norm_num
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have h2 := hasSum_geometric_of_norm_lt_one hr
  have h3 := h1.add h2
  have e : (fun n : ℕ => ((n : ℝ) + 1) * ((1 : ℝ) / 2) ^ n) = fun n : ℕ => (n : ℝ) * (1/2 : ℝ) ^ n + (1/2 : ℝ) ^ n := by
    funext n
    ring
  have h4 : HasSum (fun n : ℕ => ((n : ℝ) + 1) * ((1 : ℝ) / 2) ^ n) ((1/2 : ℝ) / (1 - 1/2) ^ 2 + (1 - 1/2 : ℝ)⁻¹) := by
    rw [e]
    exact h3
  rw [h4.tsum_eq]
  norm_num

theorem four_mul_sum_triple_products_range (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i : ℤ) * ((i : ℤ) + 1) * ((i : ℤ) + 2) = ((n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) + 1) * ((n : ℤ) + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem two_mul_sum_fib_three_mul_add_one (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), Nat.fib (3 * i) + 1 = Nat.fib (3 * n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have e2 : 3 * (n + 1) + 2 = 3 * n + 5 := by ring
    have e1 : 3 * (n + 1) = 3 * n + 3 := by ring
    rw [e2, e1]
    have h4 : Nat.fib (3 * n + 4) = Nat.fib (3 * n + 2) + Nat.fib (3 * n + 3) := Nat.fib_add_two
    have h5 : Nat.fib (3 * n + 5) = Nat.fib (3 * n + 3) + Nat.fib (3 * n + 4) := Nat.fib_add_two
    omega

theorem sum_ite_even_count (n : ℕ) : ∑ i ∈ Finset.range n, (if Even i then (1 : ℕ) else 0) = (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hn : Even n
    · rw [if_pos hn]
      rw [Nat.even_iff] at hn
      omega
    · rw [if_neg hn]
      rw [Nat.even_iff] at hn
      omega

theorem tsum_pow_add_geom (r c : ℝ) (k : ℕ) (h : r ^ 2 < 1)
    (hc : r ^ k / (1 - r) = c) : ∑' n : ℕ, r ^ (n + k) = c := by
  subst hc
  simp_rw [pow_add, tsum_mul_right, tsum_geometric_of_abs_lt_one ((sq_lt_one_iff_abs_lt_one r).1 h)]
  ring

theorem tsum_half_pow_succ_eq_one : ∑' n : ℕ, ((1 : ℝ) / 2) ^ (n + 1) = 1 := tsum_pow_add_geom _ _ 1 (by norm_num) (by norm_num)

theorem tsum_neg_half_pow : ∑' n : ℕ, ((-1 : ℝ) / 2) ^ n = 2 / 3 := tsum_pow_add_geom _ _ 0 (by norm_num) (by norm_num)

theorem geometric_sequence_add_index (a : ℕ → ℝ) (r : ℝ) (h : ∀ k, a (k + 1) = r * a k) (m k : ℕ) : a (m + k) = a m * r ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, h (m + k), ih]
    ring

theorem tendsto_partial_sums_geometric (r : ℝ) (hr : |r| < 1) : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, r ^ i) Filter.atTop (nhds (1 / (1 - r))) := by
  have h := (hasSum_geometric_of_abs_lt_one hr).tendsto_sum_nat
  rwa [← one_div] at h

theorem recurrence_triangular_closed_form (a : ℕ → ℕ) (h : ∀ n, a (n + 1) = a n + (n + 1)) (n : ℕ) : 2 * a n = 2 * a 0 + n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n]
    nlinarith [ih]

theorem recurrence_double_add_three (a : ℕ → ℤ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * a n + 3) (n : ℕ) : a n = 2 ^ (n + 2) - 3 := by
  induction n with
  | zero => rw [h0]; norm_num
  | succ n ih =>
    rw [h n, ih]
    ring

theorem strictAnti_of_geometric_lt_one (a : ℕ → ℝ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (h0 : 0 < a 0) (h : ∀ k, a (k + 1) = r * a k) : StrictAnti a := by
  have pos : ∀ n, 0 < a n := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [h n]
      exact mul_pos hr0 ih
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [h n]
  have := pos n
  nlinarith

theorem recurrence_add_inv_consecutive_products (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n + 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) (n : ℕ) : a n = 2 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => rw [h0]; norm_num
  | succ n ih =>
    rw [h n, ih]
    push_cast
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

theorem recurrence_squaring_double_exponential (a : ℕ → ℕ) (h0 : a 0 = 2) (h : ∀ n, a (n + 1) = a n ^ 2) (n : ℕ) : a n = 2 ^ (2 ^ n) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih, pow_succ 2 n, pow_mul]

theorem recurrence_fibonacci_general_initial (a : ℕ → ℕ) (h : ∀ n, a (n + 2) = a (n + 1) + a n) (n : ℕ) : a (n + 1) = a 1 * Nat.fib (n + 1) + a 0 * Nat.fib n := by
  exact linrec2_unique (fun n => a (n + 1)) (fun n => a 1 * Nat.fib (n + 1) + a 0 * Nat.fib n) 1 1
    (fun n => by simpa using h (n + 1))
    (fun n => by
      have f2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
      have f3 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
      show a 1 * Nat.fib (n + 3) + a 0 * Nat.fib (n + 2)
        = 1 * (a 1 * Nat.fib (n + 2) + a 0 * Nat.fib (n + 1)) + 1 * (a 1 * Nat.fib (n + 1) + a 0 * Nat.fib n)
      rw [f3, f2]; ring)
    (by simp) (by simpa [Nat.fib_two] using h 0) n

theorem geometric_sequence_tendsto_partial_sums (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ k, a (k + 1) = r * a k) : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, a i) Filter.atTop (nhds (a 0 / (1 - r))) := (geom_rec_hasSum_general a r hr h).tendsto_sum_nat

theorem two_mul_fib_le_fib_add_two (n : ℕ) : 2 * Nat.fib n ≤ Nat.fib (n + 2) := by
  have h2 : Nat.fib (n+2) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
  have h := Nat.fib_le_fib_succ (n := n)
  omega

end FiniteSums
