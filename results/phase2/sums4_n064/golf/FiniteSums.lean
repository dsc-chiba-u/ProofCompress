import Mathlib

namespace FiniteSums

theorem sum_range_id_double (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
  rw [mul_comm, Finset.sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]

theorem sum_fib_even_index_add_one (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (2 * i + 2) + 1 = Nat.fib (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, show 2*(n+1)+1 = 2*n+1+2 by ring, Nat.fib_add_two (n := 2*n+1),
      show 2*n+1+1 = 2*n+2 by ring]
    omega

theorem fib_cassini_int (n : ℕ) : (Nat.fib (n + 2) : ℤ) * Nat.fib n - (Nat.fib (n + 1) : ℤ) ^ 2 = (-1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [Nat.fib_add_two, Nat.cast_add] at *
    linear_combination -ih

theorem geometric_progression_sum_mul (a r : ℝ) (n : ℕ) : (r - 1) * ∑ i ∈ Finset.range n, a * r ^ i = a * (r ^ n - 1) := by rw [← Finset.mul_sum, mul_left_comm, mul_geom_sum]

theorem tsum_half_pow_succ_eq_one : ∑' n : ℕ, ((1 : ℝ) / 2) ^ (n + 1) = 1 := by
  simp only [pow_succ, tsum_mul_right, tsum_geometric_two]
  norm_num

theorem recurrence_triangular_closed_form (a : ℕ → ℕ) (h : ∀ n, a (n + 1) = a n + (n + 1)) (n : ℕ) : 2 * a n = 2 * a 0 + n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [h]; nlinarith

theorem three_mul_sum_odd_squares (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * (i : ℤ) + 1) ^ 2 = n * (4 * (n : ℤ) ^ 2 - 1) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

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
    simp only [Finset.sum_range_succ _ (n + 1), ih]
    have h2 : 2 * (∑ i ∈ Finset.range (n + 1), i) * (n + 1) = n * (n + 1) * (n + 1) := by
      rw [h n]
    nlinarith [h2]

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
  refine ((hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity) 1).mpr ?_).tsum_eq
  have h3 := (tendsto_const_nhds (x := (1:ℝ)) (f := Filter.atTop (α := ℕ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [sub_zero] at h3
  exact h3.congr fun n => (h n).symm

theorem geom_sum_le_inv_one_sub (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (sub_pos.2 h1), geom_sum_mul_neg]
  linarith [pow_nonneg h0 n]

theorem strictMono_of_arithmetic_pos_diff (a : ℕ → ℝ) (d : ℝ) (hd : 0 < d) (h : ∀ k, a (k + 1) = a k + d) : StrictMono a := strictMono_nat_of_lt_succ fun n => by linarith [h n]

theorem two_mul_sum_three_mul_add_two (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (3 * i + 2) = n * (3 * n + 1) := by
  induction n <;> simp_all [Finset.sum_range_succ, mul_add] <;> ring

theorem two_dvd_fib_three_mul (n : ℕ) : 2 ∣ Nat.fib (3 * n) := Nat.fib_dvd 3 _ (dvd_mul_right 3 n)

theorem mul_prod_one_add_pow_two_pow (x : ℝ) (n : ℕ) : (1 - x) * ∏ i ∈ Finset.range n, (1 + x ^ (2 ^ i)) = 1 - x ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, pow_succ, pow_mul]; ring

theorem double_sum_mul_eq_sq_sum (n : ℕ) : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, i * j = (∑ i ∈ Finset.range n, i) ^ 2 := by rw [sq, Finset.sum_mul_sum]

theorem recurrence_double_root_closed_form (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 2) (h : ∀ n, a (n + 2) = 4 * a (n + 1) - 4 * a n) (n : ℕ) : a n = (n : ℝ) * 2 ^ n := by
  have key : ∀ n : ℕ, a n = (n : ℝ) * 2 ^ n ∧ a (n+1) = ((n+1 : ℕ) : ℝ) * 2 ^ (n+1) := fun n => by
    induction n with
    | zero => simp [h0, h1]
    | succ k ih => exact ⟨ih.2, by rw [h k, ih.1, ih.2]; push_cast; ring⟩
  exact (key n).1

theorem sum_succ_div_two_pow_succ (n : ℕ) : ∑ i ∈ Finset.range n, ((i : ℝ) + 1) / 2 ^ (i + 1) = 2 - ((n : ℝ) + 2) / 2 ^ n := by
  induction n <;> simp_all [Finset.sum_range_succ]
  field_simp
  ring

theorem seven_dvd_eight_pow_sub_one (n : ℕ) : (7 : ℤ) ∣ 8 ^ n - 1 := by simpa using sub_dvd_pow_sub_pow (8:ℤ) 1 n

theorem recurrence_sum_of_previous_terms (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = ∑ i ∈ Finset.range (n + 1), a i) (n : ℕ) : a (n + 1) = 2 ^ n := by
  induction n with
  | zero => rw [h]; simp [h0]
  | succ n ih => rw [h, Finset.sum_range_succ, ← h, ih]; ring

theorem geometric_sequence_add_index (a : ℕ → ℝ) (r : ℝ) (h : ∀ k, a (k + 1) = r * a k) (m k : ℕ) : a (m + k) = a m * r ^ k := by
  induction k <;> simp [← add_assoc, h, *] <;> ring

theorem prod_two_mul_succ_eq_two_pow_mul_factorial (n : ℕ) : ∏ i ∈ Finset.range n, (2 * (i + 1)) = 2 ^ n * Nat.factorial n := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_range_add_one_eq_factorial]

theorem fib_add_three_eq (n : ℕ) : Nat.fib (n + 3) = 2 * Nat.fib (n + 1) + Nat.fib n := by simp [Nat.fib_add_two]; ring

theorem tsum_neg_half_pow : ∑' n : ℕ, ((-1 : ℝ) / 2) ^ n = 2 / 3 := by
  rw [tsum_geometric_of_abs_lt_one] <;> norm_num [abs_div]

theorem two_mul_add_one_le_two_pow (n : ℕ) (h : 3 ≤ n) : 2 * n + 1 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction <;> norm_num [pow_succ] at * <;> omega

theorem fib_add_six_eq (n : ℕ) : Nat.fib (n + 6) = 4 * Nat.fib (n + 3) + Nat.fib n := by
  simp only [Nat.fib_add_two]
  ring

theorem seven_dvd_three_pow_add_two_pow (n : ℕ) : (7 : ℤ) ∣ 3 ^ (2 * n + 1) + 2 ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨2*k + 3^(2*n+1), by linear_combination 2 * hk⟩

theorem tendsto_partial_sums_geometric (r : ℝ) (hr : |r| < 1) : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, r ^ i) Filter.atTop (nhds (1 / (1 - r))) := one_div (1 - r) ▸ (hasSum_geometric_of_abs_lt_one hr).tendsto_sum_nat

theorem sum_range_two_mul_div_two_add (n : ℕ) : ∑ i ∈ Finset.range (2 * n), i / 2 + n = n * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
    nlinarith [show (2*n)/2 = n by omega, show (2*n+1)/2 = n by omega]

theorem geometric_sequence_prod_range (a : ℕ → ℝ) (r : ℝ) (h : ∀ k, a (k + 1) = r * a k) (n : ℕ) : ∏ i ∈ Finset.range n, a i = a 0 ^ n * r ^ (∑ i ∈ Finset.range n, i) := by
  have hk : ∀ k, a k = a 0 * r ^ k := fun k => by
    induction k <;> simp [*, pow_succ] <;> ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Finset.sum_range_succ, hk n]
    ring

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

theorem recurrence_add_inv_consecutive_products (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n + 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) (n : ℕ) : a n = 2 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num [h0]
  | succ n ih =>
    rw [h, ih]
    push_cast
    field_simp
    ring

theorem recurrence_roots_one_two (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 3 * a (n + 1) - 2 * a n) (n : ℕ) : a n = 2 ^ n - 1 := by
  have key : ∀ n : ℕ, a n = 2 ^ n - 1 ∧ a (n+1) = 2 ^ (n+1) - 1 := fun n => by
    induction n with
    | zero => norm_num [h0, h1]
    | succ k ih => exact ⟨ih.2, by rw [h k, ih.1, ih.2]; ring⟩
  exact (key n).1

theorem recurrence_period_four (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = - a n) (n : ℕ) : a (n + 4) = a n := by rw [show n + 4 = n + 2 + 2 from rfl, h, h, neg_neg]

theorem recurrence_odd_shift_square (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n + 2 * n + 3) (n : ℕ) : a n = (n + 1) ^ 2 := by induction n <;> simp [*] <;> ring

theorem strictAnti_of_geometric_lt_one (a : ℕ → ℝ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (h0 : 0 < a 0) (h : ∀ k, a (k + 1) = r * a k) : StrictAnti a := strictAnti_nat_of_succ_lt fun k => by
  have : 0 < a k := by induction k <;> simp_all [mul_pos]
  rw [h k]; nlinarith

theorem arithmetic_sequence_mul_le_sq (a : ℕ → ℝ) (d : ℝ) (h : ∀ k, a (k + 1) = a k + d) (k : ℕ) : a k * a (k + 2) ≤ a (k + 1) ^ 2 := by
  rw [show k + 2 = k + 1 + 1 from rfl, h, h]
  nlinarith [sq_nonneg d]

theorem term_eq_of_partial_sums_sq (a : ℕ → ℕ) (h : ∀ n, ∑ i ∈ Finset.range n, a i = n ^ 2) (n : ℕ) : a n = 2 * n + 1 := by
  have := h (n+1)
  rw [Finset.sum_range_succ, h] at this
  nlinarith

theorem fib_add_five_eq (n : ℕ) : Nat.fib (n + 5) = 5 * Nat.fib (n + 1) + 3 * Nat.fib n := by
  simp only [Nat.fib_add_two]
  ring

theorem fib_add_four_nat_eq (n : ℕ) : Nat.fib (n + 4) = 3 * Nat.fib (n + 1) + 2 * Nat.fib n := by simp [Nat.fib_add_two]; omega

theorem prod_succ_sq_eq_factorial_sq (n : ℕ) : ∏ i ∈ Finset.range n, (i + 1) ^ 2 = (Nat.factorial n) ^ 2 := by rw [Finset.prod_pow, Finset.prod_range_add_one_eq_factorial]

theorem sum_fib_succ_add_one (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (i + 1) + 1 = Nat.fib (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.fib_add_two, ← ih]
    omega

theorem arithmetic_sequence_sq_diff (a : ℕ → ℝ) (d : ℝ) (h : ∀ k, a (k + 1) = a k + d) (k : ℕ) : a (k + 1) ^ 2 - a k ^ 2 = d * (a k + a (k + 1)) := by
  rw [h]
  ring

theorem geometric_sequence_tendsto_partial_sums (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ k, a (k + 1) = r * a k) : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, a i) Filter.atTop (nhds (a 0 / (1 - r))) := by
  have ha : ∀ k, a k = a 0 * r ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [h, ih]; ring
  rw [div_eq_mul_inv]
  convert ((hasSum_geometric_of_abs_lt_one hr).mul_left (a 0)).tendsto_sum_nat using 2 with n
  exact Finset.sum_congr rfl fun i _ => ha i

theorem recurrence_alternating_sign (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = - a n) (n : ℕ) : a n = (-1) ^ n * a 0 := by
  induction n <;> simp_all [pow_succ]

theorem two_mul_sum_five_mul_add_three (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (5 * i + 3) = n * (5 * n + 1) := by
  induction n <;> simp_all [Finset.sum_range_succ, mul_add] <;> ring

theorem sum_inv_three_step_products (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((3 * (i : ℝ) + 1) * (3 * (i : ℝ) + 4)) = (n : ℝ) / (3 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem recurrence_double_add_three (a : ℕ → ℤ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * a n + 3) (n : ℕ) : a n = 2 ^ (n + 2) - 3 := by
  induction n with
  | zero => simp [h0]
  | succ k ih => rw [h, ih]; ring

theorem recurrence_roots_two_four (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 2) (h : ∀ n, a (n + 2) = 6 * a (n + 1) - 8 * a n) (n : ℕ) : a n = 4 ^ n - 2 ^ n := by
  induction n using Nat.twoStepInduction
  · simp [h0]
  · norm_num [h1]
  next k ih1 ih2 => rw [h, ih1, ih2]; ring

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
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ (i + 1) = 1 - ((1 : ℝ) / 2) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  simp only [h]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ) < 1)).const_sub 1

theorem four_mul_sum_triple_products_range (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i : ℤ) * ((i : ℤ) + 1) * ((i : ℤ) + 2) = ((n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) + 1) * ((n : ℤ) + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

end FiniteSums
