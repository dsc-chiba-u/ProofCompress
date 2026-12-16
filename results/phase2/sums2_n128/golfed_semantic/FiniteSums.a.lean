import Mathlib

namespace FiniteSums

theorem sum_range_id_double (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by rw [mul_comm, Finset.sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]

theorem sum_first_odd_numbers (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem geom_sum_real_div (x : ℝ) (hx : x ≠ 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i = (x ^ n - 1) / (x - 1) := geom_sum_eq hx n

theorem geom_sum_mul_comm_ring (R : Type*) [CommRing R] (x : R) (n : ℕ) : (x - 1) * ∑ i ∈ Finset.range n, x ^ i = x ^ n - 1 := mul_geom_sum x n

theorem telescoping_sum_recip_product (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp <;> ring

theorem arith_sum_explicit (a d : ℝ) (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (a + (i : ℝ) * d) = (n : ℝ) * (2 * a + ((n : ℝ) - 1) * d) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem sum_fib_odd_index (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (2 * i + 1) = Nat.fib (2 * n) := by
  induction n <;> simp [Finset.sum_range_succ, *, mul_add, Nat.fib_add_two]

theorem sum_fib_even_index (n : ℕ) : ∑ i ∈ Finset.range (n + 1), Nat.fib (2 * i) + 1 = Nat.fib (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, show 2*(k+1)+1 = 2*k+1+2 by ring, Nat.fib_add_two,
      show 2*(k+1) = 2*k+1+1 by ring]
    omega

theorem sum_mul_choose_double (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i * n.choose i = n * 2 ^ n := by
  have h2 : ∑ i ∈ Finset.range (n+1), (n-i) * n.choose i = ∑ i ∈ Finset.range (n+1), i * n.choose i := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp at hi
    rw [Nat.add_sub_cancel, Nat.choose_symm (by omega), Nat.sub_sub_self (by omega)]
  rw [two_mul]
  nth_rw 2 [← h2]
  rw [← Finset.sum_add_distrib, ← Nat.sum_range_choose, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp at hi
  rw [← add_mul, Nat.add_sub_cancel' (by omega)]

theorem second_order_recurrence_two_three (a : ℕ → ℤ) (h0 : a 0 = 2) (h1 : a 1 = 5) (h : ∀ n, a (n + 2) = 5 * a (n + 1) - 6 * a n) : ∀ n, a n = 2 ^ n + 3 ^ n := Nat.twoStepInduction (by norm_num [h0]) (by norm_num [h1]) fun n p q => by rw [h, p, q]; ring

theorem fib_cassini_int (n : ℕ) : ((Nat.fib (n + 1) : ℤ)) ^ 2 = (Nat.fib n : ℤ) * (Nat.fib (n + 2) : ℤ) + (-1) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [Nat.fib_add_two, Nat.cast_add] at *
    linear_combination -ih

theorem tsum_geometric_one_third : ∑' n : ℕ, (1 / 3 : ℝ) ^ n = 3 / 2 := by
  rw [tsum_geometric_of_lt_one] <;> norm_num

theorem partial_sum_half_pow_lt_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i < 2 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  linarith [h n, pow_pos (by norm_num : (0:ℝ) < 1/2) n]

theorem sum_mul_two_pow_int (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℤ) * 2 ^ i = ((n : ℤ) - 2) * 2 ^ n + 2 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem recurrence_odd_increments_square (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 2 * n + 1) : ∀ n, a n = n ^ 2 := by
  intro n
  induction n with
  | zero => simpa
  | succ k ih => rw [h, ih]; ring

theorem recurrence_factorial_closed_form (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = (n + 1) * a n) : ∀ n, a n = n.factorial := by
  intro n
  induction n <;> simp [*, Nat.factorial_succ]

theorem geom_sum_with_coeff (a r : ℝ) (hr : r ≠ 1) (n : ℕ) : ∑ i ∈ Finset.range n, a * r ^ i = a * (1 - r ^ n) / (1 - r) := by
  rw [← Finset.mul_sum, geom_sum_eq hr, mul_div_assoc, ← neg_div_neg_eq, neg_sub, neg_sub]

theorem alternating_sum_squares (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (i : ℤ) ^ 2 = (-1) ^ n * (n : ℤ) * ((n : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem tendsto_partial_sums_half_pow : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i) Filter.atTop (nhds 2) := hasSum_geometric_two.tendsto_sum_nat

theorem fibonacci_recurrence_eq_fib (a : ℕ → ℕ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, a n = Nat.fib n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [h0]
    | 1, _ => simp [h1]
    | n+2, ih =>
      rw [h, ih (n+1) (by omega), ih n (by omega), Nat.fib_add_two]
      ring

theorem second_order_recurrence_linear (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = 2 * a (n + 1) - a n) : ∀ n, a n = a 0 + (n : ℝ) * (a 1 - a 0) := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h1 h2 => rw [h, h1, h2]; push_cast; ring

theorem prod_one_sub_inv_succ_succ (n : ℕ) : ∏ i ∈ Finset.range n, (1 - 1 / ((i : ℝ) + 2)) = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp
    ring

theorem sum_three_consecutive_product_four_mul (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i + 1) * (i + 2) * (i + 3) = n * (n + 1) * (n + 2) * (n + 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem recurrence_add_index_closed_form (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = a n + (n : ℝ)) : ∀ n, 2 * a n = 2 * a 0 + (n : ℝ) * ((n : ℝ) - 1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h]
    push_cast
    nlinarith

theorem fib_add_three_eq (n : ℕ) : Nat.fib (n + 3) = 2 * Nat.fib (n + 1) + Nat.fib n := by
  have : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  omega

theorem fib_add_four_int (n : ℕ) : (Nat.fib (n + 4) : ℤ) = 3 * (Nat.fib (n + 2) : ℤ) - (Nat.fib n : ℤ) := by
  have a : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have b : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have c : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
  omega

theorem lucas_recurrence_closed_form (a : ℕ → ℤ) (h0 : a 0 = 2) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, a n = 2 * (Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ) := by
  intro n
  induction n using Nat.twoStepInduction <;> simp_all [Nat.fib_add_two] <;> linarith

theorem sum_odd_cubes_int (n : ℕ) : ∑ i ∈ Finset.range n, (2 * (i : ℤ) + 1) ^ 3 = (n : ℤ) ^ 2 * (2 * (n : ℤ) ^ 2 - 1) := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem sum_Icc_id_double (n : ℕ) : 2 * ∑ i ∈ Finset.Icc 1 n, i = n * (n + 1) := by
  induction n <;> simp [Finset.sum_Icc_succ_top, mul_add, *] <;> ring

theorem prod_fermat_numbers_add_one (n : ℕ) : (∏ i ∈ Finset.range n, (2 ^ (2 ^ i) + 1)) + 1 = 2 ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, pow_succ, pow_mul, ← ih]; ring

theorem prod_one_add_pow_two_pow_mul (x : ℝ) (n : ℕ) : (1 - x) * ∏ i ∈ Finset.range n, (1 + x ^ (2 ^ i)) = 1 - x ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, pow_succ 2 k, pow_mul]
    ring

theorem prod_two_mul_succ_eq (n : ℕ) : ∏ i ∈ Finset.range n, (2 * (i + 1)) = 2 ^ n * n.factorial := by
  simp [Finset.prod_mul_distrib, Finset.prod_range_add_one_eq_factorial]

theorem tsum_nat_mul_half_pow : ∑' n : ℕ, (n : ℝ) * (1 / 2 : ℝ) ^ n = 2 := by
  rw [tsum_coe_mul_geometric_of_norm_lt_one (by norm_num [Real.norm_eq_abs] : ‖(1/2:ℝ)‖ < 1)]
  norm_num

theorem arith_recurrence_shift (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n k : ℕ) : a (n + k) = a n + (k : ℝ) * d := by induction k <;> simp [← add_assoc, *] <;> ring

theorem geom_recurrence_shift (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n k : ℕ) : a (n + k) = a n * r ^ k := by
  induction k <;> simp [*, ← add_assoc] <;> ring

theorem arith_recurrence_mean (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : a (n + 2) + a n = 2 * a (n + 1) := by linarith [h n, h (n + 1)]

theorem sum_geom_recurrence_mul (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : (r - 1) * ∑ i ∈ Finset.range n, a i = a 0 * (r ^ n - 1) := by
  have ha : ∀ n, a n = a 0 * r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [h, ih]; ring
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, ha k]
    ring

theorem recurrence_add_two_pow (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 2 ^ n) : ∀ n, a n + 1 = 2 ^ n := fun n => by induction n <;> simp_all [pow_succ] <;> omega

theorem recurrence_triangular_nat (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n + 1)) : ∀ n, 2 * a n = n * (n + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [h]; nlinarith

theorem recurrence_add_succ_sq (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n + 1) ^ 2) : ∀ n, 6 * a n = n * (n + 1) * (2 * n + 1) := by
  intro n
  induction n <;> simp [*, mul_add]
  ring

theorem recurrence_triple_add_two (a : ℕ → ℤ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 3 * a n + 2) : ∀ n, a n = 2 * 3 ^ n - 1 := fun n => by induction n <;> simp [*, pow_succ] <;> ring

theorem recurrence_double_root_closed_form (a : ℕ → ℤ) (h0 : a 0 = 1) (h1 : a 1 = 4) (h : ∀ n, a (n + 2) = 4 * a (n + 1) - 4 * a n) : ∀ n, a n = ((n : ℤ) + 1) * 2 ^ n := by
  have key : ∀ n : ℕ, a n = ((n : ℤ) + 1) * 2 ^ n ∧ a (n+1) = ((n : ℤ) + 2) * 2 ^ (n+1) := by
    intro n
    induction n with
    | zero => simp [h0, h1]
    | succ k ih =>
      exact ⟨by rw [ih.2]; push_cast; ring,
        by rw [show a (k+1+1) = _ from h k, ih.2, ih.1]; push_cast; ring⟩
  exact fun n => (key n).1

theorem recurrence_fib_general_solution (a : ℕ → ℤ) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, a (n + 1) = a 0 * (Nat.fib n : ℤ) + a 1 * (Nat.fib (n + 1) : ℤ) := by
  intro n
  induction n using Nat.twoStepInduction
  · simp
  · have := h 0
    simp [Nat.fib_two] at this ⊢
    linarith
  · rename_i n ih1 ih2
    have := h (n+1)
    simp [Nat.fib_add_two] at *
    linarith

theorem nine_dvd_four_pow_add_six_mul_sub_one (n : ℕ) : (9 : ℤ) ∣ 4 ^ n + 6 * (n : ℤ) - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; push_cast; omega

theorem card_le_geom_sum (x : ℝ) (hx : 1 ≤ x) (n : ℕ) : (n : ℝ) ≤ ∑ i ∈ Finset.range n, x ^ i := by simpa using Finset.card_nsmul_le_sum (Finset.range n) (x ^ ·) 1 fun i _ => one_le_pow₀ hx

theorem sum_Icc_cube_four_mul (n : ℕ) : 4 * ∑ i ∈ Finset.Icc 1 n, i ^ 3 = n ^ 2 * (n + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top k.succ_pos, mul_add, ih]
    ring

theorem sum_range_two_mul_succ_id (n : ℕ) : ∑ i ∈ Finset.range (2 * n + 1), i = n * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

theorem sum_four_pow_nat (n : ℕ) : 3 * ∑ i ∈ Finset.range n, 4 ^ i + 1 = 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem sum_range_real_id_double (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  induction n <;> simp [Finset.sum_range_succ] <;> nlinarith

theorem telescoping_sum_recip_gap_two (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 3)) = 3 / 2 - 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    field_simp
    ring

theorem sum_succ_mul_succ_factorial_add_one (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) * (i + 1).factorial + 1 = (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Nat.factorial_succ (n+1)]; nlinarith

theorem sum_arith_nat_offset (a d n : ℕ) : 2 * ∑ i ∈ Finset.range n, (a + i * d) + n * d = n * (2 * a + n * d) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ]; nlinarith

theorem recurrence_double_add_index_int (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + (n : ℤ)) : ∀ n, a n = 2 ^ n - (n : ℤ) - 1 := by
  intro n
  induction n <;> simp_all <;> ring

theorem recurrence_second_order_three_neg_two (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + 6 * a n) : ∀ n, 5 * a n = 3 ^ n - (-2) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [h0]
    | 1 => simp [h1]
    | k+2 => linear_combination 5 * h k + ih (k+1) (by omega) + 6 * ih k (by omega)

theorem recurrence_triple_root_closed_form (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 3) (h : ∀ n, a (n + 2) = 6 * a (n + 1) - 9 * a n) : ∀ n, a n = (n : ℤ) * 3 ^ n := Nat.twoStepInduction (by simp [h0]) (by simp [h1]) fun k h2 h3 => by rw [h, h2, h3]; push_cast; ring

theorem fib_sq_add_two_eq (n : ℕ) : Nat.fib (n + 2) ^ 2 = Nat.fib n ^ 2 + Nat.fib (2 * n + 2) := by
  rw [show 2*n+2 = n+1+n+1 by ring, Nat.fib_add (n+1) n]
  simp only [Nat.fib_add_two]
  ring

theorem alt_sum_odd_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ i = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n+1) + 1 = 2*n+1+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [pow_succ, pow_mul]

theorem tsum_geometric_two_thirds : ∑' n : ℕ, (2 / 3 : ℝ) ^ n = 3 := by
  rw [tsum_geometric_of_lt_one] <;> norm_num

theorem tsum_recip_succ_mul_succ_succ : ∑' n : ℕ, (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) = 1 := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1:ℝ)/(((i:ℝ)+1)*((i:ℝ)+2)) = 1 - 1/((n:ℝ)+1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  refine ((hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity) 1).2 ?_).tsum_eq
  simp only [h]
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem tendsto_geom_partial_sums (r : ℝ) (hr : |r| < 1) : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, r ^ i) Filter.atTop (nhds (1 / (1 - r))) := by rw [one_div]; exact (hasSum_geometric_of_abs_lt_one hr).tendsto_sum_nat

theorem strictAnti_of_arith_recurrence (a : ℕ → ℝ) (d : ℝ) (hd : d < 0) (h : ∀ n, a (n + 1) = a n + d) : StrictAnti a := strictAnti_nat_of_succ_lt fun n => by linarith [h n]

theorem recurrence_half_add_one_le_two (a : ℕ → ℝ) (h0 : a 0 ≤ 2) (h : ∀ n, a (n + 1) = a n / 2 + 1) : ∀ n, a n ≤ 2 := fun n => Nat.rec h0 (fun n ih => by linarith [h n]) n

theorem recurrence_recip_one_add (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n / (1 + a n)) : ∀ n, a n = 1 / ((n : ℝ) + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih]
    push_cast
    field_simp
    try ring

theorem six_dvd_cube_add_five_mul (n : ℤ) : (6 : ℤ) ∣ n ^ 3 + 5 * n := by
  apply Int.modEq_zero_iff_dvd.1
  mod_cases h : n % 6 <;> exact ((h.pow 3).add (h.mul_left 5)).trans (by decide)

theorem sum_Icc_recip_mul_succ (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / ((i : ℝ) * ((i : ℝ) + 1)) = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    field_simp
    ring

theorem sum_range_sum_range_succ_one (n : ℕ) : 2 * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (i + 1), (1 : ℕ) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    simp
    ring

theorem prod_two_pow_range_sq (n : ℕ) : (∏ i ∈ Finset.range (n + 1), (2 : ℕ) ^ i) ^ 2 = 2 ^ (n * (n + 1)) := by
  rw [Finset.prod_pow_eq_pow_sum, ← pow_mul, Finset.sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]

theorem sum_alternating_index_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), (-1 : ℤ) ^ i * (i : ℤ) = -(n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n+1) = 2*n+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      pow_succ, pow_mul, neg_one_sq, one_pow]
    push_cast
    ring

theorem sum_range_mul_succ_real (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (i : ℝ) * ((i : ℝ) + 1) = ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [Finset.sum_range_succ]
    linear_combination ih

theorem sum_add_choose_hockey (m n : ℕ) : ∑ i ∈ Finset.range (n + 1), (m + i).choose m = (m + n + 1).choose (m + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, ← add_assoc, Nat.choose_succ_succ (m+n+1) m]
    ring

theorem sum_succ_mul_geom_sq (x : ℝ) (n : ℕ) : (1 - x) ^ 2 * ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * x ^ i = 1 - ((n : ℝ) + 1) * x ^ n + (n : ℝ) * x ^ (n + 1) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem sum_div_succ_factorial (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) / (((i + 1).factorial : ℕ) : ℝ) = 1 - 1 / ((n.factorial : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ]
    push_cast
    field_simp <;> ring

theorem sum_sqrt_succ_sub_sqrt (n : ℕ) : ∑ i ∈ Finset.range n, (Real.sqrt ((i : ℝ) + 1) - Real.sqrt (i : ℝ)) = Real.sqrt (n : ℝ) := by simpa using Finset.sum_range_sub (fun i : ℕ => Real.sqrt i) n

theorem sin_two_pow_mul_eq_prod_cos (x : ℝ) (n : ℕ) : Real.sin (2 ^ n * x) = 2 ^ n * Real.sin x * ∏ i ∈ Finset.range n, Real.cos (2 ^ i * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (2:ℝ)^(n+1) * x = 2 * (2^n * x) by ring, Real.sin_two_mul, ih, Finset.prod_range_succ]
    ring

theorem sin_half_mul_sum_cos (x : ℝ) (n : ℕ) : 2 * Real.sin (x / 2) * ∑ i ∈ Finset.range n, Real.cos ((2 * (i : ℝ) + 1) * x / 2) = Real.sin ((n : ℝ) * x) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h2 : ((k+1:ℕ):ℝ)*x = (2*k+1)*x/2 + x/2 := by push_cast; ring
    have h3 : (k:ℝ)*x = (2*k+1)*x/2 - x/2 := by ring
    rw [h2, h3, Real.sin_add, Real.sin_sub]
    ring

theorem fib_add_six_eq (n : ℕ) : Nat.fib (n + 6) = 4 * Nat.fib (n + 3) + Nat.fib n := by simp [Nat.fib_add_two] <;> omega

theorem geom_sum_succ_eq_one_add_mul (R : Type*) [CommRing R] (x : R) (n : ℕ) : ∑ i ∈ Finset.range (n + 1), x ^ i = 1 + x * ∑ i ∈ Finset.range n, x ^ i := by rw [geom_sum_succ, add_comm]

theorem recurrence_double_sub_one (a : ℕ → ℤ) (h : ∀ n, a (n + 1) = 2 * a n - 1) : ∀ n, a n = 2 ^ n * (a 0 - 1) + 1 := by
  intro n
  induction n <;> simp_all [pow_succ] <;> ring

theorem recurrence_ratio_recip (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = ((n : ℝ) + 1) / ((n : ℝ) + 2) * a n) : ∀ n, a n = 1 / ((n : ℝ) + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    push_cast
    field_simp <;> ring

theorem recurrence_add_recip_product (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) : ∀ n, a n = (n : ℝ) / ((n : ℝ) + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [h n, ih]; push_cast; field_simp; ring

theorem recurrence_add_four_mul_add_one (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 4 * (n : ℤ) + 1) : ∀ n, a n = (n : ℤ) * (2 * (n : ℤ) - 1) := by
  intro n
  induction n <;> simp [*] <;> ring

theorem recurrence_second_order_three_neg_one (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 2 * a (n + 1) + 3 * a n) : ∀ n, 4 * a n = 3 ^ n - (-1) ^ n := by
  have key : ∀ n, 4 * a n = 3 ^ n - (-1) ^ n ∧ 4 * a (n+1) = 3 ^ (n+1) - (-1) ^ (n+1) := by
    intro n
    induction n with
    | zero => norm_num [h0, h1]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      show 4 * a (n + 2) = _
      linear_combination 4 * h n + 2 * ih.2 + 3 * ih.1
  exact fun n => (key n).1

theorem recurrence_period_six (a : ℕ → ℤ) (h : ∀ n, a (n + 2) = a (n + 1) - a n) (n : ℕ) : a (n + 6) = a n := by
  simp only [h]
  ring

theorem tendsto_zero_of_geom_recurrence (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ n, a (n + 1) = r * a n) : Filter.Tendsto a Filter.atTop (nhds 0) := by
  have h1 : ∀ n, a n = a 0 * r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [h, ih]; ring
  rw [funext h1]
  simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).const_mul (a 0)

theorem recurrence_double_add_two_pow (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 2 ^ n) : ∀ n, 2 * a n = n * 2 ^ n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [h, pow_succ]; nlinarith

theorem recurrence_add_cube_int (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n : ℤ) ^ 3) : ∀ n, 4 * a n = (n : ℤ) ^ 2 * ((n : ℤ) - 1) ^ 2 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih => simp [h]; linear_combination ih

theorem recurrence_system_linear (a b : ℕ → ℝ) (ha : ∀ n, a (n + 1) = a n + b n) (hb : ∀ n, b (n + 1) = b n) : ∀ n, a n = a 0 + (n : ℝ) * b 0 := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ha, ih, show b k = b 0 from Nat.rec rfl (fun k ih => (hb k).trans ih) k]
    push_cast
    ring

theorem hundred_thirty_three_dvd (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 11 ^ (n + 1 + 2) = 11 * 11 ^ (n + 2) by ring,
      show 12 ^ (2 * (n + 1) + 1) = 144 * 12 ^ (2 * n + 1) by ring]
    omega

theorem sum_range_sq_le_cube (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by
  induction n <;> simp [Finset.sum_range_succ] <;> nlinarith [sq_nonneg ‹ℕ›, Nat.zero_le ‹ℕ›]

theorem strictMono_partial_sums_of_pos (a : ℕ → ℝ) (h : ∀ i, 0 < a i) : StrictMono (fun n : ℕ => ∑ i ∈ Finset.range n, a i) := strictMono_nat_of_lt_succ fun n => by simp [Finset.sum_range_succ, h]

theorem prod_odd_ratio (n : ℕ) : ∏ i ∈ Finset.range n, ((2 * (i : ℝ) + 3) / (2 * (i : ℝ) + 1)) = 2 * (n : ℝ) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have h : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp <;> ring

theorem sum_consecutive_odd_cube (n : ℕ) : ∑ i ∈ Finset.range n, ((n : ℤ) ^ 2 - (n : ℤ) + 1 + 2 * (i : ℤ)) = (n : ℤ) ^ 3 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, (2*(i:ℤ)) = (m:ℤ)*m - m := by
    intro m
    induction m <;> simp [Finset.sum_range_succ, *] <;> ring
  rw [Finset.sum_add_distrib, h]
  simp
  ring

theorem sum_Icc_sq_real (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n <;> simp [Finset.sum_Icc_succ_top, *] <;> ring

theorem sum_sq_mul_two_pow_int (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℤ) ^ 2 * 2 ^ i = ((n : ℤ) ^ 2 - 4 * (n : ℤ) + 6) * 2 ^ n - 6 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem sum_succ_cube_four_mul (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i + 1) ^ 3 = n ^ 2 * (n + 1) ^ 2 := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *]; ring

theorem sum_range_fourth_pow_real (n : ℕ) : 30 * ∑ i ∈ Finset.range n, (i : ℝ) ^ 4 = ((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1) * (3 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 1) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem sum_three_consecutive_product_int (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i : ℤ) * ((i : ℤ) + 1) * ((i : ℤ) + 2) = ((n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) + 1) * ((n : ℤ) + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem sum_Icc_mul_succ_three_mul (n : ℕ) : 3 * ∑ i ∈ Finset.Icc 1 n, i * (i + 1) = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top n.succ_pos, mul_add, ih]
    ring

theorem sum_Icc_mul_factorial_add_one (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, i * i.factorial + 1 = (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.factorial_succ (n+1)]
    nlinarith

theorem geom_sum_succ_pow_mul_sub_one (x : ℝ) (n : ℕ) : (x - 1) * ∑ i ∈ Finset.range n, x ^ (i + 1) = x ^ (n + 1) - x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

theorem prod_three_gap_ratio (n : ℕ) : ∏ i ∈ Finset.range n, (((i : ℝ) + 3) / ((i : ℝ) + 1)) = ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp <;> ring

theorem recurrence_double_add_three_pow (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 3 ^ n) : ∀ n, a n = 3 ^ n - 2 ^ n := by
  intro n
  induction n <;> simp [*] <;> ring

theorem recurrence_sqrt_two_add_le_two (a : ℕ → ℝ) (h0 : a 0 ≤ 2) (h : ∀ n, a (n + 1) = Real.sqrt (2 + a n)) : ∀ n, a n ≤ 2 := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih => rw [h n, Real.sqrt_le_iff]; constructor <;> nlinarith

theorem recurrence_average_invariant (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = (a (n + 1) + a n) / 2) : ∀ n, 2 * a (n + 1) + a n = 2 * a 1 + a 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => linarith [h n, show a (n+1+1) = a (n+2) from rfl]

theorem recurrence_prod_of_ratios (a f : ℕ → ℝ) (h : ∀ n, a (n + 1) = f n * a n) : ∀ n, a n = a 0 * ∏ i ∈ Finset.range n, f i := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [h n, Finset.prod_range_succ, ih]; ring

theorem tendsto_affine_recurrence (a : ℕ → ℝ) (r c : ℝ) (hr : |r| < 1) (h : ∀ n, a (n + 1) = r * a n + c) : Filter.Tendsto a Filter.atTop (nhds (c / (1 - r))) := by
  have h1 : (1 - r) ≠ 0 := ne_of_gt (by linarith [(abs_lt.mp hr).2])
  have key : ∀ n, a n = (a 0 - c / (1 - r)) * r ^ n + c / (1 - r) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [h n, ih, pow_succ]
      linear_combination -(div_mul_cancel₀ c h1)
  have := ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).const_mul (a 0 - c / (1 - r))).add_const (c / (1 - r))
  rw [mul_zero, zero_add] at this
  exact this.congr fun n => (key n).symm

theorem tsum_succ_mul_half_pow : ∑' n : ℕ, ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n = 4 := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1/2:ℝ)) (by norm_num)).add hasSum_geometric_two
  simp only [add_mul, one_mul]
  rw [h.tsum_eq]
  norm_num

theorem tsum_nat_mul_two_thirds_pow : ∑' n : ℕ, (n : ℝ) * (2 / 3 : ℝ) ^ n = 6 := by
  rw [tsum_coe_mul_geometric_of_norm_lt_one (r := (2/3:ℝ)) (by norm_num [Real.norm_eq_abs, abs_of_pos])]
  norm_num

theorem three_mul_sum_range_sq_le_cube (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [Finset.sum_range_succ]
    nlinarith [(n.cast_nonneg : (0:ℝ) ≤ n)]

theorem eight_dvd_nine_pow_sub_one (n : ℕ) : (8 : ℤ) ∣ 9 ^ n - 1 := by simpa using sub_one_dvd_pow_sub_one (9 : ℤ) n

theorem thirteen_dvd_three_pow_three_mul_sub_one (n : ℕ) : (13 : ℤ) ∣ 3 ^ (3 * n) - 1 := by
  rw [pow_mul]
  exact (by norm_num : (13:ℤ) ∣ 27 - 1).trans (by simpa using sub_dvd_pow_sub_pow (27:ℤ) 1 n)

theorem one_add_mul_add_choose_two_le_pow (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : 1 + (n : ℝ) * x + (n : ℝ) * ((n : ℝ) - 1) / 2 * x ^ 2 ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simp
    · push_cast at *
      rw [pow_succ (1 + x)]
      nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : (0:ℝ) ≤ 1 + x), mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ ((k:ℝ)+1)*k) hx) (pow_nonneg hx 2)]

theorem recurrence_fib_shift_one_one (a : ℕ → ℕ) (h0 : a 0 = 1) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, a n = Nat.fib (n + 1) := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp [h0]
  | one => simp [h1]
  | more n ih1 ih2 =>
    rw [h, ih1, ih2]
    exact (Nat.fib_add_two.trans (add_comm _ _)).symm

theorem recurrence_alternating_increment (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (-1) ^ n) : ∀ n, 2 * a n = 1 - (-1) ^ n := by
  intro n
  induction n <;> simp [*, pow_succ] <;> linarith

theorem recurrence_linked_quadratic (a b : ℕ → ℝ) (ha : ∀ n, a (n + 1) = a n + b n) (hb : ∀ n, b (n + 1) = b n + 2) : ∀ n, a n = a 0 + (n : ℝ) * b 0 + (n : ℝ) * ((n : ℝ) - 1) := by
  have hb' : ∀ n : ℕ, b n = b 0 + 2 * (n : ℝ) := fun n => by
    induction n <;> simp [*] <;> ring
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ha, ih, hb' k]
    push_cast
    ring

theorem two_dvd_fib_three_mul (n : ℕ) : 2 ∣ Nat.fib (3 * n) := (show Nat.fib 3 = 2 by rfl) ▸ Nat.fib_dvd 3 _ (dvd_mul_right 3 n)

theorem four_dvd_five_pow_add_three (n : ℕ) : (4 : ℤ) ∣ 5 ^ n + 3 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

theorem tsum_geometric_sq_step (x : ℝ) (hx : |x| < 1) : ∑' n : ℕ, x ^ (2 * n) = 1 / (1 - x ^ 2) := by
  simp_rw [pow_mul]
  rw [tsum_geometric_of_lt_one (sq_nonneg x) ((sq_lt_one_iff_abs_lt_one x).2 hx), one_div]

theorem tsum_recip_three_consecutive : ∑' n : ℕ, (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) = 1 / 4 := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1:ℝ)/(((i:ℝ)+1)*((i:ℝ)+2)*((i:ℝ)+3)) = 1/4 - 1/(2*((n:ℝ)+1)*((n:ℝ)+2)) := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  have h2 : Filter.Tendsto (fun n:ℕ => 1/(2*((n:ℝ)+1)*((n:ℝ)+2))) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have := n.cast_nonneg (α := ℝ)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine ((hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity) _).mpr ?_).tsum_eq
  simp_rw [h]
  simpa using (tendsto_const_nhds (x := (1/4:ℝ))).sub h2

theorem sum_Icc_mul_two_pow_int (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (i : ℤ) * 2 ^ i = ((n : ℤ) - 1) * 2 ^ (n + 1) + 2 := by
  induction n <;> simp_all [Finset.sum_Icc_succ_top] <;> ring

theorem sin_half_mul_sum_sin (x : ℝ) (n : ℕ) : 2 * Real.sin (x / 2) * ∑ i ∈ Finset.range n, Real.sin ((2 * (i : ℝ) + 1) * x / 2) = 1 - Real.cos ((n : ℝ) * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    rw [show (n:ℝ)*x = (2*n+1)*x/2 - x/2 by ring, show ((n:ℝ)+1)*x = (2*n+1)*x/2 + x/2 by ring, Real.cos_sub, Real.cos_add]
    ring

theorem sum_range_choose_add_one (n : ℕ) : ∑ i ∈ Finset.range n, n.choose i + 1 = 2 ^ n := by rw [← Nat.sum_range_choose, Finset.sum_range_succ, Nat.choose_self]

theorem pow_three_halves_le_fib (n : ℕ) : ((3 : ℝ) / 2) ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  have h : ∀ n : ℕ, ((3 : ℝ) / 2) ^ n ≤ (Nat.fib (n + 2) : ℝ) ∧ ((3 : ℝ) / 2) ^ (n + 1) ≤ (Nat.fib (n + 3) : ℝ) := by
    intro n
    induction n with
    | zero => norm_num [show Nat.fib 2 = 1 by rfl, show Nat.fib 3 = 2 by rfl]
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨h2, ?_⟩
      have hf : (Nat.fib (n + 1 + 3) : ℝ) = Nat.fib (n + 2) + Nat.fib (n + 3) := by
        rw [show n + 1 + 3 = (n + 2) + 2 from rfl, Nat.fib_add_two]; push_cast; rfl
      have := pow_pos (by norm_num : (0:ℝ) < 3/2) n
      rw [hf, pow_succ, pow_succ]
      rw [pow_succ] at h2
      linarith
  exact (h n).1

theorem fib_sq_sub_mul_sub_sq_int (n : ℕ) : (Nat.fib (n + 1) : ℤ) ^ 2 - (Nat.fib (n + 1) : ℤ) * (Nat.fib n : ℤ) - (Nat.fib n : ℤ) ^ 2 = (-1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : Nat.fib (n+1+1) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
    rw [h]
    push_cast
    linear_combination -ih

theorem geom_sum_odd_powers_mul (x : ℝ) (n : ℕ) : (1 - x ^ 2) * ∑ i ∈ Finset.range n, x ^ (2 * i + 1) = x - x ^ (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_Icc_one_hundred : ∑ i ∈ Finset.Icc 1 100, i = 5050 := by decide

theorem sum_Icc_ten_cubes : ∑ i ∈ Finset.Icc 1 10, i ^ 3 = 3025 := by decide

end FiniteSums
