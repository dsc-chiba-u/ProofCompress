import Mathlib

namespace FiniteSums

theorem sum_range_id_double (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by rw [mul_comm, Finset.sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]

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

theorem prod_fermat_numbers_add_one (n : ℕ) : (∏ i ∈ Finset.range n, (2 ^ (2 ^ i) + 1)) + 1 = 2 ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, pow_succ, pow_mul, ← ih]; ring

theorem prod_two_mul_succ_eq (n : ℕ) : ∏ i ∈ Finset.range n, (2 * (i + 1)) = 2 ^ n * n.factorial := by
  simp [Finset.prod_mul_distrib, Finset.prod_range_add_one_eq_factorial]

theorem arith_recurrence_shift (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n k : ℕ) : a (n + k) = a n + (k : ℝ) * d := by induction k <;> simp [← add_assoc, *] <;> ring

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

theorem recurrence_add_succ_sq (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n + 1) ^ 2) : ∀ n, 6 * a n = n * (n + 1) * (2 * n + 1) := by
  intro n
  induction n <;> simp [*, mul_add]
  ring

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

theorem sum_four_pow_nat (n : ℕ) : 3 * ∑ i ∈ Finset.range n, 4 ^ i + 1 = 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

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

theorem recurrence_double_add_index_int (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + (n : ℤ)) : ∀ n, a n = 2 ^ n - (n : ℤ) - 1 := by
  intro n
  induction n <;> simp_all <;> ring

theorem recurrence_triple_root_closed_form (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 3) (h : ∀ n, a (n + 2) = 6 * a (n + 1) - 9 * a n) : ∀ n, a n = (n : ℤ) * 3 ^ n := Nat.twoStepInduction (by simp [h0]) (by simp [h1]) fun k h2 h3 => by rw [h, h2, h3]; push_cast; ring

theorem fib_sq_add_two_eq (n : ℕ) : Nat.fib (n + 2) ^ 2 = Nat.fib n ^ 2 + Nat.fib (2 * n + 2) := by
  rw [show 2*n+2 = n+1+n+1 by ring, Nat.fib_add (n+1) n]
  simp only [Nat.fib_add_two]
  ring

theorem tsum_geometric_two_thirds : ∑' n : ℕ, (2 / 3 : ℝ) ^ n = 3 := by
  rw [tsum_geometric_of_lt_one] <;> norm_num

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

theorem recurrence_add_recip_product (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) : ∀ n, a n = (n : ℝ) / ((n : ℝ) + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [h n, ih]; push_cast; field_simp; ring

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

theorem sum_range_sq_le_cube (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by
  induction n <;> simp [Finset.sum_range_succ] <;> nlinarith [sq_nonneg ‹ℕ›, Nat.zero_le ‹ℕ›]

theorem strictMono_partial_sums_of_pos (a : ℕ → ℝ) (h : ∀ i, 0 < a i) : StrictMono (fun n : ℕ => ∑ i ∈ Finset.range n, a i) := strictMono_nat_of_lt_succ fun n => by simp [Finset.sum_range_succ, h]

theorem sum_sq_mul_two_pow_int (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℤ) ^ 2 * 2 ^ i = ((n : ℤ) ^ 2 - 4 * (n : ℤ) + 6) * 2 ^ n - 6 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem sum_succ_cube_four_mul (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i + 1) ^ 3 = n ^ 2 * (n + 1) ^ 2 := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *]; ring

theorem sum_three_consecutive_product_int (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i : ℤ) * ((i : ℤ) + 1) * ((i : ℤ) + 2) = ((n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) + 1) * ((n : ℤ) + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem sum_Icc_mul_factorial_add_one (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, i * i.factorial + 1 = (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.factorial_succ (n+1)]
    nlinarith

theorem prod_three_gap_ratio (n : ℕ) : ∏ i ∈ Finset.range n, (((i : ℝ) + 3) / ((i : ℝ) + 1)) = ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp <;> ring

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

theorem thirteen_dvd_three_pow_three_mul_sub_one (n : ℕ) : (13 : ℤ) ∣ 3 ^ (3 * n) - 1 := by
  rw [pow_mul]
  exact (by norm_num : (13:ℤ) ∣ 27 - 1).trans (by simpa using sub_dvd_pow_sub_pow (27:ℤ) 1 n)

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

theorem sum_Icc_one_hundred : ∑ i ∈ Finset.Icc 1 100, i = 5050 := by decide

end FiniteSums
