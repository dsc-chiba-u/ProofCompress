import Mathlib

namespace FiniteSums

theorem sum_range_id_double (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by rw [mul_comm, Finset.sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]

theorem sum_range_sq_six_mul (n : ℕ) : 6 * ∑ i ∈ Finset.range (n + 1), i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n <;> simp_all [Finset.sum_range_succ, mul_add] <;> ring

theorem sum_range_cube_four_mul (n : ℕ) : 4 * ∑ i ∈ Finset.range (n + 1), i ^ 3 = n ^ 2 * (n + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_first_odd_numbers (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem sum_first_even_numbers (n : ℕ) : ∑ i ∈ Finset.range (n + 1), 2 * i = n * (n + 1) := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem geom_sum_real_div (x : ℝ) (hx : x ≠ 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i = (x ^ n - 1) / (x - 1) := geom_sum_eq hx n

theorem geom_sum_mul_comm_ring (R : Type*) [CommRing R] (x : R) (n : ℕ) : (x - 1) * ∑ i ∈ Finset.range n, x ^ i = x ^ n - 1 := mul_geom_sum x n

theorem geom_sum_half_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ n := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> ring

theorem telescoping_sum_recip_product (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp <;> ring

theorem arith_sum_explicit (a d : ℝ) (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (a + (i : ℝ) * d) = (n : ℝ) * (2 * a + ((n : ℝ) - 1) * d) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem sum_mul_factorial_add_one (n : ℕ) : ∑ i ∈ Finset.range n, i * i.factorial + 1 = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Nat.factorial_succ]; nlinarith

theorem sum_fib_range_add_one (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib i + 1 = Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Nat.fib_add_two]; omega

theorem sum_fib_odd_index (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (2 * i + 1) = Nat.fib (2 * n) := by
  induction n <;> simp [Finset.sum_range_succ, *, mul_add, Nat.fib_add_two]

theorem sum_fib_sq_eq_mul (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (Nat.fib i) ^ 2 = Nat.fib n * Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.fib_add_two]
    ring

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

theorem arith_recurrence_closed_form (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) : ∀ n, a n = a 0 + (n : ℝ) * d := by
  intro n
  induction n <;> simp [h, *, add_mul, add_assoc]

theorem geom_recurrence_closed_form (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) : ∀ n, a n = a 0 * r ^ n := fun n => by induction n <;> simp [*, pow_succ] <;> ring

theorem recurrence_double_add_one (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 1) : ∀ n, a n = 2 ^ n - 1 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [h, ih]; ring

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

theorem prod_one_add_inv_succ (n : ℕ) : ∏ i ∈ Finset.range n, (1 + 1 / ((i : ℝ) + 1)) = (n : ℝ) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp

theorem sum_mul_two_pow_int (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℤ) * 2 ^ i = ((n : ℤ) - 2) * 2 ^ n + 2 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem sum_odd_squares_real (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * (i : ℝ) + 1) ^ 2 = (n : ℝ) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) + 1) := by
  induction n <;> simp_all [Finset.sum_range_succ, mul_add] <;> ring

theorem sum_mul_succ_three_mul (n : ℕ) : 3 * ∑ i ∈ Finset.range (n + 1), i * (i + 1) = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_square_differences (n : ℕ) : ∑ i ∈ Finset.range n, (((i : ℤ) + 1) ^ 2 - (i : ℤ) ^ 2) = (n : ℤ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_inv_sq_le_two_sub_inv (n : ℕ) (hn : 1 ≤ n) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hx : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    have key : 1/((n:ℝ)+1)^2 ≤ 1/(n:ℝ) - 1/((n:ℝ)+1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [Finset.sum_range_succ]
    push_cast
    linarith

theorem sum_two_pow_nat (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n := by
  induction n <;> simp_all [Finset.sum_range_succ, pow_succ] <;> omega

theorem sum_three_pow_nat (n : ℕ) : 2 * ∑ i ∈ Finset.range n, 3 ^ i + 1 = 3 ^ n := by
  induction n <;> simp [Finset.sum_range_succ, pow_succ] at * <;> linarith

theorem three_dvd_four_pow_sub_one (n : ℕ) : (3 : ℤ) ∣ 4 ^ n - 1 := by simpa using sub_dvd_pow_sub_pow (4:ℤ) 1 n

theorem recurrence_odd_increments_square (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 2 * n + 1) : ∀ n, a n = n ^ 2 := by
  intro n
  induction n with
  | zero => simpa
  | succ k ih => rw [h, ih]; ring

theorem recurrence_factorial_closed_form (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = (n + 1) * a n) : ∀ n, a n = n.factorial := by
  intro n
  induction n <;> simp [*, Nat.factorial_succ]

theorem affine_recurrence_closed_form (a : ℕ → ℝ) (r c : ℝ) (hr : r ≠ 1) (h : ∀ n, a (n + 1) = r * a n + c) : ∀ n, a n = r ^ n * (a 0 - c / (1 - r)) + c / (1 - r) := by
  intro n
  have hd : 1 - r ≠ 0 := sub_ne_zero.2 hr.symm
  induction n with
  | zero => simp
  | succ n ih => rw [h, ih]; field_simp; ring

theorem strictMono_of_arith_recurrence (a : ℕ → ℝ) (d : ℝ) (hd : 0 < d) (h : ∀ n, a (n + 1) = a n + d) : StrictMono a := strictMono_nat_of_lt_succ fun n => by linarith [h n]

theorem sum_of_arith_recurrence (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : 2 * ∑ i ∈ Finset.range n, a i = (n : ℝ) * (2 * a 0 + ((n : ℝ) - 1) * d) := by
  have hform : ∀ n : ℕ, a n = a 0 + n * d := fun n => by
    induction n <;> simp [h, *] <;> ring
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, hform k]; push_cast; ring

theorem geom_sum_with_coeff (a r : ℝ) (hr : r ≠ 1) (n : ℕ) : ∑ i ∈ Finset.range n, a * r ^ i = a * (1 - r ^ n) / (1 - r) := by
  rw [← Finset.mul_sum, geom_sum_eq hr, mul_div_assoc, ← neg_div_neg_eq, neg_sub, neg_sub]

theorem fib_lt_two_pow (n : ℕ) : Nat.fib n < 2 ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp
    | 1, _ => simp
    | n+2, ih =>
      have := ih n (by omega)
      have h := ih (n+1) (by omega)
      rw [pow_succ] at h
      rw [Nat.fib_add_two, pow_succ, pow_succ]
      omega

theorem alternating_sum_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), ((-1 : ℤ) ^ i) = 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k+1) = 2*k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [pow_succ, pow_mul]

theorem alternating_sum_squares (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (i : ℤ) ^ 2 = (-1) ^ n * (n : ℤ) * ((n : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem sum_choose_two_hockey_stick (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i.choose 2 = (n + 1).choose 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, add_comm]
    exact (Nat.choose_succ_succ _ _).symm

theorem tendsto_partial_sums_half_pow : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i) Filter.atTop (nhds 2) := hasSum_geometric_two.tendsto_sum_nat

theorem tsum_geometric_with_coeff (a r : ℝ) (hr : |r| < 1) : ∑' n : ℕ, a * r ^ n = a / (1 - r) := by
  rw [tsum_mul_left, tsum_geometric_of_abs_lt_one hr, div_eq_mul_inv]

theorem sum_succ_mul_succ_succ_three_mul (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (i + 1) * (i + 2) = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith

theorem telescoping_sum_odd_reciprocals (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 3)) = (n : ℝ) / (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem sum_range_sq_real_formula (n : ℕ) : 6 * ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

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

theorem sum_succ_sq_six_mul (n : ℕ) : 6 * ∑ i ∈ Finset.range n, (i + 1) ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem sum_cube_eq_sq_sum (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i ^ 3 = (∑ i ∈ Finset.range (n + 1), i) ^ 2 := by
  have h : ∀ n : ℕ, 2 * (∑ i ∈ Finset.range (n + 1), i) = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun i => i) (n + 1)]
    nlinarith [h n, congrArg (fun x => x * (n + 1)) (h n)]

theorem sum_three_consecutive_product_four_mul (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i + 1) * (i + 2) * (i + 3) = n * (n + 1) * (n + 2) * (n + 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem telescoping_three_consecutive_recip (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2) * ((i : ℝ) + 3)) = (n : ℝ) * ((n : ℝ) + 3) / (4 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem telescoping_sum_succ_div_factorial (n : ℕ) : ∑ i ∈ Finset.range n, ((i : ℝ) + 1) / (((i + 2).factorial : ℕ) : ℝ) = 1 - 1 / (((n + 1).factorial : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp [Nat.factorial_succ]
    field_simp
    ring

theorem sum_range_choose_hockey_stick_general (n k : ℕ) : ∑ i ∈ Finset.range (n + 1), i.choose k = (n + 1).choose (k + 1) := by
  induction n with
  | zero => cases k <;> simp [Nat.choose_succ_succ]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ' (n + 1) k]
    ring

theorem geom_sum_neg_two_int (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (-2 : ℤ) ^ i = 1 - (-2) ^ n := by linear_combination -geom_sum_mul (-2:ℤ) n

theorem tsum_half_pow_succ : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = 1 := by
  simp_rw [pow_succ, tsum_mul_right, tsum_geometric_two]
  norm_num

theorem tsum_geometric_neg_half : ∑' n : ℕ, (-1 / 2 : ℝ) ^ n = 2 / 3 := (tsum_geometric_of_abs_lt_one (by norm_num [abs_lt])).trans (by norm_num)

theorem recurrence_add_index_closed_form (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = a n + (n : ℝ)) : ∀ n, 2 * a n = 2 * a 0 + (n : ℝ) * ((n : ℝ) - 1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h]
    push_cast
    nlinarith

theorem recurrence_jacobsthal_closed_form (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + 2 * a n) : ∀ n, 3 * a n = 2 ^ n - (-1) ^ n := by
  refine Nat.twoStepInduction (by simp [h0]) (by norm_num [h1]) fun n e1 e2 => ?_
  rw [h]
  linear_combination e2 + 2 * e1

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

theorem sum_succ_mul_two_pow_int (n : ℕ) : ∑ i ∈ Finset.range n, ((i : ℤ) + 1) * 2 ^ i = ((n : ℤ) - 1) * 2 ^ n + 1 := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> ring

theorem sum_succ_mul_half_pow_succ (n : ℕ) : ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * (1 / 2 : ℝ) ^ (i + 1) = 2 - ((n : ℝ) + 2) * (1 / 2 : ℝ) ^ n := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> ring

theorem two_pow_le_two_mul_factorial (n : ℕ) : 2 ^ n ≤ 2 * n.factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · norm_num [Nat.factorial]
    · rw [Nat.factorial_succ, pow_succ]
      nlinarith [Nat.factorial_pos (k+1)]

theorem sum_pentagonal_numbers_int (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (3 * (i : ℤ) + 1) = (n : ℤ) * (3 * (n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_Icc_id_double (n : ℕ) : 2 * ∑ i ∈ Finset.Icc 1 n, i = n * (n + 1) := by
  induction n <;> simp [Finset.sum_Icc_succ_top, mul_add, *] <;> ring

theorem sum_Icc_sq_six_mul (n : ℕ) : 6 * ∑ i ∈ Finset.Icc 1 n, i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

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

theorem prod_one_sub_inv_sq_succ_succ (n : ℕ) : ∏ i ∈ Finset.range n, (1 - 1 / ((i : ℝ) + 2) ^ 2) = ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp
    ring

theorem sum_succ_mul_choose_double (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), (i + 1) * n.choose i = (n + 2) * 2 ^ n := by
  have h1 : ∑ i ∈ Finset.range (n+1), (n-i+1) * n.choose i
      = ∑ i ∈ Finset.range (n+1), (i+1) * n.choose i := by
    refine Eq.trans ?_ (Finset.sum_range_reflect (fun i => (i+1) * n.choose i) (n+1))
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := by simp at hi; omega
    show _ = (n+1-1-i+1) * n.choose (n+1-1-i)
    rw [show n+1-1-i = n-i by omega, Nat.choose_symm hin]
  rw [two_mul]
  nth_rw 2 [← h1]
  rw [← Finset.sum_add_distrib, ← Nat.sum_range_choose, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← add_mul]
  congr 1
  simp at hi
  omega

theorem tsum_nat_mul_half_pow : ∑' n : ℕ, (n : ℝ) * (1 / 2 : ℝ) ^ n = 2 := by
  rw [tsum_coe_mul_geometric_of_norm_lt_one (by norm_num [Real.norm_eq_abs] : ‖(1/2:ℝ)‖ < 1)]
  norm_num

theorem strictMono_of_geom_recurrence (a : ℕ → ℝ) (r : ℝ) (hr : 1 < r) (h0 : 0 < a 0) (h : ∀ n, a (n + 1) = r * a n) : StrictMono a := by
  have hpos : ∀ n, 0 < a n := fun n => by
    induction n with
    | zero => exact h0
    | succ k ih => rw [h k]; nlinarith
  exact strictMono_nat_of_lt_succ fun n => by rw [h n]; nlinarith [hpos n]

theorem arith_recurrence_shift (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n k : ℕ) : a (n + k) = a n + (k : ℝ) * d := by induction k <;> simp [← add_assoc, *] <;> ring

theorem geom_recurrence_shift (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n k : ℕ) : a (n + k) = a n * r ^ k := by
  induction k <;> simp [*, ← add_assoc] <;> ring

theorem arith_recurrence_mean (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : a (n + 2) + a n = 2 * a (n + 1) := by linarith [h n, h (n + 1)]

theorem geom_recurrence_square_mid (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : a (n + 1) ^ 2 = a n * a (n + 2) := by
  rw [show a (n+2) = _ from h (n+1), h n]
  ring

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

theorem seven_dvd_two_pow_add_three_pow (n : ℕ) : 7 ∣ 2 ^ (n + 2) + 3 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have : 2 ^ (k + 1 + 2) + 3 ^ (2 * (k + 1) + 1)
        = 2 * (2 ^ (k + 2) + 3 ^ (2 * k + 1)) + 7 * 3 ^ (2 * k + 1) := by
      ring
    omega

theorem sum_range_cube_real_formula (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i : ℝ) ^ 3 = (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linear_combination ih

theorem geom_sum_le_inv_one_sub (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) : ∑ i ∈ Finset.range n, r ^ i ≤ 1 / (1 - r) := by
  rw [le_div_iff₀ (sub_pos.2 h1), geom_sum_mul_neg]
  linarith [pow_nonneg h0 n]

theorem card_le_geom_sum (x : ℝ) (hx : 1 ≤ x) (n : ℕ) : (n : ℝ) ≤ ∑ i ∈ Finset.range n, x ^ i := by simpa using Finset.card_nsmul_le_sum (Finset.range n) (x ^ ·) 1 fun i _ => one_le_pow₀ hx

theorem sum_Icc_cube_four_mul (n : ℕ) : 4 * ∑ i ∈ Finset.Icc 1 n, i ^ 3 = n ^ 2 * (n + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top k.succ_pos, mul_add, ih]
    ring

theorem sum_even_squares_real (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * (i : ℝ)) ^ 2 = 2 * (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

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

theorem sum_cube_differences (n : ℕ) : ∑ i ∈ Finset.range n, (((i : ℤ) + 1) ^ 3 - (i : ℤ) ^ 3) = (n : ℤ) ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_alternating_odd_numbers (n : ℕ) : ∑ i ∈ Finset.range n, (-1 : ℤ) ^ i * (2 * (i : ℤ) + 1) = (-1) ^ (n + 1) * (n : ℤ) := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem sum_range_real_id_double (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  induction n <;> simp [Finset.sum_range_succ] <;> nlinarith

theorem sum_range_fourth_pow_int (n : ℕ) : 30 * ∑ i ∈ Finset.range (n + 1), (i : ℤ) ^ 4 = (n : ℤ) * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) * (3 * (n : ℤ) ^ 2 + 3 * (n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linear_combination ih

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

theorem geom_sum_sq_step_real (x : ℝ) (hx : x ^ 2 ≠ 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ (2 * i) = (x ^ (2 * n) - 1) / (x ^ 2 - 1) := by simp_rw [pow_mul, geom_sum_eq hx]

theorem sum_range_double_split (f : ℕ → ℝ) (n : ℕ) : ∑ i ∈ Finset.range (2 * n), f i = ∑ i ∈ Finset.range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    simp only [Finset.sum_range_succ, ih]
    ring

theorem geom_sum_double_length (x : ℝ) (n : ℕ) : ∑ i ∈ Finset.range (2 * n), x ^ i = (1 + x) * ∑ i ∈ Finset.range n, x ^ (2 * i) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    simp only [Finset.sum_range_succ, ih]
    ring

theorem sum_arith_nat_offset (a d n : ℕ) : 2 * ∑ i ∈ Finset.range n, (a + i * d) + n * d = n * (2 * a + n * d) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ]; nlinarith

theorem recurrence_double_add_index_int (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + (n : ℤ)) : ∀ n, a n = 2 ^ n - (n : ℤ) - 1 := by
  intro n
  induction n <;> simp_all <;> ring

theorem recurrence_add_three_pow (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 3 ^ n) : ∀ n, 2 * a n + 1 = 3 ^ n := by
  intro n
  induction n <;> simp [h0, h, pow_succ] <;> omega

theorem recurrence_second_order_three_neg_two (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + 6 * a n) : ∀ n, 5 * a n = 3 ^ n - (-2) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [h0]
    | 1 => simp [h1]
    | k+2 => linear_combination 5 * h k + ih (k+1) (by omega) + 6 * ih k (by omega)

theorem recurrence_triple_root_closed_form (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 3) (h : ∀ n, a (n + 2) = 6 * a (n + 1) - 9 * a n) : ∀ n, a n = (n : ℤ) * 3 ^ n := Nat.twoStepInduction (by simp [h0]) (by simp [h1]) fun k h2 h3 => by rw [h, h2, h3]; push_cast; ring

theorem recurrence_second_order_two_pow_minus_one (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 3 * a (n + 1) - 2 * a n) : ∀ n, a n = 2 ^ n - 1 := by
  have key : ∀ n, a n = 2 ^ n - 1 ∧ a (n + 1) = 2 ^ (n + 1) - 1 := by
    intro n
    induction n with
    | zero => simp [h0, h1]
    | succ k ih =>
      obtain ⟨h2, h3⟩ := ih
      refine ⟨h3, ?_⟩
      rw [h k, h2, h3]
      ring
  intro n
  exact (key n).1

theorem sum_fib_shift_two (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (i + 2) + 2 = Nat.fib (n + 3) := by
  induction n with
  | zero => simp [Nat.fib_add_two]
  | succ n ih =>
    have h : Nat.fib (n+1+3) = Nat.fib (n+2) + Nat.fib (n+3) := Nat.fib_add_two
    rw [Finset.sum_range_succ]
    omega

theorem fib_sq_succ_add_mul (n : ℕ) : Nat.fib (n + 1) ^ 2 + Nat.fib n * Nat.fib (n + 3) = Nat.fib (n + 2) ^ 2 := by
  have h : Nat.fib (n+3) = Nat.fib (n+1) + Nat.fib (n+2) := Nat.fib_add_two (n := n+1)
  rw [h, Nat.fib_add_two]
  ring

theorem fib_sq_add_two_eq (n : ℕ) : Nat.fib (n + 2) ^ 2 = Nat.fib n ^ 2 + Nat.fib (2 * n + 2) := by
  rw [show 2*n+2 = n+1+n+1 by ring, Nat.fib_add (n+1) n]
  simp only [Nat.fib_add_two]
  ring

theorem sum_two_pow_mul_choose (n : ℕ) : ∑ i ∈ Finset.range (n + 1), 2 ^ i * n.choose i = 3 ^ n := by simpa using (add_pow (2:ℕ) 1 n).symm

theorem sum_choose_mul_pow_real (x : ℝ) (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * x ^ i = (1 + x) ^ n := by
  rw [add_comm 1 x, add_pow]
  simp [mul_comm]

theorem prod_one_add_recip_gap (n : ℕ) : ∏ i ∈ Finset.range n, (1 + 1 / (((i : ℝ) + 1) * ((i : ℝ) + 3))) = 2 * ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp
    ring

theorem prod_odd_mul_two_pow_factorial (n : ℕ) : (∏ i ∈ Finset.range n, (2 * i + 1)) * (2 ^ n * n.factorial) = (2 * n).factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by ring, Nat.factorial_succ (2*k+1), Nat.factorial_succ (2*k), ← ih, Finset.prod_range_succ, Nat.factorial_succ k, pow_succ]
    ring

theorem sum_mul_three_pow_int (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i : ℤ) * 3 ^ i = (2 * (n : ℤ) - 3) * 3 ^ n + 3 := by
  induction n <;> simp_all [Finset.sum_range_succ, mul_add] <;> ring

theorem alt_sum_odd_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ i = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n+1) + 1 = 2*n+1+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [pow_succ, pow_mul]

theorem tsum_geometric_two_thirds : ∑' n : ℕ, (2 / 3 : ℝ) ^ n = 3 := by
  rw [tsum_geometric_of_lt_one] <;> norm_num

theorem tsum_nat_mul_one_third_pow : ∑' n : ℕ, (n : ℝ) * (1 / 3 : ℝ) ^ n = 3 / 4 := by
  rw [tsum_coe_mul_geometric_of_norm_lt_one (r := (1/3 : ℝ)) (by norm_num [Real.norm_eq_abs, abs_of_pos])]
  norm_num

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

theorem tsum_succ_mul_geometric (x : ℝ) (hx : |x| < 1) : ∑' n : ℕ, ((n : ℝ) + 1) * x ^ n = 1 / (1 - x) ^ 2 := by
  have hx1 : 1 - x ≠ 0 := (sub_pos.2 ((le_abs_self x).trans_lt hx)).ne'
  rw [show (fun n : ℕ => ((n : ℝ) + 1) * x ^ n) = fun n : ℕ => (n : ℝ) * x ^ n + x ^ n by ext; ring,
    ((hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := x) (by simpa [Real.norm_eq_abs] using hx)).add (hasSum_geometric_of_abs_lt_one hx)).tsum_eq]
  field_simp
  ring

theorem tendsto_geom_partial_sums (r : ℝ) (hr : |r| < 1) : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, r ^ i) Filter.atTop (nhds (1 / (1 - r))) := by rw [one_div]; exact (hasSum_geometric_of_abs_lt_one hr).tendsto_sum_nat

theorem arith_recurrence_add_index (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n m : ℕ) : a n + a m = a 0 + a (n + m) := by
  induction m with
  | zero => simp [add_comm]
  | succ m ih =>
    rw [← add_assoc, h, h]
    linarith

theorem geom_recurrence_mul_index (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n m : ℕ) : a 0 * a (n + m) = a n * a m := by
  induction m with
  | zero => exact mul_comm _ _
  | succ k ih =>
    rw [← Nat.add_assoc, h, h]
    linear_combination r * ih

theorem sum_arith_recurrence_first_last (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), a i = ((n : ℝ) + 1) * (a 0 + a n) := by
  have hc : ∀ n, a n = a 0 + n * d := fun n => by
    induction n with
    | zero => simp
    | succ k ih => rw [h k, ih]; push_cast; ring
  induction n with
  | zero => simp; ring
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, hc (k+1), hc k]
    push_cast
    ring

theorem strictAnti_of_arith_recurrence (a : ℕ → ℝ) (d : ℝ) (hd : d < 0) (h : ∀ n, a (n + 1) = a n + d) : StrictAnti a := strictAnti_nat_of_succ_lt fun n => by linarith [h n]

theorem strictAnti_of_geom_recurrence (a : ℕ → ℝ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (h0 : 0 < a 0) (h : ∀ n, a (n + 1) = r * a n) : StrictAnti a := by
  have hpos : ∀ n, 0 < a n := fun n => by induction n <;> simp_all [mul_pos]
  exact strictAnti_nat_of_succ_lt fun n => by nlinarith [hpos n, h n]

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

theorem recurrence_add_succ_succ_nat (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n + 1) * (n + 2)) : ∀ n, 3 * a n = n * (n + 1) * (n + 2) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih => rw [h]; nlinarith

theorem sixty_four_dvd_nine_pow_sub_eight_mul_sub_one (n : ℕ) : (64 : ℤ) ∣ 9 ^ n - 8 * (n : ℤ) - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨9 * c + k, by push_cast; linear_combination 9 * hc⟩

theorem six_dvd_cube_add_five_mul (n : ℤ) : (6 : ℤ) ∣ n ^ 3 + 5 * n := by
  apply Int.modEq_zero_iff_dvd.1
  mod_cases h : n % 6 <;> exact ((h.pow 3).add (h.mul_left 5)).trans (by decide)

theorem sum_Icc_real_id (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (i : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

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

theorem sum_inv_factorial_le (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i + 1).factorial : ℕ) : ℝ) ≤ 2 - 2 * (1 / 2 : ℝ) ^ n := by
  have h1 : ∀ m : ℕ, 2^m ≤ (m+1).factorial := by
    intro m
    induction m with
    | zero => simp
    | succ j ihj =>
      rw [Nat.factorial_succ (j+1), pow_succ]
      nlinarith [Nat.zero_le (j * (j+1).factorial)]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ, one_div_pow]
    rw [one_div_pow] at ih
    have := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h1 k : (2:ℝ)^k ≤ ((k+1).factorial : ℝ))
    linarith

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

theorem monotone_geom_partial_sums (x : ℝ) (hx : 0 ≤ x) : Monotone (fun n : ℕ => ∑ i ∈ Finset.range n, x ^ i) := monotone_nat_of_le_succ fun n => by simp [Finset.sum_range_succ, pow_nonneg hx]

theorem one_le_geom_sum_succ (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : 1 ≤ ∑ i ∈ Finset.range (n + 1), x ^ i := by
  rw [Finset.sum_range_succ', pow_zero]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => pow_nonneg hx _)

theorem sum_odd_consecutive_products (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 3) = (n : ℝ) * (4 * (n : ℝ) ^ 2 + 6 * (n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem recurrence_second_order_one_add_three_pow (a : ℕ → ℤ) (h0 : a 0 = 2) (h1 : a 1 = 4) (h : ∀ n, a (n + 2) = 4 * a (n + 1) - 3 * a n) : ∀ n, a n = 1 + 3 ^ n := Nat.twoStepInduction (by simp [h0]) (by simp [h1]) fun n h2 h3 => by rw [h, h3, h2]; ring

theorem neg_geom_sum_mul_add_one (R : Type*) [CommRing R] (x : R) (n : ℕ) : (x + 1) * ∑ i ∈ Finset.range n, (-x) ^ i = 1 - (-x) ^ n := by
  rw [show x + 1 = 1 - -x by ring]
  exact mul_neg_geom_sum (-x) n

theorem sum_even_cubes_int (n : ℕ) : ∑ i ∈ Finset.range n, (2 * (i : ℤ)) ^ 3 = 2 * (n : ℤ) ^ 2 * ((n : ℤ) - 1) ^ 2 := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> ring

theorem sum_fib_three_mul (n : ℕ) : 2 * (∑ i ∈ Finset.range (n + 1), Nat.fib (3 * i)) + 1 = Nat.fib (3 * n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 := @Nat.fib_add_two (3*n+2)
    have h2 := @Nat.fib_add_two (3*n+3)
    ring_nf at *
    omega

theorem sum_add_choose_hockey (m n : ℕ) : ∑ i ∈ Finset.range (n + 1), (m + i).choose m = (m + n + 1).choose (m + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, ← add_assoc, Nat.choose_succ_succ (m+n+1) m]
    ring

theorem sum_succ_mul_geom_sq (x : ℝ) (n : ℕ) : (1 - x) ^ 2 * ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * x ^ i = 1 - ((n : ℝ) + 1) * x ^ n + (n : ℝ) * x ^ (n + 1) := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem sum_alternating_index_four_mul (n : ℕ) : 4 * ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (i : ℤ) = (-1) ^ n * (2 * (n : ℤ) + 1) - 1 := by
  induction n <;> simp_all [Finset.sum_range_succ, mul_add] <;> ring

theorem sum_Icc_odd_real (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (2 * (i : ℝ) - 1) = (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

theorem sum_Icc_cube_real (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ 3 = ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ 2 := by
  induction n <;> simp_all [Finset.sum_Icc_succ_top]
  ring

theorem sum_Ico_id_real (m n : ℕ) (h : m ≤ n) : 2 * ∑ i ∈ Finset.Ico m n, (i : ℝ) = ((n : ℝ) - m) * ((n : ℝ) + m - 1) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn, mul_add, ih]
    push_cast
    ring

theorem eight_mul_triangular_add_one (n : ℕ) : 8 * (∑ i ∈ Finset.range (n + 1), i) + 1 = (2 * n + 1) ^ 2 := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> nlinarith

theorem sum_div_succ_factorial (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) / (((i + 1).factorial : ℕ) : ℝ) = 1 - 1 / ((n.factorial : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ]
    push_cast
    field_simp <;> ring

theorem telescoping_two_pow_recip (n : ℕ) : ∑ i ∈ Finset.range n, (2 : ℝ) ^ i / (((2 : ℝ) ^ i + 1) * ((2 : ℝ) ^ (i + 1) + 1)) = 1 / 2 - 1 / ((2 : ℝ) ^ n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have h1 : (2 : ℝ) ^ n + 1 ≠ 0 := by positivity
    have h3 : (2 : ℝ) ^ n * 2 + 1 ≠ 0 := by positivity
    field_simp
    ring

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

theorem fib_add_two_le_two_mul (n : ℕ) : Nat.fib (n + 2) ≤ 2 * Nat.fib (n + 1) := by
  rw [Nat.fib_add_two]
  have := Nat.fib_mono (n.le_add_right 1)
  omega

theorem fib_add_six_eq (n : ℕ) : Nat.fib (n + 6) = 4 * Nat.fib (n + 3) + Nat.fib n := by simp [Nat.fib_add_two] <;> omega

theorem geom_sum_succ_eq_one_add_mul (R : Type*) [CommRing R] (x : R) (n : ℕ) : ∑ i ∈ Finset.range (n + 1), x ^ i = 1 + x * ∑ i ∈ Finset.range n, x ^ i := by rw [geom_sum_succ, add_comm]

theorem prod_pow_range_succ_eq (x : ℝ) (n : ℕ) : ∏ i ∈ Finset.range (n + 1), x ^ i = x ^ (n * (n + 1) / 2) := by
  rw [Finset.prod_pow_eq_pow_sum, Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm]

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

theorem recurrence_double_mul_factorial (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * (n + 1) * a n) : ∀ n, a n = 2 ^ n * n.factorial := by
  intro n
  induction n <;> simp only [*, Nat.factorial_succ, Nat.factorial_zero] <;> ring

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

theorem recurrence_second_order_one_two (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = 3 * a (n + 1) - 2 * a n) : ∀ n, a n = a 0 + (a 1 - a 0) * (2 ^ n - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp
    · ring
    · linear_combination h n + 3 * ih (n + 1) (by omega) - 2 * ih n (by omega)

theorem recurrence_period_six (a : ℕ → ℤ) (h : ∀ n, a (n + 2) = a (n + 1) - a n) (n : ℕ) : a (n + 6) = a n := by
  simp only [h]
  ring

theorem tsum_geom_recurrence (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ n, a (n + 1) = r * a n) : ∑' n : ℕ, a n = a 0 / (1 - r) := by
  have h1 : ∀ n, a n = a 0 * r^n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [h, ih]; ring
  rw [tsum_congr h1, tsum_mul_left, tsum_geometric_of_abs_lt_one hr, div_eq_mul_inv]

theorem tendsto_zero_of_geom_recurrence (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ n, a (n + 1) = r * a n) : Filter.Tendsto a Filter.atTop (nhds 0) := by
  have h1 : ∀ n, a n = a 0 * r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [h, ih]; ring
  rw [funext h1]
  simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).const_mul (a 0)

theorem tsum_geometric_succ (x : ℝ) (hx : |x| < 1) : ∑' n : ℕ, x ^ (n + 1) = x / (1 - x) := by
  simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_abs_lt_one hx, div_eq_mul_inv]

theorem tsum_geometric_one_fourth : ∑' n : ℕ, (1 / 4 : ℝ) ^ n = 4 / 3 := by rw [tsum_geometric_of_lt_one] <;> norm_num

theorem recurrence_square_two_pow (a : ℕ → ℕ) (h0 : a 0 = 2) (h : ∀ n, a (n + 1) = a n ^ 2) : ∀ n, a n = 2 ^ (2 ^ n) := by
  intro n
  induction n <;> simp [*, pow_succ, pow_mul]

theorem recurrence_recip_two_sub (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 1 / (2 - a n)) : ∀ n, a n = (n : ℝ) / ((n : ℝ) + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have : (n:ℝ) + 1 ≠ 0 := by positivity
    have e : 2 - (n:ℝ) / (n + 1) = (n + 2) / (n + 1) := by
      field_simp
      try ring
    rw [h, ih, e, one_div_div]
    push_cast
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

theorem sum_range_id_eq_choose_two (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i = (n + 1).choose 2 := by rw [Finset.sum_range_id, Nat.choose_two_right]

theorem hundred_thirty_three_dvd (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 11 ^ (n + 1 + 2) = 11 * 11 ^ (n + 2) by ring,
      show 12 ^ (2 * (n + 1) + 1) = 144 * 12 ^ (2 * n + 1) by ring]
    omega

theorem six_dvd_mul_three_consecutive (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  apply Nat.dvd_of_mod_eq_zero
  have := Nat.mod_lt n (show 6 > 0 by norm_num)
  interval_cases h : n % 6 <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem sq_lt_two_pow_of_five_le (n : ℕ) (hn : 5 ≤ n) : n ^ 2 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n h ih =>
    rw [pow_succ 2 n]
    nlinarith [Nat.mul_le_mul_right n h]

theorem geom_sum_le_card_of_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ (n : ℝ) := (Finset.sum_le_sum fun i _ => pow_le_one₀ h0 h1).trans (by simp)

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

theorem sum_cubic_differences_nat (n : ℕ) : ∑ i ∈ Finset.range n, (3 * i ^ 2 + 3 * i + 1) = n ^ 3 := by
  induction n <;> simp [Finset.sum_range_succ, *]
  ring

theorem sum_hexagonal_numbers_int (n : ℕ) : ∑ i ∈ Finset.range n, (4 * (i : ℤ) + 1) = (n : ℤ) * (2 * (n : ℤ) - 1) := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem sum_range_id_le_half_sq (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith

theorem sum_consecutive_odd_cube (n : ℕ) : ∑ i ∈ Finset.range n, ((n : ℤ) ^ 2 - (n : ℤ) + 1 + 2 * (i : ℤ)) = (n : ℤ) ^ 3 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, (2*(i:ℤ)) = (m:ℤ)*m - m := by
    intro m
    induction m <;> simp [Finset.sum_range_succ, *] <;> ring
  rw [Finset.sum_add_distrib, h]
  simp
  ring

theorem sum_Icc_sq_real (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n <;> simp [Finset.sum_Icc_succ_top, *] <;> ring

theorem sum_range_two_mul_mod_two (n : ℕ) : ∑ i ∈ Finset.range (2 * n), i % 2 = n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k+1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    omega

theorem sum_sq_mul_two_pow_int (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℤ) ^ 2 * 2 ^ i = ((n : ℤ) ^ 2 - 4 * (n : ℤ) + 6) * 2 ^ n - 6 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem sum_mul_pred_three_mul_int (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (i : ℤ) * ((i : ℤ) - 1) = ((n : ℤ) - 2) * ((n : ℤ) - 1) * (n : ℤ) := by
  induction n <;> simp_all [Finset.sum_range_succ, mul_add] <;> ring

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

theorem sum_Icc_two_pow_add_two (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, 2 ^ i + 2 = 2 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), pow_succ 2 (n+1)]
    omega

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

theorem geom_sum_Ico_mul_sub_one (x : ℝ) (m n : ℕ) (h : m ≤ n) : (x - 1) * ∑ i ∈ Finset.Ico m n, x ^ i = x ^ n - x ^ m := by
  rw [mul_comm]
  exact geom_sum_Ico_mul x h

theorem sum_three_pow_real_two_mul (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (3 : ℝ) ^ i = 3 ^ n - 1 := by rw [← geom_sum_mul, mul_comm]; norm_num

theorem sum_neg_one_pow_real_two_mul (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i = 1 - (-1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

theorem sum_three_pow_lt_three_pow (n : ℕ) : ∑ i ∈ Finset.range n, (3 : ℕ) ^ i < 3 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem telescoping_sum_recip_three_gap (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((3 * (i : ℝ) + 1) * (3 * (i : ℝ) + 4)) = (n : ℝ) / (3 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem telescoping_four_consecutive_recip (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2) * ((i : ℝ) + 3) * ((i : ℝ) + 4)) = 1 / 6 - 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    field_simp
    ring

theorem telescoping_sum_odd_over_sq_product (n : ℕ) : ∑ i ∈ Finset.range n, (2 * (i : ℝ) + 3) / (((i : ℝ) + 1) ^ 2 * ((i : ℝ) + 2) ^ 2) = 1 - 1 / ((n : ℝ) + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem prod_three_gap_ratio (n : ℕ) : ∏ i ∈ Finset.range n, (((i : ℝ) + 3) / ((i : ℝ) + 1)) = ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp <;> ring

theorem two_mul_prod_two_pow_two_pow (n : ℕ) : 2 * ∏ i ∈ Finset.range n, 2 ^ (2 ^ i) = 2 ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, ← pow_add, pow_succ 2 n, mul_two]

theorem sum_choose_sq_eq_central (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (n.choose i) ^ 2 = (2 * n).choose n := by
  rw [two_mul, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Nat.choose_symm (Finset.mem_range_succ_iff.1 hk), sq]

theorem sum_choose_mul_neg_one_pow_mul_pow_real (x : ℝ) (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (-1) ^ i * x ^ i = (1 - x) ^ n := by
  rw [sub_eq_neg_add, add_pow]
  exact Finset.sum_congr rfl fun i _ => by rw [neg_pow x, one_pow]; ring

theorem sum_binomial_probability_one (p : ℝ) (n : ℕ) : ∑ i ∈ Finset.range (n + 1), p ^ i * (1 - p) ^ (n - i) * (n.choose i : ℝ) = 1 := by rw [← add_pow, add_sub_cancel, one_pow]

theorem recurrence_double_add_three_pow (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 3 ^ n) : ∀ n, a n = 3 ^ n - 2 ^ n := by
  intro n
  induction n <;> simp [*] <;> ring

theorem recurrence_succ_mul_add_factorial (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = (n + 1) * a n + (n + 1).factorial) : ∀ n, a n = n * n.factorial := fun n => by induction n <;> simp_all [Nat.factorial_succ] <;> ring

theorem recurrence_second_order_neg_two_one (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = -a (n + 1) + 2 * a n) : ∀ n, 3 * a n = 1 - (-2) ^ n := by
  have key : ∀ n, 3 * a n = 1 - (-2) ^ n ∧ 3 * a (n+1) = 1 - (-2) ^ (n+1) := fun n => by
    induction n with
    | zero => norm_num [h0, h1]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show k+1+1 = k+2 from rfl, h]
      linear_combination 2 * ih.1 - ih.2
  exact fun n => (key n).1

theorem recurrence_distinct_roots_general (a : ℕ → ℝ) (p q : ℝ) (h : ∀ n, a (n + 2) = (p + q) * a (n + 1) - p * q * a n) : ∀ n, (p - q) * a n = p ^ n * (a 1 - q * a 0) - q ^ n * (a 1 - p * a 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => ring
    | 1, _ => ring
    | n+2, ih => linear_combination (p - q) * h n + (p + q) * ih (n+1) (by omega) - p * q * ih n (by omega)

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

theorem sum_of_fibonacci_type_recurrence (a : ℕ → ℤ) (h : ∀ n, a (n + 2) = a (n + 1) + a n) (n : ℕ) : ∑ i ∈ Finset.range n, a i = a (n + 1) - a 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, h k]
    linarith

theorem recurrence_sum_of_increments (a f : ℕ → ℝ) (h : ∀ n, a (n + 1) = a n + f n) : ∀ n, a n = a 0 + ∑ i ∈ Finset.range n, f i := by
  intro n
  induction n <;> simp [*, Finset.sum_range_succ, add_assoc]

theorem recurrence_prod_of_ratios (a f : ℕ → ℝ) (h : ∀ n, a (n + 1) = f n * a n) : ∀ n, a n = a 0 * ∏ i ∈ Finset.range n, f i := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [h n, Finset.prod_range_succ, ih]; ring

theorem constant_ratio_of_square_mid (a : ℕ → ℝ) (hpos : ∀ n, 0 < a n) (h : ∀ n, a (n + 1) ^ 2 = a n * a (n + 2)) : ∀ n, a (n + 1) * a 0 = a n * a 1 := by
  intro n
  induction n with
  | zero => ring
  | succ n ih =>
    apply mul_left_cancel₀ (hpos n).ne'
    linear_combination (-a 0) * (h n : a (n+1)^2 = a n * a (n+1+1)) + a (n+1) * ih

theorem recurrence_add_sq_int (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n : ℤ) ^ 2) : ∀ n, 6 * a n = (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    push_cast [h]
    linear_combination ih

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

theorem tsum_repeating_nines : ∑' n : ℕ, 9 * (1 / 10 : ℝ) ^ (n + 1) = 1 := by
  simp_rw [pow_succ, tsum_mul_left, tsum_mul_right, tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num)]
  norm_num

theorem tsum_two_pow_div_three_pow_succ : ∑' n : ℕ, (2 : ℝ) ^ n / 3 ^ (n + 1) = 1 := by
  have h : ∀ n : ℕ, (2:ℝ)^n / 3^(n+1) = (1/3) * (2/3)^n := by
    intro n
    rw [pow_succ, div_pow]
    ring
  rw [tsum_congr h, tsum_mul_left, tsum_geometric_of_lt_one] <;> norm_num

theorem fib_add_five_eq (n : ℕ) : Nat.fib (n + 5) = 5 * Nat.fib (n + 1) + 3 * Nat.fib n := by
  simp only [Nat.fib_add_two]
  ring

theorem fib_sq_sub_mul_add_four (n : ℕ) : (Nat.fib (n + 2) : ℤ) ^ 2 - (Nat.fib n : ℤ) * (Nat.fib (n + 4) : ℤ) = (-1) ^ n := by
  have e : ∀ m, (Nat.fib (m+2):ℤ) = Nat.fib m + Nat.fib (m+1) := fun m => by simp [Nat.fib_add_two]
  have h : ∀ n : ℕ, (Nat.fib (n+1):ℤ)^2 - Nat.fib (n+1) * Nat.fib n - Nat.fib n^2 = (-1)^n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [e k]; linear_combination -ih
  rw [e (n+2), e (n+1), e n]
  linear_combination h n

theorem sum_double_index_add_real (n : ℕ) : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ((i : ℝ) + (j : ℝ)) = (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, (i : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    intro m
    induction m <;> simp [Finset.sum_range_succ, *] <;> ring
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, h]
  ring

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

theorem six_dvd_seven_pow_sub_one (n : ℕ) : (6 : ℤ) ∣ 7 ^ n - 1 := by simpa using sub_dvd_pow_sub_pow (7 : ℤ) 1 n

theorem sum_Ico_recip_mul_succ_real (n : ℕ) (hn : 1 ≤ n) : ∑ i ∈ Finset.Ico 1 n, (1 : ℝ) / ((i : ℝ) * ((i : ℝ) + 1)) = 1 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, ih]
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    push_cast
    field_simp
    ring

theorem one_sub_inv_succ_le_sum_inv_sq (n : ℕ) : 1 - 1 / ((n : ℝ) + 1) ≤ ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have h : 1/((n:ℝ)+1) - 1/((n:ℝ)+1+1) ≤ 1/((n:ℝ)+1)^2 := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    linarith

theorem one_add_mul_add_choose_two_le_pow (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : 1 + (n : ℝ) * x + (n : ℝ) * ((n : ℝ) - 1) / 2 * x ^ 2 ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simp
    · push_cast at *
      rw [pow_succ (1 + x)]
      nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : (0:ℝ) ≤ 1 + x), mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ ((k:ℝ)+1)*k) hx) (pow_nonneg hx 2)]

theorem sum_mul_geom_real (x : ℝ) (n : ℕ) : (1 - x) ^ 2 * ∑ i ∈ Finset.range n, (i : ℝ) * x ^ i = x - (n : ℝ) * x ^ n + ((n : ℝ) - 1) * x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem sum_five_consecutive_product_five_mul (n : ℕ) : 5 * ∑ i ∈ Finset.range n, (i + 1) * (i + 2) * (i + 3) * (i + 4) = n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
  induction n
  · simp
  · rw [Finset.sum_range_succ]; linarith

theorem recurrence_double_sub_index_int (a : ℕ → ℤ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * a n - (n : ℤ)) : ∀ n, a n = (n : ℤ) + 1 := by
  intro n
  induction n <;> simp [*] <;> omega

theorem recurrence_pell_cassini (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 2 * a (n + 1) + a n) : ∀ n, a (n + 1) ^ 2 - 2 * a n * a (n + 1) - a n ^ 2 = (-1) ^ n := by
  intro n
  induction n with
  | zero => simp [h0, h1]
  | succ n ih =>
    have e : a (n + 1 + 1) = _ := h n
    linear_combination -ih + (a (n + 1 + 1) + a n) * e

theorem recurrence_fib_shift_one_one (a : ℕ → ℕ) (h0 : a 0 = 1) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, a n = Nat.fib (n + 1) := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp [h0]
  | one => simp [h1]
  | more n ih1 ih2 =>
    rw [h, ih1, ih2]
    exact (Nat.fib_add_two.trans (add_comm _ _)).symm

theorem recurrence_add_mul_succ_int (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n : ℤ) * ((n : ℤ) + 1)) : ∀ n, 3 * a n = ((n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    push_cast [h]
    linear_combination ih

theorem recurrence_alternating_increment (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (-1) ^ n) : ∀ n, 2 * a n = 1 - (-1) ^ n := by
  intro n
  induction n <;> simp [*, pow_succ] <;> linarith

theorem recurrence_neg_ratio (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = -a n) : ∀ n, a n = a 0 * (-1) ^ n := fun n => by
  induction n with
  | zero => simp
  | succ n ih => rw [h, ih]; ring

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

theorem arith_recurrence_symmetric (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (m k : ℕ) : a (m + 2 * k) + a m = 2 * a (m + k) := by
  have key : ∀ j : ℕ, a (m + j) = a m + j * d := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [← add_assoc, h, ih]; push_cast; ring
  rw [key, key]
  push_cast
  ring

theorem geom_recurrence_symmetric_sq (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (m k : ℕ) : a (m + k) ^ 2 = a m * a (m + 2 * k) := by
  have hf : ∀ n, a n = r^n * a 0 := by
    intro n
    induction n <;> simp [*, pow_succ] <;> ring
  rw [hf (m+k), hf m, hf (m+2*k)]
  ring

theorem two_dvd_fib_three_mul (n : ℕ) : 2 ∣ Nat.fib (3 * n) := (show Nat.fib 3 = 2 by rfl) ▸ Nat.fib_dvd 3 _ (dvd_mul_right 3 n)

theorem four_dvd_five_pow_add_three (n : ℕ) : (4 : ℤ) ∣ 5 ^ n + 3 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

theorem three_dvd_cube_sub_self (n : ℤ) : (3 : ℤ) ∣ n ^ 3 - n := by
  obtain h | h | h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  all_goals rw [Int.dvd_iff_emod_eq_zero]; simp [h, pow_succ, Int.mul_emod, Int.sub_emod]

theorem cube_le_two_pow_of_ten_le (n : ℕ) (hn : 10 ≤ n) : n ^ 3 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith [Nat.mul_le_mul_right (n * n) hn, Nat.mul_le_mul_right n hn]

theorem two_pow_lt_factorial_of_four_le (n : ℕ) (hn : 4 ≤ n) : 2 ^ n < n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ, pow_succ]
    nlinarith [Nat.zero_le (n * 2 ^ n)]

theorem one_add_sum_le_prod_one_add (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (n : ℕ) : 1 + ∑ i ∈ Finset.range n, x i ≤ ∏ i ∈ Finset.range n, (1 + x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    nlinarith [mul_nonneg (sub_nonneg.2 ih) (hx n), mul_nonneg (Finset.sum_nonneg (s := Finset.range n) fun i _ => hx i) (hx n)]

theorem prod_ratio_gap_two_inv (n : ℕ) : ∏ i ∈ Finset.range n, (((i : ℝ) + 1) / ((i : ℝ) + 3)) = 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp <;> ring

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

theorem sum_arith_int_succ (a d : ℤ) (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), (a + (i : ℤ) * d) = ((n : ℤ) + 1) * (2 * a + (n : ℤ) * d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linear_combination ih

theorem sum_even_squares_nat (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * (i + 1)) ^ 2 = 2 * n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_succ_mul_odd_int (n : ℕ) : 6 * ∑ i ∈ Finset.range n, ((i : ℤ) + 1) * (2 * (i : ℤ) + 1) = (n : ℤ) * ((n : ℤ) + 1) * (4 * (n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ]; push_cast; linear_combination ih

theorem sum_succ_mul_three_pow_int (n : ℕ) : 4 * ∑ i ∈ Finset.range n, ((i : ℤ) + 1) * 3 ^ i = (2 * (n : ℤ) - 1) * 3 ^ n + 1 := by
  induction n <;> simp [Finset.sum_range_succ, mul_add, *] <;> ring

theorem geom_sum_mixed_three_two_int (n : ℕ) : ∑ i ∈ Finset.range n, (3 : ℤ) ^ i * 2 ^ (n - 1 - i) = 3 ^ n - 2 ^ n := by simpa using geom_sum₂_mul (3 : ℤ) 2 n

theorem sum_Icc_mul_two_pow_int (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (i : ℤ) * 2 ^ i = ((n : ℤ) - 1) * 2 ^ (n + 1) + 2 := by
  induction n <;> simp_all [Finset.sum_Icc_succ_top] <;> ring

theorem sum_Icc_three_consecutive_product_four_mul (n : ℕ) : 4 * ∑ i ∈ Finset.Icc 1 n, i * (i + 1) * (i + 2) = n * (n + 1) * (n + 2) * (n + 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

theorem sum_range_two_mul_div_two (n : ℕ) : ∑ i ∈ Finset.range (2 * n), i / 2 + n = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      show (2*k)/2 = k by omega, show (2*k+1)/2 = k by omega]
    nlinarith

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

theorem geom_sum_pow_mul_step (x : ℝ) (k n : ℕ) : (x ^ k - 1) * ∑ i ∈ Finset.range n, x ^ (k * i) = x ^ (k * n) - 1 := by simp_rw [pow_mul, mul_geom_sum]

theorem geom_sum_add_split (x : ℝ) (m n : ℕ) : ∑ i ∈ Finset.range (m + n), x ^ i = ∑ i ∈ Finset.range m, x ^ i + x ^ m * ∑ i ∈ Finset.range n, x ^ i := by
  simp [Finset.sum_range_add, Finset.mul_sum, pow_add]

theorem geom_sum_odd_powers_mul (x : ℝ) (n : ℕ) : (1 - x ^ 2) * ∑ i ∈ Finset.range n, x ^ (2 * i + 1) = x - x ^ (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_Icc_one_hundred : ∑ i ∈ Finset.Icc 1 100, i = 5050 := by decide

theorem sum_multiples_three_five_below_thousand : ∑ i ∈ (Finset.range 1000).filter (fun i => 3 ∣ i ∨ 5 ∣ i), i = 233168 := by
  decide +kernel

theorem sum_Icc_ten_cubes : ∑ i ∈ Finset.Icc 1 10, i ^ 3 = 3025 := by decide

end FiniteSums
