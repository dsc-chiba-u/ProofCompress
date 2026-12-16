import Mathlib

namespace FiniteSums

theorem sum_range_id_double (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_first_odd_numbers (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem geom_sum_real_div (x : ℝ) (hx : x ≠ 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i = (x ^ n - 1) / (x - 1) := by
  exact geom_sum_eq hx n

theorem geom_sum_mul_comm_ring (R : Type*) [CommRing R] (x : R) (n : ℕ) : (x - 1) * ∑ i ∈ Finset.range n, x ^ i = x ^ n - 1 := by
  first
  | exact mul_geom_sum x n
  | (rw [mul_comm]; exact geom_sum_mul x n)
  | (induction n with
     | zero => simp
     | succ k ih =>
       rw [Finset.sum_range_succ, mul_add, ih]
       ring)

theorem telescoping_sum_recip_product (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

theorem arith_sum_explicit (a d : ℝ) (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (a + (i : ℝ) * d) = (n : ℝ) * (2 * a + ((n : ℝ) - 1) * d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem sum_fib_odd_index (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib (2 * i + 1) = Nat.fib (2 * n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have : 2 * (k+1) = 2*k + 2 := by ring
    rw [this, Nat.fib_add_two]

theorem sum_fib_even_index (n : ℕ) : ∑ i ∈ Finset.range (n + 1), Nat.fib (2 * i) + 1 = Nat.fib (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h : Nat.fib (2*(k+1)+1) = Nat.fib (2*k+1) + Nat.fib (2*k+2) := by
      rw [show 2*(k+1)+1 = (2*k+1)+2 by ring]
      rw [Nat.fib_add_two]
    rw [h]
    have h2 : 2*(k+1) = 2*k+2 := by ring
    rw [h2]
    omega

theorem sum_mul_choose_double (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i * n.choose i = n * 2 ^ n := by
  have h1 := Finset.sum_range_reflect (fun i => i * n.choose i) (n+1)
  have h2 : ∑ i ∈ Finset.range (n+1), (n-i) * n.choose i = ∑ i ∈ Finset.range (n+1), i * n.choose i := by
    rw [← h1]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ n := by
      simp at hi
      omega
    show (n-i) * n.choose i = (n+1-1-i) * n.choose (n+1-1-i)
    have e : n+1-1-i = n-i := by omega
    rw [e, Nat.choose_symm hi']
  calc 2 * ∑ i ∈ Finset.range (n+1), i * n.choose i
      = (∑ i ∈ Finset.range (n+1), i * n.choose i) + ∑ i ∈ Finset.range (n+1), i * n.choose i := two_mul _
    _ = (∑ i ∈ Finset.range (n+1), i * n.choose i) + ∑ i ∈ Finset.range (n+1), (n-i) * n.choose i := by rw [h2]
    _ = ∑ i ∈ Finset.range (n+1), n * n.choose i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ≤ n := by
        simp at hi
        omega
      rw [← add_mul]
      congr 1
      omega
    _ = n * 2 ^ n := by rw [← Finset.mul_sum, Nat.sum_range_choose]

theorem second_order_recurrence_two_three (a : ℕ → ℤ) (h0 : a 0 = 2) (h1 : a 1 = 5) (h : ∀ n, a (n + 2) = 5 * a (n + 1) - 6 * a n) : ∀ n, a n = 2 ^ n + 3 ^ n := by
  have key : ∀ n, a n = 2 ^ n + 3 ^ n ∧ a (n+1) = 2 ^ (n+1) + 3 ^ (n+1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨ih2, ?_⟩
      rw [h k, ih1, ih2]
      ring
  intro n
  exact (key n).1

theorem fib_cassini_int (n : ℕ) : ((Nat.fib (n + 1) : ℤ)) ^ 2 = (Nat.fib n : ℤ) * (Nat.fib (n + 2) : ℤ) + (-1) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : Nat.fib (k+2) = Nat.fib k + Nat.fib (k+1) := Nat.fib_add_two
    have h2 : Nat.fib (k+3) = Nat.fib (k+1) + Nat.fib (k+2) := Nat.fib_add_two
    have h1' : (Nat.fib (k+2) : ℤ) = (Nat.fib k : ℤ) + (Nat.fib (k+1) : ℤ) := by exact_mod_cast h1
    have h2' : (Nat.fib (k+3) : ℤ) = (Nat.fib (k+1) : ℤ) + (Nat.fib (k+2) : ℤ) := by exact_mod_cast h2
    show ((Nat.fib (k+2) : ℤ)) ^ 2 = (Nat.fib (k+1) : ℤ) * (Nat.fib (k+3) : ℤ) + (-1) ^ (k+1)
    rw [h2']
    rw [h1'] at ih ⊢
    linear_combination (-1 : ℤ) * ih

theorem tsum_geometric_one_third : ∑' n : ℕ, (1 / 3 : ℝ) ^ n = 3 / 2 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem partial_sum_half_pow_lt_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i < 2 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h n]
  have : (0 : ℝ) < (1 / 2 : ℝ) ^ n := pow_pos (by norm_num) n
  linarith

theorem sum_mul_two_pow_int (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℤ) * 2 ^ i = ((n : ℤ) - 2) * 2 ^ n + 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem recurrence_odd_increments_square (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 2 * n + 1) : ∀ n, a n = n ^ 2 := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ k ih =>
    rw [h k, ih]
    ring

theorem recurrence_factorial_closed_form (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = (n + 1) * a n) : ∀ n, a n = n.factorial := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, ih, Nat.factorial_succ]

theorem geom_sum_with_coeff (a r : ℝ) (hr : r ≠ 1) (n : ℕ) : ∑ i ∈ Finset.range n, a * r ^ i = a * (1 - r ^ n) / (1 - r) := by
  rw [← Finset.mul_sum, geom_sum_eq hr]
  have h1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  have h2 : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  field_simp <;> ring_nf

theorem alternating_sum_squares (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (i : ℤ) ^ 2 = (-1) ^ n * (n : ℤ) * ((n : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem tendsto_partial_sums_half_pow : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i) Filter.atTop (nhds 2) := by
  exact hasSum_geometric_two.tendsto_sum_nat

theorem fibonacci_recurrence_eq_fib (a : ℕ → ℕ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, a n = Nat.fib n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [h0]
    | 1, _ => simp [h1]
    | n+2, ih =>
      rw [h n, ih (n+1) (by omega), ih n (by omega), Nat.fib_add_two]
      ring

theorem second_order_recurrence_linear (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = 2 * a (n + 1) - a n) : ∀ n, a n = a 0 + (n : ℝ) * (a 1 - a 0) := by
  have key : ∀ n : ℕ, a n = a 0 + (n : ℝ) * (a 1 - a 0) ∧ a (n+1) = a 0 + ((n:ℝ)+1) * (a 1 - a 0) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp
      · simp
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      constructor
      · rw [h2]; push_cast; ring
      · rw [h k, h2, h1]; push_cast; ring
  intro n
  exact (key n).1

theorem prod_one_sub_inv_succ_succ (n : ℕ) : ∏ i ∈ Finset.range n, (1 - 1 / ((i : ℝ) + 2)) = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h3 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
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
    rw [h n]
    push_cast
    nlinarith [ih]

theorem fib_add_three_eq (n : ℕ) : Nat.fib (n + 3) = 2 * Nat.fib (n + 1) + Nat.fib n := by
  have h1 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) :=
    Nat.fib_add_two (n := n + 1)
  have h2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) :=
    Nat.fib_add_two
  omega

theorem fib_add_four_int (n : ℕ) : (Nat.fib (n + 4) : ℤ) = 3 * (Nat.fib (n + 2) : ℤ) - (Nat.fib n : ℤ) := by
  have h1 : (Nat.fib (n + 2) : ℤ) = (Nat.fib n : ℤ) + (Nat.fib (n + 1) : ℤ) := by
    exact_mod_cast Nat.fib_add_two (n := n)
  have h2 : (Nat.fib (n + 3) : ℤ) = (Nat.fib (n + 1) : ℤ) + (Nat.fib (n + 2) : ℤ) := by
    have := Nat.fib_add_two (n := n + 1)
    exact_mod_cast this
  have h3 : (Nat.fib (n + 4) : ℤ) = (Nat.fib (n + 2) : ℤ) + (Nat.fib (n + 3) : ℤ) := by
    have := Nat.fib_add_two (n := n + 2)
    exact_mod_cast this
  linarith

theorem lucas_recurrence_closed_form (a : ℕ → ℤ) (h0 : a 0 = 2) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, a n = 2 * (Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ) := by
  have key : ∀ n, a n = 2 * (Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ) ∧ a (n+1) = 2 * (Nat.fib (n + 2) : ℤ) - (Nat.fib (n+1) : ℤ) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp [h0]
      · simp [h1, Nat.fib_two]
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨ih2, ?_⟩
      have e1 : (Nat.fib (k+2) : ℤ) = Nat.fib k + Nat.fib (k+1) := by
        have := Nat.fib_add_two (n := k)
        exact_mod_cast this
      have e2 : (Nat.fib (k+1+2) : ℤ) = Nat.fib (k+1) + Nat.fib (k+2) := by
        have := Nat.fib_add_two (n := k+1)
        exact_mod_cast this
      rw [h k, ih1, ih2]
      have : k + 1 + 1 = k + 2 := rfl
      rw [e2]
      linarith
  intro n
  exact (key n).1

theorem sum_odd_cubes_int (n : ℕ) : ∑ i ∈ Finset.range n, (2 * (i : ℤ) + 1) ^ 3 = (n : ℤ) ^ 2 * (2 * (n : ℤ) ^ 2 - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_Icc_id_double (n : ℕ) : 2 * ∑ i ∈ Finset.Icc 1 n, i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

theorem prod_fermat_numbers_add_one (n : ℕ) : (∏ i ∈ Finset.range n, (2 ^ (2 ^ i) + 1)) + 1 = 2 ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, (pow_succ 2 n : (2:ℕ)^(n+1) = _), pow_mul, ← ih]
    ring

theorem prod_one_add_pow_two_pow_mul (x : ℝ) (n : ℕ) : (1 - x) * ∏ i ∈ Finset.range n, (1 + x ^ (2 ^ i)) = 1 - x ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have h : x ^ (2 ^ (k+1)) = (x ^ (2 ^ k)) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [← mul_assoc, ih, h]
    ring

theorem prod_two_mul_succ_eq (n : ℕ) : ∏ i ∈ Finset.range n, (2 * (i + 1)) = 2 ^ n * n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    ring

theorem tsum_nat_mul_half_pow : ∑' n : ℕ, (n : ℝ) * (1 / 2 : ℝ) ^ n = 2 := by
  have h : ‖(1 / 2 : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]
    norm_num
  rw [tsum_coe_mul_geometric_of_norm_lt_one h]
  norm_num

theorem arith_recurrence_shift (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n k : ℕ) : a (n + k) = a n + (k : ℝ) * d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, h, ih]
    push_cast
    ring

theorem geom_recurrence_shift (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n k : ℕ) : a (n + k) = a n * r ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, h, ih]
    ring

theorem arith_recurrence_mean (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : a (n + 2) + a n = 2 * a (n + 1) := by
  have h1 := h (n + 1)
  have h2 := h n
  linarith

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

theorem recurrence_add_two_pow (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 2 ^ n) : ∀ n, a n + 1 = 2 ^ n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, pow_succ]
    omega

theorem recurrence_triangular_nat (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n + 1)) : ∀ n, 2 * a n = n * (n + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n]
    nlinarith [ih]

theorem recurrence_add_succ_sq (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n + 1) ^ 2) : ∀ n, 6 * a n = n * (n + 1) * (2 * n + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, mul_add, ih]
    ring

theorem recurrence_triple_add_two (a : ℕ → ℤ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 3 * a n + 2) : ∀ n, a n = 2 * 3 ^ n - 1 := by
  intro n
  induction n with
  | zero => rw [h0]; norm_num
  | succ n ih => rw [h, ih]; ring

theorem recurrence_double_root_closed_form (a : ℕ → ℤ) (h0 : a 0 = 1) (h1 : a 1 = 4) (h : ∀ n, a (n + 2) = 4 * a (n + 1) - 4 * a n) : ∀ n, a n = ((n : ℤ) + 1) * 2 ^ n := by
  have key : ∀ n : ℕ, a n = ((n : ℤ) + 1) * 2 ^ n ∧ a (n+1) = ((n : ℤ) + 2) * 2 ^ (n+1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [h0]
      · simp [h1]
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · have := ih.2
        push_cast at this ⊢
        rw [this]
        ring
      · have e : a (k+1+1) = 4 * a (k+1) - 4 * a k := h k
        rw [e, ih.2, ih.1]
        push_cast
        ring
  intro n
  exact (key n).1

theorem recurrence_fib_general_solution (a : ℕ → ℤ) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, a (n + 1) = a 0 * (Nat.fib n : ℤ) + a 1 * (Nat.fib (n + 1) : ℤ) := by
  have key : ∀ n, a (n+1) = a 0 * (Nat.fib n : ℤ) + a 1 * (Nat.fib (n+1) : ℤ) ∧
      a (n+2) = a 0 * (Nat.fib (n+1) : ℤ) + a 1 * (Nat.fib (n+2) : ℤ) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp, ?_⟩
      have := h 0
      simp [Nat.fib_two] at this ⊢
      linarith
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have e := h (n+1)
      have f := Nat.fib_add_two (n := n+1)
      have g : (Nat.fib (n+2) : ℤ) = (Nat.fib n : ℤ) + (Nat.fib (n+1) : ℤ) := by
        exact_mod_cast Nat.fib_add_two (n := n)
      have ih2 : a (n+1+1) = a 0 * (Nat.fib (n+1) : ℤ) + a 1 * (Nat.fib (n+1+1) : ℤ) := ih.2
      have ih1 := ih.1
      show a (n+1+2) = a 0 * (Nat.fib (n+1+1) : ℤ) + a 1 * (Nat.fib (n+1+2) : ℤ)
      rw [e, ih2, ih1, f]
      push_cast
      linear_combination (-(a 0)) * g
  intro n
  exact (key n).1

theorem nine_dvd_four_pow_add_six_mul_sub_one (n : ℕ) : (9 : ℤ) ∣ 4 ^ n + 6 * (n : ℤ) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨4 * k - 2 * (n : ℤ) + 1, ?_⟩
    push_cast
    rw [pow_succ]
    linarith

theorem card_le_geom_sum (x : ℝ) (hx : 1 ≤ x) (n : ℕ) : (n : ℝ) ≤ ∑ i ∈ Finset.range n, x ^ i := by
  calc (n:ℝ) = ∑ i ∈ Finset.range n, (1:ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun i _ => by
      first
        | exact one_le_pow₀ hx
        | exact one_le_pow_of_one_le' hx i
        | simpa using pow_le_pow_left₀ zero_le_one hx i
        | simpa using pow_le_pow_left (by norm_num) hx i)

theorem sum_Icc_cube_four_mul (n : ℕ) : 4 * ∑ i ∈ Finset.Icc 1 n, i ^ 3 = n ^ 2 * (n + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

theorem sum_range_two_mul_succ_id (n : ℕ) : ∑ i ∈ Finset.range (2 * n + 1), i = n * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 2 * (n+1) + 1 = (2*n+1) + 1 + 1 := by ring
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

theorem sum_four_pow_nat (n : ℕ) : 3 * ∑ i ∈ Finset.range n, 4 ^ i + 1 = 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    generalize (∑ i ∈ Finset.range n, 4 ^ i) = S at *
    generalize (4 : ℕ) ^ n = P at *
    omega

theorem sum_range_real_id_double (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [ih]

theorem telescoping_sum_recip_gap_two (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 3)) = 3 / 2 - 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    have h1 : (k:ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k:ℝ) + 2 ≠ 0 := by positivity
    have h3 : (k:ℝ) + 3 ≠ 0 := by positivity
    have h4 : (k:ℝ) + 1 + 1 ≠ 0 := by positivity
    have h5 : (k:ℝ) + 1 + 2 ≠ 0 := by positivity
    have h6 : (k:ℝ) + 1 + 3 ≠ 0 := by positivity
    field_simp
    ring

theorem sum_succ_mul_succ_factorial_add_one (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) * (i + 1).factorial + 1 = (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ (n+1)]
    nlinarith [ih]

theorem sum_arith_nat_offset (a d n : ℕ) : 2 * ∑ i ∈ Finset.range n, (a + i * d) + n * d = n * (2 * a + n * d) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem recurrence_double_add_index_int (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + (n : ℤ)) : ∀ n, a n = 2 ^ n - (n : ℤ) - 1 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, ih]
    push_cast
    ring

theorem recurrence_second_order_three_neg_two (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + 6 * a n) : ∀ n, 5 * a n = 3 ^ n - (-2) ^ n := by
  have key : ∀ n, 5 * a n = 3 ^ n - (-2) ^ n ∧ 5 * a (n+1) = 3 ^ (n+1) - (-2) ^ (n+1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [h0]
      · simp [h1]
    | succ k ih =>
      obtain ⟨h2, h3⟩ := ih
      refine ⟨h3, ?_⟩
      rw [show k + 1 + 1 = k + 2 from rfl, h k]
      have e1 : (3:ℤ) ^ (k+1) = 3 ^ k * 3 := pow_succ _ _
      have e2 : (-2:ℤ) ^ (k+1) = (-2) ^ k * (-2) := pow_succ _ _
      have e3 : (3:ℤ) ^ (k+1+1) = 3 ^ k * 3 * 3 := by rw [pow_succ, pow_succ]
      have e4 : (-2:ℤ) ^ (k+1+1) = (-2) ^ k * (-2) * (-2) := by rw [pow_succ, pow_succ]
      rw [e3, e4]
      rw [e1, e2] at h3
      linarith
  intro n
  exact (key n).1

theorem recurrence_triple_root_closed_form (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 3) (h : ∀ n, a (n + 2) = 6 * a (n + 1) - 9 * a n) : ∀ n, a n = (n : ℤ) * 3 ^ n := by
  have key : ∀ n, a n = (n : ℤ) * 3 ^ n ∧ a (n+1) = ((n+1 : ℕ) : ℤ) * 3 ^ (n+1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [h0]
      · simp [h1]
    | succ k ih =>
      obtain ⟨h2, h3⟩ := ih
      refine ⟨h3, ?_⟩
      rw [h k, h3, h2]
      push_cast
      ring
  intro n
  exact (key n).1

theorem fib_sq_add_two_eq (n : ℕ) : Nat.fib (n + 2) ^ 2 = Nat.fib n ^ 2 + Nat.fib (2 * n + 2) := by
  have h := Nat.fib_add (n+1) n
  have e : 2*n+2 = n+1+n+1 := by ring
  rw [e, h]
  simp only [Nat.fib_add_two]
  ring

theorem alt_sum_odd_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ i = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 2 * (n+1) + 1 = (2*n+1) + 1 + 1 := by ring
    have h2 : (-1:ℤ)^(2*n) = 1 := by rw [pow_mul]; simp
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp only [pow_succ, h2]
    ring

theorem tsum_geometric_two_thirds : ∑' n : ℕ, (2 / 3 : ℝ) ^ n = 3 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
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
  have key : Filter.Tendsto (fun n:ℕ => 1 - 1/((n:ℝ)+1)) Filter.atTop (nhds 1) := by
    have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have := (tendsto_const_nhds (x := (1:ℝ))).sub h0
    simpa using this
  have hs : HasSum (fun n:ℕ => (1:ℝ)/(((n:ℝ)+1)*((n:ℝ)+2))) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · exact key.congr (fun n => (h n).symm)
    · intro i; positivity
  exact hs.tsum_eq

theorem tendsto_geom_partial_sums (r : ℝ) (hr : |r| < 1) : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, r ^ i) Filter.atTop (nhds (1 / (1 - r))) := by
  have h := (hasSum_geometric_of_abs_lt_one hr).tendsto_sum_nat
  rw [one_div]
  exact h

theorem strictAnti_of_arith_recurrence (a : ℕ → ℝ) (d : ℝ) (hd : d < 0) (h : ∀ n, a (n + 1) = a n + d) : StrictAnti a := by
  apply strictAnti_nat_of_succ_lt
  intro n
  have := h n
  linarith

theorem recurrence_half_add_one_le_two (a : ℕ → ℝ) (h0 : a 0 ≤ 2) (h : ∀ n, a (n + 1) = a n / 2 + 1) : ∀ n, a n ≤ 2 := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [h n]
    linarith

theorem recurrence_recip_one_add (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n / (1 + a n)) : ∀ n, a n = 1 / ((n : ℝ) + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih]
    have hn : (n:ℝ) + 1 ≠ 0 := by positivity
    have hn1 : (n:ℝ) + 1 + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    try ring

theorem six_dvd_cube_add_five_mul (n : ℤ) : (6 : ℤ) ∣ n ^ 3 + 5 * n := by
  apply Int.dvd_of_emod_eq_zero
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;> simp [h, pow_succ, Int.add_emod, Int.mul_emod]

theorem sum_Icc_recip_mul_succ (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / ((i : ℝ) * ((i : ℝ) + 1)) = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    have h1 : (n:ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n:ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

theorem sum_range_sum_range_succ_one (n : ℕ) : 2 * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (i + 1), (1 : ℕ) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ∑ j ∈ Finset.range (n+1), (1:ℕ) = n+1 := by simp
    rw [Finset.sum_range_succ, mul_add, ih, h]
    ring

theorem prod_two_pow_range_sq (n : ℕ) : (∏ i ∈ Finset.range (n + 1), (2 : ℕ) ^ i) ^ 2 = 2 ^ (n * (n + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_pow, ih, ← pow_mul, ← pow_add]
    congr 1
    ring

theorem sum_alternating_index_even_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n), (-1 : ℤ) ^ i * (i : ℤ) = -(n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (-1:ℤ)^(2*n) = 1 := by
      rw [pow_mul]; simp
    have e : 2 * (n+1) = 2*n+1+1 := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, ih, pow_succ, h]
    push_cast
    ring

theorem sum_range_mul_succ_real (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (i : ℝ) * ((i : ℝ) + 1) = ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linear_combination ih

theorem sum_add_choose_hockey (m n : ℕ) : ∑ i ∈ Finset.range (n + 1), (m + i).choose m = (m + n + 1).choose (m + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h := Nat.choose_succ_succ (m+n+1) m
    have e1 : m + (n+1) = m+n+1 := by ring
    rw [e1, h]
    ring

theorem sum_succ_mul_geom_sq (x : ℝ) (n : ℕ) : (1 - x) ^ 2 * ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * x ^ i = 1 - ((n : ℝ) + 1) * x ^ n + (n : ℝ) * x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem sum_div_succ_factorial (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) / (((i + 1).factorial : ℕ) : ℝ) = 1 - 1 / ((n.factorial : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h : (((k+1).factorial : ℕ) : ℝ) = ((k:ℝ)+1) * (k.factorial : ℝ) := by
      push_cast [Nat.factorial_succ]; ring
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    rw [h]
    have hk1 : ((k:ℝ)+1) ≠ 0 := by positivity
    field_simp <;> ring

theorem sum_sqrt_succ_sub_sqrt (n : ℕ) : ∑ i ∈ Finset.range n, (Real.sqrt ((i : ℝ) + 1) - Real.sqrt (i : ℝ)) = Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sin_two_pow_mul_eq_prod_cos (x : ℝ) (n : ℕ) : Real.sin (2 ^ n * x) = 2 ^ n * Real.sin x * ∏ i ∈ Finset.range n, Real.cos (2 ^ i * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (2:ℝ)^(n+1) * x = 2 * (2^n * x) := by ring
    rw [h, Real.sin_two_mul, ih, Finset.prod_range_succ]
    ring

theorem sin_half_mul_sum_cos (x : ℝ) (n : ℕ) : 2 * Real.sin (x / 2) * ∑ i ∈ Finset.range n, Real.cos ((2 * (i : ℝ) + 1) * x / 2) = Real.sin ((n : ℝ) * x) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h2 : Real.sin (((k+1:ℕ):ℝ)*x) = Real.sin ((2*(k:ℝ)+1)*x/2 + x/2) := by
      congr 1; push_cast; ring
    have h3 : Real.sin ((k:ℝ)*x) = Real.sin ((2*(k:ℝ)+1)*x/2 - x/2) := by
      congr 1; ring
    rw [h2, h3, Real.sin_add, Real.sin_sub]
    ring

theorem fib_add_six_eq (n : ℕ) : Nat.fib (n + 6) = 4 * Nat.fib (n + 3) + Nat.fib n := by
  have h2 : Nat.fib (n+2) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
  have h3 : Nat.fib (n+3) = Nat.fib (n+1) + Nat.fib (n+2) := Nat.fib_add_two (n := n+1)
  have h4 : Nat.fib (n+4) = Nat.fib (n+2) + Nat.fib (n+3) := Nat.fib_add_two (n := n+2)
  have h5 : Nat.fib (n+5) = Nat.fib (n+3) + Nat.fib (n+4) := Nat.fib_add_two (n := n+3)
  have h6 : Nat.fib (n+6) = Nat.fib (n+4) + Nat.fib (n+5) := Nat.fib_add_two (n := n+4)
  omega

theorem geom_sum_succ_eq_one_add_mul (R : Type*) [CommRing R] (x : R) (n : ℕ) : ∑ i ∈ Finset.range (n + 1), x ^ i = 1 + x * ∑ i ∈ Finset.range n, x ^ i := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, pow_succ]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem recurrence_double_sub_one (a : ℕ → ℤ) (h : ∀ n, a (n + 1) = 2 * a n - 1) : ∀ n, a n = 2 ^ n * (a 0 - 1) + 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n, ih]
    ring

theorem recurrence_ratio_recip (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = ((n : ℝ) + 1) / ((n : ℝ) + 2) * a n) : ∀ n, a n = 1 / ((n : ℝ) + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    have h1 : (n:ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n:ℝ) + 2 ≠ 0 := by positivity
    push_cast
    have h3 : (n:ℝ) + 1 + 1 = n + 2 := by ring
    rw [h3]
    field_simp

theorem recurrence_add_recip_product (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) : ∀ n, a n = (n : ℝ) / ((n : ℝ) + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    have h1 : (n:ℝ)+1 ≠ 0 := by positivity
    have h2 : (n:ℝ)+2 ≠ 0 := by positivity
    have h3 : (n:ℝ)+1+1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem recurrence_add_four_mul_add_one (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 4 * (n : ℤ) + 1) : ∀ n, a n = (n : ℤ) * (2 * (n : ℤ) - 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    push_cast
    ring

theorem recurrence_second_order_three_neg_one (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 2 * a (n + 1) + 3 * a n) : ∀ n, 4 * a n = 3 ^ n - (-1) ^ n := by
  have key : ∀ n, 4 * a n = 3 ^ n - (-1) ^ n ∧ 4 * a (n+1) = 3 ^ (n+1) - (-1) ^ (n+1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [h0]
      · norm_num [h1]
    | succ n ih =>
      obtain ⟨h2, h3⟩ := ih
      refine ⟨h3, ?_⟩
      show 4 * a (n + 2) = 3 ^ (n + 2) - (-1) ^ (n + 2)
      rw [h n]
      have e1 : (3:ℤ) ^ (n+2) = 3 ^ n * 9 := by ring
      have e2 : (-1:ℤ) ^ (n+2) = (-1) ^ n := by ring
      have e3 : (3:ℤ) ^ (n+1) = 3 ^ n * 3 := by ring
      have e4 : (-1:ℤ) ^ (n+1) = -(-1) ^ n := by ring
      rw [e3, e4] at h3
      rw [e1, e2]
      linarith
  intro n
  exact (key n).1

theorem recurrence_period_six (a : ℕ → ℤ) (h : ∀ n, a (n + 2) = a (n + 1) - a n) (n : ℕ) : a (n + 6) = a n := by
  have h0 : a (n + 2) = a (n + 1) - a n := h n
  have h1 : a (n + 3) = a (n + 2) - a (n + 1) := h (n + 1)
  have h2 : a (n + 4) = a (n + 3) - a (n + 2) := h (n + 2)
  have h3 : a (n + 5) = a (n + 4) - a (n + 3) := h (n + 3)
  have h4 : a (n + 6) = a (n + 5) - a (n + 4) := h (n + 4)
  linarith

theorem tendsto_zero_of_geom_recurrence (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ n, a (n + 1) = r * a n) : Filter.Tendsto a Filter.atTop (nhds 0) := by
  have h1 : ∀ n, a n = a 0 * r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [h n, ih, pow_succ]
      ring
  have h2 : a = fun n => a 0 * r ^ n := funext h1
  rw [h2]
  have h3 := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).const_mul (a 0)
  rw [mul_zero] at h3
  exact h3

theorem recurrence_double_add_two_pow (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 2 ^ n) : ∀ n, 2 * a n = n * 2 ^ n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, pow_succ]
    nlinarith [ih]

theorem recurrence_add_cube_int (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n : ℤ) ^ 3) : ∀ n, 4 * a n = (n : ℤ) ^ 2 * ((n : ℤ) - 1) ^ 2 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k]
    push_cast
    linear_combination ih

theorem recurrence_system_linear (a b : ℕ → ℝ) (ha : ∀ n, a (n + 1) = a n + b n) (hb : ∀ n, b (n + 1) = b n) : ∀ n, a n = a 0 + (n : ℝ) * b 0 := by
  have hb' : ∀ n, b n = b 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih => rw [hb k, ih]
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ha k, ih, hb' k]
    push_cast
    ring

theorem hundred_thirty_three_dvd (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    have h1 : 11 ^ (n + 1 + 2) = 11 * 11 ^ (n + 2) := by ring
    have h2 : 12 ^ (2 * (n + 1) + 1) = 144 * 12 ^ (2 * n + 1) := by ring
    rw [h1, h2]
    generalize 11 ^ (n + 2) = A at hk ⊢
    generalize 12 ^ (2 * n + 1) = B at hk ⊢
    exact ⟨11 * k + B, by omega⟩

theorem sum_range_sq_le_cube (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [sq_nonneg k, Nat.zero_le k]

theorem strictMono_partial_sums_of_pos (a : ℕ → ℝ) (h : ∀ i, 0 < a i) : StrictMono (fun n : ℕ => ∑ i ∈ Finset.range n, a i) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [Finset.sum_range_succ]
  have := h n
  linarith

theorem prod_odd_ratio (n : ℕ) : ∏ i ∈ Finset.range n, ((2 * (i : ℝ) + 3) / (2 * (i : ℝ) + 1)) = 2 * (n : ℝ) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have h : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2*(n:ℝ)+1) * ((2*(n:ℝ)+3)/(2*(n:ℝ)+1)) = 2*(n:ℝ)+3 := by
      first
        | (field_simp; done)
        | (field_simp; ring)
    rw [h2]
    push_cast
    ring

theorem sum_consecutive_odd_cube (n : ℕ) : ∑ i ∈ Finset.range n, ((n : ℤ) ^ 2 - (n : ℤ) + 1 + 2 * (i : ℤ)) = (n : ℤ) ^ 3 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, (2*(i:ℤ)) = (m:ℤ)*m - m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [Finset.sum_add_distrib, h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem sum_Icc_sq_real (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

theorem sum_sq_mul_two_pow_int (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℤ) ^ 2 * 2 ^ i = ((n : ℤ) ^ 2 - 4 * (n : ℤ) + 6) * 2 ^ n - 6 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_succ_cube_four_mul (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i + 1) ^ 3 = n ^ 2 * (n + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_range_fourth_pow_real (n : ℕ) : 30 * ∑ i ∈ Finset.range n, (i : ℝ) ^ 4 = ((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1) * (3 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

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
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

theorem sum_Icc_mul_factorial_add_one (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, i * i.factorial + 1 = (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.factorial_succ (n+1)]
    nlinarith [ih]

theorem geom_sum_succ_pow_mul_sub_one (x : ℝ) (n : ℕ) : (x - 1) * ∑ i ∈ Finset.range n, x ^ (i + 1) = x ^ (n + 1) - x := by
  have h : ∑ i ∈ Finset.range n, x ^ (i + 1) = (∑ i ∈ Finset.range n, x ^ i) * x := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
  rw [h]
  have := mul_geom_sum x n
  calc (x - 1) * ((∑ i ∈ Finset.range n, x ^ i) * x) = ((x - 1) * ∑ i ∈ Finset.range n, x ^ i) * x := by ring
    _ = (x ^ n - 1) * x := by rw [this]
    _ = x ^ (n + 1) - x := by ring

theorem prod_three_gap_ratio (n : ℕ) : ∏ i ∈ Finset.range n, (((i : ℝ) + 3) / ((i : ℝ) + 1)) = ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    have h : ((k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp <;> ring

theorem recurrence_double_add_three_pow (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + 3 ^ n) : ∀ n, a n = 3 ^ n - 2 ^ n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [h n, ih]; ring

theorem recurrence_sqrt_two_add_le_two (a : ℕ → ℝ) (h0 : a 0 ≤ 2) (h : ∀ n, a (n + 1) = Real.sqrt (2 + a n)) : ∀ n, a n ≤ 2 := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [h n, Real.sqrt_le_iff]
    constructor
    · norm_num
    · nlinarith

theorem recurrence_average_invariant (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = (a (n + 1) + a n) / 2) : ∀ n, 2 * a (n + 1) + a n = 2 * a 1 + a 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : a (n+1+1) = (a (n+1) + a n)/2 := h n
    linarith

theorem recurrence_prod_of_ratios (a f : ℕ → ℝ) (h : ∀ n, a (n + 1) = f n * a n) : ∀ n, a n = a 0 * ∏ i ∈ Finset.range n, f i := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n, Finset.prod_range_succ]
    rw [ih]
    ring

theorem tendsto_affine_recurrence (a : ℕ → ℝ) (r c : ℝ) (hr : |r| < 1) (h : ∀ n, a (n + 1) = r * a n + c) : Filter.Tendsto a Filter.atTop (nhds (c / (1 - r))) := by
  obtain ⟨L, hLdef⟩ : ∃ L, L = c / (1 - r) := ⟨_, rfl⟩
  rw [← hLdef]
  have h1 : (1 - r) ≠ 0 := by
    have := (abs_lt.mp hr).2
    exact ne_of_gt (by linarith)
  have h2 : L * (1 - r) = c := by
    rw [hLdef]; exact div_mul_cancel₀ c h1
  have hL : r * L + c = L := by linarith
  have key : ∀ n, a n = (a 0 - L) * r ^ n + L := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [h n, ih, pow_succ]
      linear_combination hL
  have ht : Filter.Tendsto (fun n => (a 0 - L) * r ^ n + L) Filter.atTop
      (nhds ((a 0 - L) * 0 + L)) :=
    ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).const_mul (a 0 - L)).add_const L
  rw [mul_zero, zero_add] at ht
  exact ht.congr (fun n => (key n).symm)

theorem tsum_succ_mul_half_pow : ∑' n : ℕ, ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n = 4 := by
  have h1 : HasSum (fun n:ℕ => (n:ℝ) * (1/2:ℝ)^n) ((1/2)/(1-1/2)^2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num)
  have h2 : HasSum (fun n:ℕ => (1/2:ℝ)^n) 2 := hasSum_geometric_two
  have h3 := h1.add h2
  have h4 : (fun n:ℕ => ((n:ℝ)+1)*(1/2:ℝ)^n) = fun n:ℕ => (n:ℝ)*(1/2:ℝ)^n + (1/2:ℝ)^n := by
    funext n; ring
  rw [h4, h3.tsum_eq]
  norm_num

theorem tsum_nat_mul_two_thirds_pow : ∑' n : ℕ, (n : ℝ) * (2 / 3 : ℝ) ^ n = 6 := by
  have h : ‖(2/3:ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]
    norm_num
  rw [tsum_coe_mul_geometric_of_norm_lt_one h]
  norm_num

theorem three_mul_sum_range_sq_le_cube (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have h : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    nlinarith [h, ih]

theorem eight_dvd_nine_pow_sub_one (n : ℕ) : (8 : ℤ) ∣ 9 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨9 * k + 1, by rw [pow_succ]; linarith⟩

theorem thirteen_dvd_three_pow_three_mul_sub_one (n : ℕ) : (13 : ℤ) ∣ 3 ^ (3 * n) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    have h : (3:ℤ)^(3*(n+1)) = 3^(3*n) * 27 := by
      rw [show 3*(n+1) = 3*n+3 by ring, pow_add]
      norm_num
    rw [h]
    exact ⟨27*k+2, by linarith⟩

theorem one_add_mul_add_choose_two_le_pow (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : 1 + (n : ℝ) * x + (n : ℝ) * ((n : ℝ) - 1) / 2 * x ^ 2 ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk : (0:ℝ) ≤ (k:ℝ) * ((k:ℝ) - 1) := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp
      · have : (1:ℝ) ≤ k := by exact_mod_cast h
        nlinarith
    have h1 : 0 ≤ 1 + x := by linarith
    have h2 := mul_le_mul_of_nonneg_right ih h1
    push_cast
    rw [pow_succ (1 + x) k]
    have h3 : 0 ≤ (k:ℝ)*((k:ℝ)-1)/2 * x^3 :=
      mul_nonneg (div_nonneg hk (by norm_num)) (pow_nonneg hx 3)
    nlinarith [h2, h3]

theorem recurrence_fib_shift_one_one (a : ℕ → ℕ) (h0 : a 0 = 1) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) : ∀ n, a n = Nat.fib (n + 1) := by
  have key : ∀ n, a n = Nat.fib (n + 1) ∧ a (n + 1) = Nat.fib (n + 2) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp [h0]
      · simp [h1]
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨ih2, ?_⟩
      have e : a (k + 1 + 1) = a (k + 1) + a k := h k
      have f : Nat.fib (k + 1 + 2) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      rw [e, f, ih1, ih2]
      omega
  intro n
  exact (key n).1

theorem recurrence_alternating_increment (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (-1) ^ n) : ∀ n, 2 * a n = 1 - (-1) ^ n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, pow_succ]
    linarith

theorem recurrence_linked_quadratic (a b : ℕ → ℝ) (ha : ∀ n, a (n + 1) = a n + b n) (hb : ∀ n, b (n + 1) = b n + 2) : ∀ n, a n = a 0 + (n : ℝ) * b 0 + (n : ℝ) * ((n : ℝ) - 1) := by
  have hb' : ∀ n : ℕ, b n = b 0 + 2 * (n : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [hb k, ih]
      push_cast
      ring
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ha k, ih, hb' k]
    push_cast
    ring

theorem two_dvd_fib_three_mul (n : ℕ) : 2 ∣ Nat.fib (3 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : 3 * (n + 1) = 3 * n + 1 + 2 := by ring
    have h2 : Nat.fib (3 * n + 1 + 2) = Nat.fib (3 * n + 1) + Nat.fib (3 * n + 1 + 1) := Nat.fib_add_two
    have h1 : Nat.fib (3 * n + 1 + 1) = Nat.fib (3 * n) + Nat.fib (3 * n + 1) := Nat.fib_add_two
    rw [e, h2, h1]
    omega

theorem four_dvd_five_pow_add_three (n : ℕ) : (4 : ℤ) ∣ 5 ^ n + 3 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨5*k - 3, by rw [pow_succ]; linarith⟩

theorem tsum_geometric_sq_step (x : ℝ) (hx : |x| < 1) : ∑' n : ℕ, x ^ (2 * n) = 1 / (1 - x ^ 2) := by
  have h1 : ∀ n : ℕ, x ^ (2 * n) = (x ^ 2) ^ n := fun n => by rw [pow_mul]
  simp_rw [h1]
  have h2 : x ^ 2 < 1 := by
    obtain ⟨a, b⟩ := abs_lt.mp hx
    nlinarith
  rw [tsum_geometric_of_lt_one (sq_nonneg x) h2, one_div]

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
  have h3 := (tendsto_const_nhds (x := (1/4:ℝ))).sub h2
  rw [sub_zero] at h3
  have h4 : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1:ℝ)/(((i:ℝ)+1)*((i:ℝ)+2)*((i:ℝ)+3))) Filter.atTop (nhds (1/4)) :=
    h3.congr (fun n => (h n).symm)
  have h5 : HasSum (fun n : ℕ => (1:ℝ)/(((n:ℝ)+1)*((n:ℝ)+2)*((n:ℝ)+3))) (1/4) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity) _).mpr h4
  exact h5.tsum_eq

theorem sum_Icc_mul_two_pow_int (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (i : ℤ) * 2 ^ i = ((n : ℤ) - 1) * 2 ^ (n + 1) + 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

theorem sin_half_mul_sum_sin (x : ℝ) (n : ℕ) : 2 * Real.sin (x / 2) * ∑ i ∈ Finset.range n, Real.sin ((2 * (i : ℝ) + 1) * x / 2) = 1 - Real.cos ((n : ℝ) * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : Real.cos ((n : ℝ) * x) = Real.cos (((2 * (n : ℝ) + 1) * x / 2) - x / 2) := by
      congr 1; ring
    have h2 : Real.cos (((n + 1 : ℕ) : ℝ) * x) = Real.cos (((2 * (n : ℝ) + 1) * x / 2) + x / 2) := by
      push_cast
      congr 1; ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    ring

theorem sum_range_choose_add_one (n : ℕ) : ∑ i ∈ Finset.range n, n.choose i + 1 = 2 ^ n := by
  have h := Nat.sum_range_choose n
  rw [Finset.sum_range_succ, Nat.choose_self] at h
  exact h

theorem pow_three_halves_le_fib (n : ℕ) : ((3 : ℝ) / 2) ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  have h : ∀ n : ℕ, ((3 : ℝ) / 2) ^ n ≤ (Nat.fib (n + 2) : ℝ) ∧ ((3 : ℝ) / 2) ^ (n + 1) ≤ (Nat.fib (n + 3) : ℝ) := by
    intro n
    induction n with
    | zero =>
      have h2 : Nat.fib 2 = 1 := by decide
      have h3 : Nat.fib 3 = 2 := by decide
      simp only [zero_add]
      rw [h2, h3]
      norm_num
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨h2, ?_⟩
      have hf : Nat.fib (n + 1 + 3) = Nat.fib (n + 2) + Nat.fib (n + 3) := by
        rw [show n + 1 + 3 = (n + 2) + 2 from rfl, Nat.fib_add_two]
      have hf' : (Nat.fib (n + 1 + 3) : ℝ) = (Nat.fib (n + 2) : ℝ) + (Nat.fib (n + 3) : ℝ) := by
        exact_mod_cast hf
      rw [hf']
      have hp : 0 < ((3 : ℝ) / 2) ^ n := by positivity
      have e1 : ((3 : ℝ) / 2) ^ (n + 1) = ((3 : ℝ) / 2) ^ n * (3 / 2) := by ring
      have e2 : ((3 : ℝ) / 2) ^ (n + 1 + 1) = ((3 : ℝ) / 2) ^ n * (9 / 4) := by ring
      rw [e2]
      rw [e1] at h2
      linarith
  exact (h n).1

theorem fib_sq_sub_mul_sub_sq_int (n : ℕ) : (Nat.fib (n + 1) : ℤ) ^ 2 - (Nat.fib (n + 1) : ℤ) * (Nat.fib n : ℤ) - (Nat.fib n : ℤ) ^ 2 = (-1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : Nat.fib (n+1+1) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
    rw [h]
    push_cast
    rw [pow_succ]
    linear_combination (-1 : ℤ) * ih

theorem geom_sum_odd_powers_mul (x : ℝ) (n : ℕ) : (1 - x ^ 2) * ∑ i ∈ Finset.range n, x ^ (2 * i + 1) = x - x ^ (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h : x^(2*(n+1)+1) = x^(2*n+1) * x^2 := by ring
    rw [h]
    ring

theorem sum_Icc_one_hundred : ∑ i ∈ Finset.Icc 1 100, i = 5050 := by
  first
    | rfl
    | decide
    | (simp [Finset.sum_Icc_id_mul_two])
    | norm_num [Finset.sum_Icc_id_mul_two]

theorem sum_Icc_ten_cubes : ∑ i ∈ Finset.Icc 1 10, i ^ 3 = 3025 := by
  first
  | rfl
  | decide
  | simp [Finset.sum_Icc_succ_top]

end FiniteSums
