import Mathlib

namespace FiniteSums

theorem sum_range_id_double (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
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

theorem prod_fermat_numbers_add_one (n : ℕ) : (∏ i ∈ Finset.range n, (2 ^ (2 ^ i) + 1)) + 1 = 2 ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, (pow_succ 2 n : (2:ℕ)^(n+1) = _), pow_mul, ← ih]
    ring

theorem prod_two_mul_succ_eq (n : ℕ) : ∏ i ∈ Finset.range n, (2 * (i + 1)) = 2 ^ n * n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    ring

theorem arith_recurrence_shift (a : ℕ → ℝ) (d : ℝ) (h : ∀ n, a (n + 1) = a n + d) (n k : ℕ) : a (n + k) = a n + (k : ℝ) * d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, h, ih]
    push_cast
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

theorem recurrence_add_succ_sq (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n + 1) ^ 2) : ∀ n, 6 * a n = n * (n + 1) * (2 * n + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, mul_add, ih]
    ring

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

theorem sum_four_pow_nat (n : ℕ) : 3 * ∑ i ∈ Finset.range n, 4 ^ i + 1 = 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    generalize (∑ i ∈ Finset.range n, 4 ^ i) = S at *
    generalize (4 : ℕ) ^ n = P at *
    omega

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

theorem recurrence_double_add_index_int (a : ℕ → ℤ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 2 * a n + (n : ℤ)) : ∀ n, a n = 2 ^ n - (n : ℤ) - 1 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h k, ih]
    push_cast
    ring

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

theorem tsum_geometric_two_thirds : ∑' n : ℕ, (2 / 3 : ℝ) ^ n = 3 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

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
    nlinarith [ih]

theorem prod_three_gap_ratio (n : ℕ) : ∏ i ∈ Finset.range n, (((i : ℝ) + 3) / ((i : ℝ) + 1)) = ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    have h : ((k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp <;> ring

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

theorem sum_Icc_one_hundred : ∑ i ∈ Finset.Icc 1 100, i = 5050 := by
  first
    | rfl
    | decide
    | (simp [Finset.sum_Icc_id_mul_two])
    | norm_num [Finset.sum_Icc_id_mul_two]

end FiniteSums
