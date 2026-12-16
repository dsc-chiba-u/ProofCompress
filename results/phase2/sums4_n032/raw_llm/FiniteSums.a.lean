import Mathlib

namespace FiniteSums

theorem tsum_half_pow_succ_eq_one : ∑' n : ℕ, ((1 : ℝ) / 2) ^ (n + 1) = 1 := by
  have h : (fun n : ℕ => ((1 : ℝ) / 2) ^ (n + 1)) = fun n : ℕ => ((1 : ℝ) / 2) ^ n * (1 / 2) := by
    funext n
    exact pow_succ _ _
  rw [h, tsum_mul_right, tsum_geometric_two]
  norm_num

theorem recurrence_triangular_closed_form (a : ℕ → ℕ) (h : ∀ n, a (n + 1) = a n + (n + 1)) (n : ℕ) : 2 * a n = 2 * a 0 + n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n]
    nlinarith [ih]

theorem three_mul_sum_odd_squares (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * (i : ℤ) + 1) ^ 2 = n * (4 * (n : ℤ) ^ 2 - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem recurrence_geometric_closed_form (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : a n = a 0 * r ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [h k, ih]
    ring

theorem two_step_eq {α : Type*} (a b : ℕ → α) (f : ℕ → α → α → α) (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (ha : ∀ n, a (n + 2) = f n (a (n + 1)) (a n)) (hb : ∀ n, b (n + 2) = f n (b (n + 1)) (b n)) :
    ∀ n, a n = b n
  | 0 => h0
  | 1 => h1
  | n + 2 => by
    rw [ha, hb, two_step_eq a b f h0 h1 ha hb n, two_step_eq a b f h0 h1 ha hb (n + 1)]

theorem recurrence_lucas_closed_form (a : ℕ → ℕ) (h0 : a 0 = 2) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) (n : ℕ) : (a n : ℤ) = 2 * (Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ) := by
  refine two_step_eq (fun n => (a n : ℤ)) (fun n => 2 * (Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ))
    (fun _ x y => x + y) (by simp [h0]) (by simp [h1, Nat.fib_two]) (fun n => by simp [h n]) (fun n => ?_) n
  have e1 : (Nat.fib (n+2) : ℤ) = Nat.fib n + Nat.fib (n+1) := by exact_mod_cast Nat.fib_add_two
  have e2 : (Nat.fib (n+3) : ℤ) = Nat.fib (n+1) + Nat.fib (n+2) := by exact_mod_cast Nat.fib_add_two
  show 2 * (Nat.fib (n+3) : ℤ) - Nat.fib (n+2) = (2 * (Nat.fib (n+2) : ℤ) - Nat.fib (n+1)) + (2 * Nat.fib (n+1) - Nat.fib n)
  linarith

theorem recurrence_cube_increments (a : ℕ → ℤ) (h : ∀ n, a (n + 1) = a n + 3 * (n : ℤ) ^ 2 + 3 * (n : ℤ) + 1) (n : ℕ) : a n = a 0 + (n : ℤ) ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n, ih]
    push_cast
    ring

theorem recurrence_squaring_double_exponential (a : ℕ → ℕ) (h0 : a 0 = 2) (h : ∀ n, a (n + 1) = a n ^ 2) (n : ℕ) : a n = 2 ^ (2 ^ n) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih]
    first
      | (rw [← pow_mul, pow_succ])
      | (rw [← pow_mul]; ring_nf)
      | (simp [pow_succ, pow_mul])

theorem sum_choose_mul_two_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), n.choose i * 2 ^ i = 3 ^ n := by
  rw [show (3:ℕ)^n = (2+1)^n by norm_num, add_pow]
  apply Finset.sum_congr rfl
  intro i _
  simp only [one_pow, mul_one, Nat.cast_id]
  ring

theorem strictMono_of_arithmetic_pos_diff (a : ℕ → ℝ) (d : ℝ) (hd : 0 < d) (h : ∀ k, a (k + 1) = a k + d) : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [h n]
  linarith

theorem recurrence_double_root_closed_form (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 2) (h : ∀ n, a (n + 2) = 4 * a (n + 1) - 4 * a n) (n : ℕ) : a n = (n : ℝ) * 2 ^ n := by
  refine two_step_eq a (fun n => (n : ℝ) * 2 ^ n) (fun _ x y => 4 * x - 4 * y)
    (by simp [h0]) (by norm_num [h1]) (fun n => h n) (fun n => ?_) n
  beta_reduce
  push_cast
  ring

theorem geometric_sequence_add_index (a : ℕ → ℝ) (r : ℝ) (h : ∀ k, a (k + 1) = r * a k) (m k : ℕ) : a (m + k) = a m * r ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, h, ih]
    ring

theorem tsum_neg_half_pow : ∑' n : ℕ, ((-1 : ℝ) / 2) ^ n = 2 / 3 := by
  rw [tsum_geometric_of_abs_lt_one]
  · norm_num
  · rw [abs_div]
    norm_num

theorem fib_shift (n k : ℕ) : Nat.fib (n + (k + 1)) = Nat.fib k * Nat.fib n + Nat.fib (k + 1) * Nat.fib (n + 1) := by
  rw [← add_assoc, Nat.fib_add]; ring

theorem fib_add_six_eq (n : ℕ) : Nat.fib (n + 6) = 4 * Nat.fib (n + 3) + Nat.fib n := by
  have h1 : Nat.fib (n + 6) = Nat.fib 5 * Nat.fib n + Nat.fib 6 * Nat.fib (n + 1) := fib_shift n 5
  have h2 : Nat.fib (n + 3) = Nat.fib 2 * Nat.fib n + Nat.fib 3 * Nat.fib (n + 1) := fib_shift n 2
  simp only [show Nat.fib 5 = 5 by decide, show Nat.fib 6 = 8 by decide,
    show Nat.fib 2 = 1 by decide, show Nat.fib 3 = 2 by decide] at h1 h2
  omega

theorem geom_partial_sums_tendsto_general (a r : ℝ) (hr : |r| < 1) : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, a * r ^ i) Filter.atTop (nhds (a / (1 - r))) := by
  rw [div_eq_mul_inv]
  exact ((hasSum_geometric_of_abs_lt_one hr).mul_left a).tendsto_sum_nat

theorem tendsto_partial_sums_geometric (r : ℝ) (hr : |r| < 1) : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, r ^ i) Filter.atTop (nhds (1 / (1 - r))) := by
  simpa using geom_partial_sums_tendsto_general 1 r hr

theorem sum_range_two_mul_div_two_add (n : ℕ) : ∑ i ∈ Finset.range (2 * n), i / 2 + n = n * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 2*(n+1) = 2*n+1+1 := by ring
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : (2*n)/2 = n := by omega
    have h2 : (2*n+1)/2 = n := by omega
    rw [h1, h2]
    nlinarith [ih]

theorem sum_ite_even_count (n : ℕ) : ∑ i ∈ Finset.range n, (if Even i then (1 : ℕ) else 0) = (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
    · subst hk
      have h : Even (2*k) := even_two_mul k
      rw [if_pos h]
      omega
    · subst hk
      have h : ¬ Even (2*k+1) := by simp [Nat.even_add_one]
      rw [if_neg h]
      omega

theorem two_mul_sum_fib_three_mul_add_one (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), Nat.fib (3 * i) + 1 = Nat.fib (3 * n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have e1 : 3 * (n + 1) = 3 * n + 3 := by ring
    have e2 : 3 * (n + 1) + 2 = 3 * n + 5 := by ring
    rw [e2, e1]
    have h1 : Nat.fib (3 * n + 5) = Nat.fib (3 * n + 3) + Nat.fib (3 * n + 4) :=
      Nat.fib_add_two
    have h2 : Nat.fib (3 * n + 4) = Nat.fib (3 * n + 2) + Nat.fib (3 * n + 3) :=
      Nat.fib_add_two
    omega

theorem recurrence_add_inv_consecutive_products (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n + 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) (n : ℕ) : a n = 2 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero =>
    rw [h0]
    norm_num
  | succ n ih =>
    rw [h n, ih]
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    have h3 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem recurrence_roots_one_two (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 3 * a (n + 1) - 2 * a n) (n : ℕ) : a n = 2 ^ n - 1 := by
  refine two_step_eq a (fun n => (2 : ℝ) ^ n - 1) (fun _ x y => 3 * x - 2 * y)
    (by norm_num [h0]) (by norm_num [h1]) (fun n => h n) (fun n => ?_) n
  beta_reduce
  ring

theorem strictAnti_of_geometric_lt_one (a : ℕ → ℝ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (h0 : 0 < a 0) (h : ∀ k, a (k + 1) = r * a k) : StrictAnti a := by
  have hpos : ∀ k, 0 < a k := by
    intro k
    induction k with
    | zero => exact h0
    | succ n ih => rw [h n]; exact mul_pos hr0 ih
  apply strictAnti_nat_of_succ_lt
  intro k
  rw [h k]
  have := hpos k
  nlinarith

theorem term_eq_of_partial_sums_sq (a : ℕ → ℕ) (h : ∀ n, ∑ i ∈ Finset.range n, a i = n ^ 2) (n : ℕ) : a n = 2 * n + 1 := by
  have h1 := h (n+1)
  rw [Finset.sum_range_succ, h n] at h1
  nlinarith [h1]

theorem fib_add_four_nat_eq (n : ℕ) : Nat.fib (n + 4) = 3 * Nat.fib (n + 1) + 2 * Nat.fib n := by
  have h1 : Nat.fib (n + 4) = Nat.fib 3 * Nat.fib n + Nat.fib 4 * Nat.fib (n + 1) := fib_shift n 3
  simp only [show Nat.fib 3 = 2 by decide, show Nat.fib 4 = 3 by decide] at h1
  omega

theorem geometric_sequence_tendsto_partial_sums (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ k, a (k + 1) = r * a k) : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, a i) Filter.atTop (nhds (a 0 / (1 - r))) := by
  have ha : ∀ k, a k = a 0 * r ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [h, ih]; ring
  exact Filter.Tendsto.congr (fun n => Finset.sum_congr rfl fun i _ => (ha i).symm) (geom_partial_sums_tendsto_general (a 0) r hr)

theorem recurrence_alternating_sign (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = - a n) (n : ℕ) : a n = (-1) ^ n * a 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n, pow_succ]
    linarith

theorem recurrence_double_add_three (a : ℕ → ℤ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * a n + 3) (n : ℕ) : a n = 2 ^ (n + 2) - 3 := by
  induction n with
  | zero => rw [h0]; norm_num
  | succ k ih =>
    rw [h k, ih]
    ring

theorem tsum_succ_mul_half_pow : ∑' n : ℕ, ((n : ℝ) + 1) * ((1 : ℝ) / 2) ^ n = 4 := by
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := (1/2:ℝ))
    (by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num)
  have h2 := hasSum_geometric_two
  have h3 := h1.add h2
  have h4 : ∀ n : ℕ, ((n : ℝ) + 1) * ((1 : ℝ) / 2) ^ n
      = (n : ℝ) * ((1 : ℝ) / 2) ^ n + ((1 : ℝ) / 2) ^ n := by
    intro n; ring
  calc ∑' n : ℕ, ((n : ℝ) + 1) * ((1 : ℝ) / 2) ^ n
      = ∑' n : ℕ, ((n : ℝ) * ((1 : ℝ) / 2) ^ n + ((1 : ℝ) / 2) ^ n) := tsum_congr h4
    _ = (1/2:ℝ) / (1 - 1/2) ^ 2 + 2 := h3.tsum_eq
    _ = 4 := by norm_num

theorem five_mul_sum_quad_products (n : ℕ) : 5 * ∑ i ∈ Finset.range n, (i + 1) * (i + 2) * (i + 3) * (i + 4) = n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem two_mul_fib_le_fib_add_two (n : ℕ) : 2 * Nat.fib n ≤ Nat.fib (n + 2) := by
  have h : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_mono (Nat.le_succ n)
  rw [Nat.fib_add_two]
  omega

theorem geom_sum_third_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, ((1 : ℝ) / 3) ^ i = 3 / 2 * (1 - ((1 : ℝ) / 3) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem tendsto_partial_sums_half_pow_succ : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ (i + 1)) Filter.atTop (nhds 1) := by
  convert (geom_partial_sums_tendsto_general ((1:ℝ)/2) (1/2) (by rw [abs_of_pos] <;> norm_num)).congr (fun n => Finset.sum_congr rfl fun i _ => (pow_succ' ((1:ℝ)/2) i).symm) using 2
  all_goals norm_num

theorem four_mul_sum_triple_products_range (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i : ℤ) * ((i : ℤ) + 1) * ((i : ℤ) + 2) = ((n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) + 1) * ((n : ℤ) + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

end FiniteSums
