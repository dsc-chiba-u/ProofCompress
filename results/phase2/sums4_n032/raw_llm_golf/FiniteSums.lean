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

theorem two_step_eq {α : Type*} (a b : ℕ → α) (f : ℕ → α → α → α) (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (ha : ∀ n, a (n + 2) = f n (a (n + 1)) (a n)) (hb : ∀ n, b (n + 2) = f n (b (n + 1)) (b n)) :
    ∀ n, a n = b n
  | 0 => h0
  | 1 => h1
  | n + 2 => by
    rw [ha, hb, two_step_eq a b f h0 h1 ha hb n, two_step_eq a b f h0 h1 ha hb (n + 1)]

theorem recurrence_lucas_closed_form (a : ℕ → ℕ) (h0 : a 0 = 2) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) (n : ℕ) : (a n : ℤ) = 2 * (Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ) := by
  refine two_step_eq (fun n => (a n : ℤ)) (fun n => 2 * (Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ))
    (fun _ x y => x + y) (by simp [h0]) (by simp [h1, Nat.fib_two]) (fun n => by simp [h n]) (fun n => by simp [Nat.fib_add_two]; ring) n

theorem recurrence_cube_increments (a : ℕ → ℤ) (h : ∀ n, a (n + 1) = a n + 3 * (n : ℤ) ^ 2 + 3 * (n : ℤ) + 1) (n : ℕ) : a n = a 0 + (n : ℤ) ^ 3 := by
  induction n <;> simp [h, *] <;> ring

theorem recurrence_squaring_double_exponential (a : ℕ → ℕ) (h0 : a 0 = 2) (h : ∀ n, a (n + 1) = a n ^ 2) (n : ℕ) : a n = 2 ^ (2 ^ n) := by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [h, ih, ← pow_mul, pow_succ]

theorem sum_choose_mul_two_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), n.choose i * 2 ^ i = 3 ^ n := by
  rw [show (3:ℕ) = 2 + 1 by rfl, add_pow]
  simp [mul_comm]

theorem strictMono_of_arithmetic_pos_diff (a : ℕ → ℝ) (d : ℝ) (hd : 0 < d) (h : ∀ k, a (k + 1) = a k + d) : StrictMono a := strictMono_nat_of_lt_succ fun n => by linarith [h n]

theorem recurrence_double_root_closed_form (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 2) (h : ∀ n, a (n + 2) = 4 * a (n + 1) - 4 * a n) (n : ℕ) : a n = (n : ℝ) * 2 ^ n := by
  refine two_step_eq a (fun n => (n : ℝ) * 2 ^ n) (fun _ x y => 4 * x - 4 * y)
    (by simp [h0]) (by norm_num [h1]) h (fun n => ?_) n
  push_cast
  ring

theorem geometric_sequence_add_index (a : ℕ → ℝ) (r : ℝ) (h : ∀ k, a (k + 1) = r * a k) (m k : ℕ) : a (m + k) = a m * r ^ k := by
  induction k <;> simp [← add_assoc, h, pow_succ, *] <;> ring

theorem tsum_neg_half_pow : ∑' n : ℕ, ((-1 : ℝ) / 2) ^ n = 2 / 3 := by
  rw [tsum_geometric_of_abs_lt_one] <;> norm_num [abs_div]

theorem fib_add_six_eq (n : ℕ) : Nat.fib (n + 6) = 4 * Nat.fib (n + 3) + Nat.fib n := by simp only [Nat.fib_add_two]; ring

theorem geom_partial_sums_tendsto_general (a r : ℝ) (hr : |r| < 1) : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, a * r ^ i) Filter.atTop (nhds (a / (1 - r))) := ((hasSum_geometric_of_abs_lt_one hr).mul_left a).tendsto_sum_nat

theorem tendsto_partial_sums_geometric (r : ℝ) (hr : |r| < 1) : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, r ^ i) Filter.atTop (nhds (1 / (1 - r))) := by
  simpa using geom_partial_sums_tendsto_general 1 r hr

theorem sum_range_two_mul_div_two_add (n : ℕ) : ∑ i ∈ Finset.range (2 * n), i / 2 + n = n * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      show (2*n)/2 = n by omega, show (2*n+1)/2 = n by omega]
    nlinarith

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
    rw [Finset.sum_range_succ, show 3 * (n + 1) = 3 * n + 3 by ring, Nat.fib_add_two (n := 3 * n + 3)]
    have : Nat.fib (3 * n + 3 + 1) = Nat.fib (3 * n + 2) + Nat.fib (3 * n + 3) := Nat.fib_add_two
    omega

theorem recurrence_add_inv_consecutive_products (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = a n + 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) (n : ℕ) : a n = 2 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num [h0]
  | succ n ih =>
    rw [h n, ih]
    push_cast
    field_simp
    ring

theorem recurrence_roots_one_two (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 3 * a (n + 1) - 2 * a n) (n : ℕ) : a n = 2 ^ n - 1 := two_step_eq a (fun n => (2 : ℝ) ^ n - 1) (fun _ x y => 3 * x - 2 * y)
    (by norm_num [h0]) (by norm_num [h1]) h (fun n => by beta_reduce; ring) n

theorem strictAnti_of_geometric_lt_one (a : ℕ → ℝ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (h0 : 0 < a 0) (h : ∀ k, a (k + 1) = r * a k) : StrictAnti a := strictAnti_nat_of_succ_lt fun k => by
  have : 0 < a k := by
    induction k with
    | zero => exact h0
    | succ n ih => rw [h]; exact mul_pos hr0 ih
  rw [h]; nlinarith

theorem term_eq_of_partial_sums_sq (a : ℕ → ℕ) (h : ∀ n, ∑ i ∈ Finset.range n, a i = n ^ 2) (n : ℕ) : a n = 2 * n + 1 := by
  have := h (n+1)
  rw [Finset.sum_range_succ, h] at this
  nlinarith

theorem fib_add_four_nat_eq (n : ℕ) : Nat.fib (n + 4) = 3 * Nat.fib (n + 1) + 2 * Nat.fib n := by
  rw [Nat.fib_add_two (n := n+2), Nat.fib_add_two (n := n+1), Nat.fib_add_two (n := n)]; ring

theorem geometric_sequence_tendsto_partial_sums (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ k, a (k + 1) = r * a k) : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, a i) Filter.atTop (nhds (a 0 / (1 - r))) := by
  have ha : ∀ k, a k = a 0 * r ^ k := fun k => by
    induction k <;> simp [h, pow_succ, *] <;> ring
  exact Filter.Tendsto.congr (fun n => Finset.sum_congr rfl fun i _ => (ha i).symm) (geom_partial_sums_tendsto_general (a 0) r hr)

theorem recurrence_alternating_sign (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = - a n) (n : ℕ) : a n = (-1) ^ n * a 0 := by
  induction n <;> simp [*, pow_succ]

theorem recurrence_double_add_three (a : ℕ → ℤ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * a n + 3) (n : ℕ) : a n = 2 ^ (n + 2) - 3 := by
  induction n with
  | zero => norm_num [h0]
  | succ k ih => rw [h, ih]; ring

theorem tsum_succ_mul_half_pow : ∑' n : ℕ, ((n : ℝ) + 1) * ((1 : ℝ) / 2) ^ n = 4 := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1/2) (by norm_num)).add hasSum_geometric_two
  simp only [← add_one_mul] at h
  exact h.tsum_eq.trans (by norm_num)

theorem five_mul_sum_quad_products (n : ℕ) : 5 * ∑ i ∈ Finset.range n, (i + 1) * (i + 2) * (i + 3) * (i + 4) = n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem two_mul_fib_le_fib_add_two (n : ℕ) : 2 * Nat.fib n ≤ Nat.fib (n + 2) := by
  rw [Nat.fib_add_two, two_mul]
  exact Nat.add_le_add_left Nat.fib_le_fib_succ _

theorem geom_sum_third_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, ((1 : ℝ) / 3) ^ i = 3 / 2 * (1 - ((1 : ℝ) / 3) ^ n) := by
  rw [geom_sum_eq (by norm_num)]
  ring

theorem tendsto_partial_sums_half_pow_succ : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ (i + 1)) Filter.atTop (nhds 1) := by
  simpa [pow_succ'] using (hasSum_geometric_two.mul_left (1/2 : ℝ)).tendsto_sum_nat

theorem four_mul_sum_triple_products_range (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i : ℤ) * ((i : ℤ) + 1) * ((i : ℤ) + 2) = ((n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) + 1) * ((n : ℤ) + 2) := by
  induction n <;> simp_all [Finset.sum_range_succ, mul_add] <;> ring

end FiniteSums
