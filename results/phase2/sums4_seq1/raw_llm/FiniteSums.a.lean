import Mathlib

namespace FiniteSums

theorem strictMono_of_arithmetic_pos_diff (a : ℕ → ℝ) (d : ℝ) (hd : 0 < d) (h : ∀ k, a (k + 1) = a k + d) : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [h k]
  linarith

theorem two_mul_sum_fib_three_mul_add_one (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), Nat.fib (3 * i) + 1 = Nat.fib (3 * n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have e1 : 3 * (n + 1) = 3 * n + 3 := by ring
    rw [e1]
    have h1 : Nat.fib (3 * n + 3 + 2) = Nat.fib (3 * n + 3) + Nat.fib (3 * n + 4) := Nat.fib_add_two
    have h2 : Nat.fib (3 * n + 4) = Nat.fib (3 * n + 2) + Nat.fib (3 * n + 3) := Nat.fib_add_two
    omega

theorem geometric_sequence_tendsto_partial_sums (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ k, a (k + 1) = r * a k) : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, a i) Filter.atTop (nhds (a 0 / (1 - r))) := by
  have ha : ∀ k, a k = a 0 * r ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [h k, ih]; ring
  have hs := (hasSum_geometric_of_abs_lt_one hr).mul_left (a 0)
  have ht := hs.tendsto_sum_nat
  have e : (fun n : ℕ => ∑ i ∈ Finset.range n, a i) = fun n : ℕ => ∑ i ∈ Finset.range n, a 0 * r ^ i := by
    funext n
    exact Finset.sum_congr rfl (fun i _ => ha i)
  rw [e, div_eq_mul_inv]
  exact ht

theorem two_mul_fib_le_fib_add_two (n : ℕ) : 2 * Nat.fib n ≤ Nat.fib (n + 2) := by
  have h1 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have h2 : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_mono (Nat.le_succ n)
  omega

theorem recurrence_double_root_closed_form (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 2) (h : ∀ n, a (n + 2) = 4 * a (n + 1) - 4 * a n) (n : ℕ) : a n = (n : ℝ) * 2 ^ n := by
  have key : ∀ n : ℕ, a n = (n : ℝ) * 2 ^ n ∧ a (n + 1) = ((n + 1 : ℕ) : ℝ) * 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [h0]
      · rw [h1]; norm_num
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [h n, ih.1, ih.2]
      push_cast
      ring
  exact (key n).1

theorem strictAnti_of_geometric_lt_one (a : ℕ → ℝ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (h0 : 0 < a 0) (h : ∀ k, a (k + 1) = r * a k) : StrictAnti a := by
  have hpos : ∀ k, 0 < a k := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih => rw [h k]; exact mul_pos hr0 ih
  apply strictAnti_nat_of_succ_lt
  intro k
  rw [h k]
  have := hpos k
  nlinarith

theorem tsum_geom_shift (r : ℝ) (k : ℕ) (h : |r| < 1) :
    ∑' n : ℕ, r ^ (n + k) = (1 - r)⁻¹ * r ^ k := by
  simp [pow_add, tsum_mul_right, tsum_geometric_of_abs_lt_one h]

theorem tsum_half_pow_succ_eq_one : ∑' n : ℕ, ((1 : ℝ) / 2) ^ (n + 1) = 1 := by
  rw [tsum_geom_shift _ 1 (by norm_num [abs_lt])]; norm_num

theorem tendsto_partial_sums_half_pow_succ : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ (i + 1)) Filter.atTop (nhds 1) := by
  have e : (fun n : ℕ => ((1 : ℝ) / 2) ^ (n + 1)) = fun n : ℕ => ((1 : ℝ) / 2) ^ n * (1 / 2) := by
    funext n
    rw [pow_succ]
  have hs : Summable (fun n : ℕ => ((1 : ℝ) / 2) ^ (n + 1)) := by
    rw [e]
    exact summable_geometric_two.mul_right (1 / 2)
  have ht := hs.hasSum.tendsto_sum_nat
  rw [tsum_half_pow_succ_eq_one] at ht
  exact ht

theorem geometric_sequence_add_index (a : ℕ → ℝ) (r : ℝ) (h : ∀ k, a (k + 1) = r * a k) (m k : ℕ) : a (m + k) = a m * r ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, h (m + k), ih]
    ring

theorem tendsto_partial_sums_geometric (r : ℝ) (hr : |r| < 1) : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, r ^ i) Filter.atTop (nhds (1 / (1 - r))) := by
  have ht := (hasSum_geometric_of_abs_lt_one hr).tendsto_sum_nat
  rw [one_div]
  exact ht

theorem geom_sum_third_closed_form (n : ℕ) : ∑ i ∈ Finset.range n, ((1 : ℝ) / 3) ^ i = 3 / 2 * (1 - ((1 : ℝ) / 3) ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem recurrence_squaring_double_exponential (a : ℕ → ℕ) (h0 : a 0 = 2) (h : ∀ n, a (n + 1) = a n ^ 2) (n : ℕ) : a n = 2 ^ (2 ^ n) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih, ← pow_mul, pow_succ 2 n]

theorem term_eq_of_partial_sums_sq (a : ℕ → ℕ) (h : ∀ n, ∑ i ∈ Finset.range n, a i = n ^ 2) (n : ℕ) : a n = 2 * n + 1 := by
  have h1 := h (n + 1)
  rw [Finset.sum_range_succ, h n] at h1
  have h2 : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  omega

theorem tsum_succ_mul_half_pow : ∑' n : ℕ, ((n : ℝ) + 1) * ((1 : ℝ) / 2) ^ n = 4 := by
  have hr : ‖(1/2:ℝ)‖ < 1 := by norm_num
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have h2 := hasSum_geometric_two
  have e : (fun n : ℕ => ((n : ℝ) + 1) * ((1 : ℝ) / 2) ^ n) = fun n : ℕ => (n : ℝ) * ((1 : ℝ) / 2) ^ n + ((1 : ℝ) / 2) ^ n := by
    funext n
    ring
  rw [e]
  refine (h1.add h2).tsum_eq.trans ?_
  norm_num

theorem recurrence_alternating_sign (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = - a n) (n : ℕ) : a n = (-1) ^ n * a 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n, ih, pow_succ]
    ring

theorem fib_rec_general {R : Type*} [CommSemiring R] (a : ℕ → R) (h : ∀ n, a (n + 2) = a (n + 1) + a n) (n : ℕ) : a (n + 1) = a 1 * (Nat.fib (n + 1) : R) + a 0 * (Nat.fib n : R) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | m
    · simp
    · have h2 := h 0
      simp at h2
      simp [h2, Nat.fib_two]
    · have e1 := ih m (by omega)
      have e2 := ih (m + 1) (by omega)
      have f1 : Nat.fib (m + 2 + 1) = Nat.fib (m + 1) + Nat.fib (m + 1 + 1) := Nat.fib_add_two
      have f2 : Nat.fib (m + 1 + 1) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
      show a (m + 1 + 2) = a 1 * (Nat.fib (m + 2 + 1) : R) + a 0 * (Nat.fib (m + 2) : R)
      rw [h (m + 1), e2, e1, f1, f2]
      push_cast
      ring

theorem fib_add_four_nat_eq (n : ℕ) : Nat.fib (n + 4) = 3 * Nat.fib (n + 1) + 2 * Nat.fib n := by
  have h : Nat.fib (n + 1 + 3) = Nat.fib (1 + 3) * Nat.fib (n + 1) + Nat.fib (0 + 3) * Nat.fib n :=
    fib_rec_general (fun k => Nat.fib (k + 3))
      (fun m => by
        have e : Nat.fib (m + 3 + 2) = Nat.fib (m + 3) + Nat.fib (m + 3 + 1) := Nat.fib_add_two
        show Nat.fib (m + 3 + 2) = Nat.fib (m + 3 + 1) + Nat.fib (m + 3)
        omega) n
  rw [show Nat.fib (1 + 3) = 3 by rfl, show Nat.fib (0 + 3) = 2 by rfl] at h
  exact h

theorem three_mul_sum_odd_squares (n : ℕ) : 3 * ∑ i ∈ Finset.range n, (2 * (i : ℤ) + 1) ^ 2 = n * (4 * (n : ℤ) ^ 2 - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem recurrence_lucas_closed_form (a : ℕ → ℕ) (h0 : a 0 = 2) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = a (n + 1) + a n) (n : ℕ) : (a n : ℤ) = 2 * (Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ) := by
  cases n with
  | zero => simp [h0]
  | succ m =>
    have h' : ∀ k, (a (k + 2) : ℤ) = (a (k + 1) : ℤ) + (a k : ℤ) := fun k => by exact_mod_cast h k
    have g := fib_rec_general (fun k => (a k : ℤ)) h' m
    simp only [h0, h1] at g
    have f : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
    show (a (m + 1) : ℤ) = 2 * (Nat.fib (m + 2) : ℤ) - (Nat.fib (m + 1) : ℤ)
    rw [g, f]
    push_cast
    ring

theorem recurrence_cube_increments (a : ℕ → ℤ) (h : ∀ n, a (n + 1) = a n + 3 * (n : ℤ) ^ 2 + 3 * (n : ℤ) + 1) (n : ℕ) : a n = a 0 + (n : ℤ) ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n, ih]
    push_cast
    ring

theorem tsum_neg_half_pow : ∑' n : ℕ, ((-1 : ℝ) / 2) ^ n = 2 / 3 := by
  convert tsum_geom_shift (-1/2) 0 (by norm_num [abs_lt]) using 1 <;> norm_num

theorem recurrence_geometric_closed_form (a : ℕ → ℝ) (r : ℝ) (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) : a n = a 0 * r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n, ih, pow_succ]
    ring

theorem recurrence_triangular_closed_form (a : ℕ → ℕ) (h : ∀ n, a (n + 1) = a n + (n + 1)) (n : ℕ) : 2 * a n = 2 * a 0 + n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n]
    have : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    rw [this]
    omega

theorem sum_choose_mul_two_pow (n : ℕ) : ∑ i ∈ Finset.range (n + 1), n.choose i * 2 ^ i = 3 ^ n := by
  calc ∑ i ∈ Finset.range (n + 1), n.choose i * 2 ^ i
      = ∑ i ∈ Finset.range (n + 1), (2:ℕ) ^ i * 1 ^ (n - i) * (n.choose i : ℕ) :=
        Finset.sum_congr rfl (fun i _ => by simp [mul_comm])
    _ = (2 + 1) ^ n := (add_pow (2:ℕ) 1 n).symm
    _ = 3 ^ n := by norm_num

theorem recurrence_double_add_three (a : ℕ → ℤ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * a n + 3) (n : ℕ) : a n = 2 ^ (n + 2) - 3 := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h n, ih]
    ring

theorem sum_ite_even_count (n : ℕ) : ∑ i ∈ Finset.range n, (if Even i then (1 : ℕ) else 0) = (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases he : Even n
    · rw [if_pos he]
      obtain ⟨k, hk⟩ := he
      omega
    · rw [if_neg he]
      have ho : Odd n := Nat.not_even_iff_odd.mp he
      obtain ⟨k, hk⟩ := ho
      omega

theorem fib_add_six_eq (n : ℕ) : Nat.fib (n + 6) = 4 * Nat.fib (n + 3) + Nat.fib n := by
  have h2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have h3 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have h4 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
  have h5 : Nat.fib (n + 5) = Nat.fib (n + 3) + Nat.fib (n + 4) := Nat.fib_add_two
  have h6 : Nat.fib (n + 6) = Nat.fib (n + 4) + Nat.fib (n + 5) := Nat.fib_add_two
  omega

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

theorem four_mul_sum_triple_products_range (n : ℕ) : 4 * ∑ i ∈ Finset.range n, (i : ℤ) * ((i : ℤ) + 1) * ((i : ℤ) + 2) = ((n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) + 1) * ((n : ℤ) + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem sum_range_two_mul_div_two_add (n : ℕ) : ∑ i ∈ Finset.range (2 * n), i / 2 + n = n * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : 2 * n / 2 = n := by omega
    have h2 : (2 * n + 1) / 2 = n := by omega
    rw [h1, h2]
    have h3 : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by ring
    rw [h3]
    omega

theorem five_mul_sum_quad_products (n : ℕ) : 5 * ∑ i ∈ Finset.range n, (i + 1) * (i + 2) * (i + 3) * (i + 4) = n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem recurrence_fibonacci_general_initial (a : ℕ → ℕ) (h : ∀ n, a (n + 2) = a (n + 1) + a n) (n : ℕ) : a (n + 1) = a 1 * Nat.fib (n + 1) + a 0 * Nat.fib n := by
  simpa using fib_rec_general a h n

theorem recurrence_roots_one_two (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 3 * a (n + 1) - 2 * a n) (n : ℕ) : a n = 2 ^ n - 1 := by
  have key : ∀ n : ℕ, a n = 2 ^ n - 1 ∧ a (n + 1) = 2 ^ (n + 1) - 1 := by
    intro n
    induction n with
    | zero =>
      constructor
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [h n, ih.1, ih.2]
      ring
  exact (key n).1

end FiniteSums
