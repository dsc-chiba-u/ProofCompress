import Mathlib

namespace Inequalities

theorem sq_add_le_two_mul_sq_add_sq (a b : ℝ) : (a + b)^2 ≤ 2 * (a^2 + b^2) := by
  nlinarith [sq_nonneg (a - b)]

theorem amgm_scaled (a b k : ℝ) (hk : 0 ≤ k) :
    4 * a * b * k ≤ (a + b)^2 * k := by
  nlinarith [mul_nonneg hk (sq_nonneg (a - b))]

theorem sqrt_mul_le_arith_mean (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a * b) ≤ (a + b) / 2 := by
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [amgm_scaled a b 1 zero_le_one]⟩

theorem abs_add_three_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  have h1 := abs_add_le (a + b) c
  have h2 := abs_add_le a b
  linarith

theorem cauchy_schwarz_two_terms (a b c d : ℝ) : (a * c + b * d)^2 ≤ (a^2 + b^2) * (c^2 + d^2) := by
  nlinarith [sq_nonneg (a*d - b*c)]

theorem nat_sq_le_two_pow_of_four_le (n : ℕ) (h : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h2 : (2:ℕ)^(n+1) = 2 * 2^n := by ring
    rw [h2]
    have h1 : 4 * n ≤ n * n := Nat.mul_le_mul_right n hn
    nlinarith [ih, hn, h1]

theorem sum_range_le_of_step {α : Type*} [AddCommMonoid α] [Preorder α]
    [AddLeftMono α] {f b : ℕ → α} {m n : ℕ} (hmn : m ≤ n)
    (h : ∑ i ∈ Finset.range m, f i ≤ b m)
    (hs : ∀ i, m ≤ i → b i + f i ≤ b (i + 1)) :
    ∑ i ∈ Finset.range n, f i ≤ b n := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ i hi ih =>
    rw [Finset.sum_range_succ]
    calc
      _ ≤ b i + f i := by
        simpa only [add_comm (f i)] using add_le_add_right ih (f i)
      _ ≤ _ := hs i hi

theorem sum_inv_sq_le_two_sub_inv (n : ℕ) (hn : 1 ≤ n) : ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1)^2 ≤ 2 - 1 / (n : ℝ) := by
  refine sum_range_le_of_step (b := fun i => 2 - 1 / (i : ℝ)) hn (by norm_num) ?_
  intro i hi
  have hx : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
  push_cast
  field_simp (disch := positivity)
  nlinarith

theorem sqrt_le_sum_inv_sqrt (n : ℕ) : Real.sqrt (n : ℝ) ≤ ∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1) := by
  refine sum_range_le_of_step (α := ℝᵒᵈ)
    (f := fun i => (1 / Real.sqrt ((i : ℝ) + 1) : ℝ))
    (b := fun i => Real.sqrt (i : ℝ)) (Nat.zero_le n) (by simp; exact le_rfl) ?_
  intro i _
  change Real.sqrt ((i + 1 : ℕ) : ℝ) ≤
    Real.sqrt (i : ℝ) + 1 / Real.sqrt ((i : ℝ) + 1)
  push_cast
  have hp : 0 < (i : ℝ) + 1 := by positivity
  rw [add_div' _ _ _ (Real.sqrt_pos.2 hp).ne', le_div_iff₀ (Real.sqrt_pos.2 hp)]
  nlinarith [Real.sq_sqrt hp.le, Real.sq_sqrt (Nat.cast_nonneg i : (0 : ℝ) ≤ i),
    mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (show (i : ℝ) ≤ (i : ℝ) + 1 by linarith))
      (Real.sqrt_nonneg (i : ℝ))]

theorem two_pow_le_factorial_succ (n : ℕ) : 2^n ≤ (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ (k+1), pow_succ]
    calc 2^k * 2 ≤ (k+1).factorial * 2 := Nat.mul_le_mul_right 2 ih
      _ ≤ (k+1+1) * (k+1).factorial := by
        nlinarith [Nat.factorial_pos (k+1), Nat.zero_le (k * (k+1).factorial)]

theorem mul_add_le_add_cubes (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a * b * (a + b) ≤ a^3 + b^3 := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a-b))]

theorem ratio_tangent (t k d : ℝ) {b : ℝ} (hb : 0 < b) :
    (2 * k - d) * t - k ^ 2 * b ≤ t * ((t - d * b) / b) := by
  rw [← mul_div_assoc, le_div_iff₀ hb]
  nlinarith [sq_nonneg (t - k * b)]

theorem two_le_div_add_div (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 ≤ a / b + b / a := by
  apply le_of_mul_le_mul_left _ (add_pos ha hb)
  linear_combination ratio_tangent (a + b) 2 1 hb + ratio_tangent (a + b) 2 1 ha

theorem three_mul_pairwise_le_sq_sum (a b c : ℝ) : 3 * (a * b + b * c + c * a) ≤ (a + b + c)^2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem pairwise_prod_le_sum_sq (a b c : ℝ) : a * b + b * c + c * a ≤ a^2 + b^2 + c^2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem amgm_three_cubed (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 27 * (a * b * c) ≤ (a + b + c)^3 := by
  nlinarith [amgm_scaled a b (27 * c) (by positivity),
    amgm_scaled (a + b) (2 * c) (4 * (a + b) + c) (by positivity)]

theorem nesbitt_inequality (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 / 2 ≤ a / (b + c) + b / (a + c) + c / (a + b) := by
  apply le_of_mul_le_mul_left _ (add_pos (add_pos ha hb) hc)
  linear_combination ratio_tangent (a + b + c) (3 / 2) 1 (add_pos hb hc) +
    ratio_tangent (a + b + c) (3 / 2) 1 (add_pos ha hc) +
    ratio_tangent (a + b + c) (3 / 2) 1 (add_pos ha hb)

theorem four_div_add_le_inv_add_inv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 / (a + b) ≤ 1 / a + 1 / b := by
  let k : ℝ := 2 / (a + b)
  have h := add_le_add (ratio_tangent 1 k 0 ha) (ratio_tangent 1 k 0 hb)
  simp only [zero_mul, sub_zero, one_mul] at h
  convert h using 1
  dsimp [k]
  field_simp [ne_of_gt (add_pos ha hb)] <;> ring

theorem four_mul_le_sq_add (a b : ℝ) : 4 * a * b ≤ (a + b)^2 := by
  nlinarith [sq_nonneg (a - b)]

theorem factorial_le_pow_self (n : ℕ) : n.factorial ≤ n^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc (n+1).factorial = (n+1) * n.factorial := Nat.factorial_succ n
      _ ≤ (n+1) * n^n := Nat.mul_le_mul_left _ ih
      _ ≤ (n+1) * (n+1)^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) n)
      _ = (n+1)^(n+1) := (pow_succ' (n+1) n).symm

theorem sum_range_sq_le_cube (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i^2 ≤ n^3 := by
  simpa [Finset.sum_range_succ'] using
    (sum_range_le_of_step (f := fun i => (i + 1)^2) (b := fun i => i^3)
      (Nat.zero_le n) (by simp)
      (by intro i _; nlinarith [Nat.zero_le i, Nat.zero_le (i^2)]))

theorem quadratic_pos_of_discriminant_neg (x : ℝ) : 0 < x^2 - x + 1 := by
  nlinarith [sq_nonneg (x - 1/2)]

theorem two_le_add_inv (x : ℝ) (hx : 0 < x) : 2 ≤ x + 1 / x := by
  linear_combination ratio_tangent 1 1 0 hx

theorem sqrt_add_le_add_sqrt (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  have h3 := Real.sqrt_nonneg a
  have h4 := Real.sqrt_nonneg b
  constructor
  · linarith
  · nlinarith [mul_nonneg h3 h4]

theorem midpoint_between_of_le (a b : ℝ) (h : a ≤ b) : a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b := by
  constructor <;> linarith

theorem geometric_half_sum_lt_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ)^i < 2 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, (1 / 2 : ℝ)^i = 2 - 2 * (1/2 : ℝ)^m := by
    intro m
    induction m with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h n]
  have : (0:ℝ) < (1/2 : ℝ)^n := by positivity
  linarith

theorem rearrangement_two_terms (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : a * d + b * c ≤ a * c + b * d := by
  nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hcd)]

theorem nat_four_mul_le_sq_add (a b : ℕ) : 4 * a * b ≤ (a + b)^2 := by
  zify
  nlinarith [sq_nonneg ((a:ℤ) - (b:ℤ))]

theorem div_one_add_mono (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : x / (1 + x) ≤ y / (1 + y) := by
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 + y := by linarith
  have h : y / (1 + y) - x / (1 + x) = (y - x) / ((1 + x) * (1 + y)) := by
    field_simp
    ring
  have h3 : 0 ≤ (y - x) / ((1 + x) * (1 + y)) := by
    apply div_nonneg
    · linarith
    · positivity
  linarith

theorem sum_inv_mul_succ_lt_one (n : ℕ) : ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) < 1 := by
  refine lt_of_le_of_lt
    (sum_range_le_of_step (b := fun i => 1 - 1 / ((i : ℝ) + 1))
      (Nat.zero_le n) (by simp) ?_) ?_
  · intro i _
    push_cast
    rw [add_assoc, one_add_one_eq_two]
    apply le_of_eq
    field_simp (disch := positivity)
    ring
  · exact sub_lt_self _ (by positivity)

theorem abs_sub_abs_le_abs_add (x y : ℝ) : |x| - |y| ≤ |x + y| := by
  rcases abs_cases x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases abs_cases y with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
  rcases abs_cases (x + y) with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
  linarith

theorem sq_add_sq_sq_le_two_mul_fourth_add (a b : ℝ) : (a^2 + b^2)^2 ≤ 2 * (a^4 + b^4) := by
  nlinarith [sq_nonneg (a^2 - b^2)]

theorem mul_add_add_le_sq_add_sq_add_one (a b : ℝ) : a * b + a + b ≤ a^2 + b^2 + 1 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - 1), sq_nonneg (b - 1)]

end Inequalities
