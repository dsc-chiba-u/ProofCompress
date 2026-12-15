import Mathlib

namespace Inequalities

theorem two_mul_le_sq_add_sq (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem sqrt_mul_le_arith_mean (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a * b) ≤ (a + b) / 2 := by
  rw [Real.sqrt_le_iff]
  constructor
  · linarith
  · nlinarith [sq_nonneg (a - b)]

theorem cauchy_schwarz_two_terms (a b c d : ℝ) : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a * d - b * c)]

theorem bernoulli_real_nat_pow (x : ℝ) (hx : -1 ≤ x) (n : ℕ) : 1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 0 ≤ 1 + x := by linarith
    have h2 := mul_le_mul_of_nonneg_right ih h
    have h3 : 0 ≤ (n : ℝ) * x ^ 2 := by positivity
    rw [pow_succ]
    push_cast
    nlinarith [h2, h3]

theorem abs_add_three_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  calc |a + b + c| ≤ |a + b| + |c| := abs_add_le _ _
    _ ≤ |a| + |b| + |c| := by
      have := abs_add_le a b
      linarith

theorem nat_lt_two_pow_self (n : ℕ) : n < 2 ^ n := by
  exact Nat.lt_two_pow_self

theorem nat_sq_le_two_pow (n : ℕ) (h : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ (2 : ℕ) n]
    nlinarith [ih, hn, Nat.mul_le_mul_right n hn]

theorem sum_inv_mul_succ_lt_one (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) < 1 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, (1:ℝ)/(((i:ℝ)+1)*((i:ℝ)+2)) = 1 - 1/((m:ℝ)+1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  rw [h n]
  have : 0 < 1/((n:ℝ)+1) := by positivity
  linarith

theorem sum_inv_sq_le_two_sub_inv (n : ℕ) (hn : 1 ≤ n) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Finset.sum_range_one]
  | succ n hn ih =>
    rw [Finset.sum_range_succ]
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0:ℝ) < n := by linarith
    have key : 1/((n:ℝ)+1)^2 ≤ 1/(n:ℝ) - 1/((n:ℝ)+1) := by
      rw [div_sub_div _ _ hpos.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast
    linarith

theorem nesbitt_inequality (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 / 2 ≤ a / (b + c) + b / (a + c) + c / (a + b) := by
  have h1 : 0 < b + c := by linarith
  have h2 : 0 < a + c := by linarith
  have h3 : 0 < a + b := by linarith
  rw [div_add_div _ _ h1.ne' h2.ne', div_add_div _ _ (by positivity) h3.ne', div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [mul_nonneg h3.le (sq_nonneg (a - b)), mul_nonneg h1.le (sq_nonneg (b - c)), mul_nonneg h2.le (sq_nonneg (a - c)), mul_pos ha hb, mul_pos hb hc, mul_pos ha hc]

theorem sq_mul_add_le_cube_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b + a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

theorem sq_add_three_le_three_mul_sum_sq (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

theorem sum_pairwise_mul_le_sum_sq (a b c : ℝ) : a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

theorem two_le_add_inv_of_pos (a : ℝ) (ha : 0 < a) : 2 ≤ a + 1 / a := by
  have h : 0 < a := ha
  have h1 : 2 ≤ a + 1 / a ↔ 2 * a ≤ a * a + 1 := by
    rw [← sub_nonneg, ← sub_nonneg (a := a * a + 1)]
    constructor
    · intro hh
      have : a + 1 / a - 2 = (a * a + 1 - 2 * a) / a := by
        field_simp
      rw [this] at hh
      have := mul_nonneg hh h.le
      rw [div_mul_cancel₀ _ h.ne'] at this
      linarith
    · intro hh
      have : a + 1 / a - 2 = (a * a + 1 - 2 * a) / a := by
        field_simp
      rw [this]
      apply div_nonneg _ h.le
      linarith
  rw [h1]
  nlinarith [sq_nonneg (a - 1)]

theorem two_pow_le_factorial_succ (n : ℕ) : 2 ^ n ≤ (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.factorial_succ (n+1)]
    have := Nat.mul_le_mul ih (show 2 ≤ n + 1 + 1 by omega)
    nlinarith [this]

theorem nat_sum_sq_le_cube (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i ^ 2 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : 0 ≤ n ^ 2 := Nat.zero_le _
    have h2 : 0 ≤ n := Nat.zero_le _
    nlinarith [ih, h1, h2]

theorem sq_add_self_add_one_pos (x : ℝ) : 0 < x ^ 2 + x + 1 := by
  nlinarith [sq_nonneg (x + 1/2)]

theorem one_sub_inv_le_log (x : ℝ) (hx : 0 < x) : 1 - 1 / x ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.2 hx)
  rw [Real.log_inv] at h
  rw [one_div]
  linarith

theorem four_mul_le_sq_add (a b : ℝ) : 4 * a * b ≤ (a + b) ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem abs_mul_le_half_sum_sq (x y : ℝ) : |x * y| ≤ (x ^ 2 + y ^ 2) / 2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]

theorem div_one_add_self_lt_one (x : ℝ) (hx : 0 ≤ x) : x / (1 + x) < 1 := by
  have h : 0 < 1 + x := by linarith
  rw [div_lt_one h]
  linarith

theorem sum_range_cast_le_half_sq (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, (i : ℝ) ≤ (m : ℝ) ^ 2 / 2 - (m : ℝ) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      push_cast
      nlinarith [ih]
  have h1 := h n
  have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem nat_two_mul_le_sq_add_one (n : ℕ) : 2 * n ≤ n ^ 2 + 1 := by
  rcases n with _ | k
  · simp
  · nlinarith [Nat.zero_le (k ^ 2)]

theorem sum_geometric_half_lt_two (n : ℕ) : ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ i < 2 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, ((1 : ℝ) / 2) ^ i = 2 - 2 * ((1 : ℝ) / 2) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h n]
  have : (0 : ℝ) < ((1 : ℝ) / 2) ^ n := by positivity
  linarith

theorem sqrt_sub_sqrt_le_sqrt_sub (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : Real.sqrt b - Real.sqrt a ≤ Real.sqrt (b - a) := by
  have hb : 0 ≤ b - a := by linarith
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  have h3 := Real.sqrt_nonneg a
  have h4 := Real.sqrt_nonneg (b - a)
  have : Real.sqrt b ≤ Real.sqrt a + Real.sqrt (b - a) := by
    rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith [mul_nonneg h3 h4]
  linarith

theorem sqrt_le_half_add_one (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ≤ (x + 1) / 2 := by
  have h := Real.sq_sqrt hx
  nlinarith [sq_nonneg (Real.sqrt x - 1), Real.sqrt_nonneg x]

theorem abs_lt_abs_add_one_of_abs_sub_lt_one (x y : ℝ) (h : |x - y| < 1) : |x| < |y| + 1 := by
  have := abs_sub_abs_le_abs_sub x y
  linarith

theorem rearrangement_two_terms (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : a * d + b * c ≤ a * c + b * d := by
  nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hcd)]

theorem sq_sum_le_card_mul_sum_sq (n : ℕ) (a : ℕ → ℝ) : (∑ i ∈ Finset.range n, a i) ^ 2 ≤ (n : ℝ) * ∑ i ∈ Finset.range n, (a i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1:ℝ)) a
  simpa using h

theorem amgm_three_variables_cube (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  have hs : 0 ≤ a + b + c := by linarith
  nlinarith [mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (a - c)), mul_nonneg hc (sq_nonneg (a - b)), mul_nonneg hs (sq_nonneg (a - b)), mul_nonneg hs (sq_nonneg (b - c)), mul_nonneg hs (sq_nonneg (a - c))]

end Inequalities
