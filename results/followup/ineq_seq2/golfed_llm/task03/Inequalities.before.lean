import Mathlib

namespace Inequalities

theorem two_mul_le_sq_add_sq (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := two_mul_le_add_sq a b

theorem sqrt_mul_le_arith_mean (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a * b) ≤ (a + b) / 2 := by
  rw [Real.sqrt_le_iff]; constructor <;> nlinarith [sq_nonneg (a - b)]

theorem cauchy_schwarz_two_terms (a b c d : ℝ) : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a * d - b * c)]

theorem bernoulli_real_nat_pow (x : ℝ) (hx : -1 ≤ x) (n : ℕ) : 1 + (n : ℝ) * x ≤ (1 + x) ^ n := one_add_mul_le_pow (by linarith) n

theorem abs_add_three_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := abs_add_three a b c

theorem nat_lt_two_pow_self (n : ℕ) : n < 2 ^ n := by apply Nat.lt_two_pow_self

theorem nat_sq_le_two_pow (n : ℕ) (h : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith [Nat.mul_le_mul hk (le_refl k)]

theorem sum_inv_mul_succ_lt_one (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) < 1 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, (1:ℝ)/((i+1)*(i+2)) = 1 - 1/((m:ℝ)+1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp <;> ring
  rw [h n]
  linarith [show 0 < 1/((n:ℝ)+1) by positivity]

theorem sum_inv_sq_le_two_sub_inv (n : ℕ) (hn : 1 ≤ n) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have hkpos : (0:ℝ) < k := Nat.cast_pos.mpr hk
    have key : (1:ℝ)/((k:ℝ)+1)^2 ≤ 1/(k:ℝ) - 1/((k:ℝ)+1) := by
      have e : 1/(k:ℝ) - 1/((k:ℝ)+1) = 1/((k:ℝ)*((k:ℝ)+1)) := by
        field_simp <;> ring
      rw [e]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    linarith

theorem nesbitt_inequality (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 / 2 ≤ a / (b + c) + b / (a + c) + c / (a + b) := by
  rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (add_pos ha hb).le (sq_nonneg (a - b)), mul_nonneg (add_pos hb hc).le (sq_nonneg (b - c)), mul_nonneg (add_pos ha hc).le (sq_nonneg (a - c)), mul_pos ha hb, mul_pos hb hc, mul_pos ha hc]

theorem sq_mul_add_le_cube_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b + a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by
  nlinarith [sq_nonneg (a - b)]

theorem sq_add_three_le_three_mul_sum_sq (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b - 2 * c)]

theorem sum_pairwise_mul_le_sum_sq (a b c : ℝ) : a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

theorem two_le_add_inv_of_pos (a : ℝ) (ha : 0 < a) : 2 ≤ a + 1 / a := by
  have h := mul_one_div_cancel ha.ne'
  have ht := one_div_pos.2 ha
  nlinarith [sq_nonneg (a - 1), h, ht, ha, mul_pos ha ht]

theorem two_pow_le_factorial_succ (n : ℕ) : 2 ^ n ≤ (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ]
    nlinarith [Nat.zero_le (k * (k+1).factorial)]

theorem nat_sum_sq_le_cube (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i ^ 2 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [Nat.zero_le (k * k)]

theorem sq_add_self_add_one_pos (x : ℝ) : 0 < x ^ 2 + x + 1 := by nlinarith [sq_nonneg (x + 1)]

theorem one_sub_inv_le_log (x : ℝ) (hx : 0 < x) : 1 - 1 / x ≤ Real.log x := by simpa using Real.one_sub_inv_le_log_of_pos hx

theorem four_mul_le_sq_add (a b : ℝ) : 4 * a * b ≤ (a + b) ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem abs_mul_le_half_sum_sq (x y : ℝ) : |x * y| ≤ (x ^ 2 + y ^ 2) / 2 := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x + y), sq_nonneg (x - y)]

theorem div_one_add_self_lt_one (x : ℝ) (hx : 0 ≤ x) : x / (1 + x) < 1 := (div_lt_one (by linarith)).2 (by linarith)

theorem sum_range_cast_le_half_sq (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> nlinarith

theorem nat_two_mul_le_sq_add_one (n : ℕ) : 2 * n ≤ n ^ 2 + 1 := by nlinarith [sq_nonneg ((n:ℤ) - 1)]

theorem sum_geometric_half_lt_two (n : ℕ) : ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ i < 2 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, ((1:ℝ)/2) ^ i = 2 - 2 * ((1:ℝ)/2) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  linarith [h n, pow_pos (by norm_num : (0:ℝ) < 1/2) n]

theorem sqrt_sub_sqrt_le_sqrt_sub (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : Real.sqrt b - Real.sqrt a ≤ Real.sqrt (b - a) := by
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt (sub_nonneg.2 hab), Real.sq_sqrt (ha.trans hab), Real.sqrt_nonneg a, Real.sqrt_nonneg (b-a), Real.sqrt_nonneg b, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg (b-a))]

theorem sqrt_le_half_add_one (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ≤ (x + 1) / 2 := by nlinarith [sq_nonneg (Real.sqrt x - 1), Real.sq_sqrt hx]

theorem abs_lt_abs_add_one_of_abs_sub_lt_one (x y : ℝ) (h : |x - y| < 1) : |x| < |y| + 1 := by linarith [abs_sub_abs_le_abs_sub x y]

theorem rearrangement_two_terms (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : a * d + b * c ≤ a * c + b * d := by nlinarith

theorem sq_sum_le_card_mul_sum_sq (n : ℕ) (a : ℕ → ℝ) : (∑ i ∈ Finset.range n, a i) ^ 2 ≤ (n : ℝ) * ∑ i ∈ Finset.range n, (a i) ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1:ℝ)) a

theorem amgm_three_variables_cube (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c), mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg ha hc]

end Inequalities
