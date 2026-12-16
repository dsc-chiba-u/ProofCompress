import Mathlib

namespace Inequalities

theorem add_div_one_add_le_sum_div (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) / (1 + a + b) ≤ a / (1 + a) + b / (1 + b) := by
  have h1 : a / (1 + a + b) ≤ a / (1 + a) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg ha hb]
  have h2 : b / (1 + a + b) ≤ b / (1 + b) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg ha hb]
  calc (a + b) / (1 + a + b) = a / (1 + a + b) + b / (1 + a + b) := by rw [add_div]
    _ ≤ a / (1 + a) + b / (1 + b) := add_le_add h1 h2

theorem sq_div_two_le_sum_range_succ (n : ℕ) : (n : ℝ) ^ 2 / 2 ≤ ∑ i ∈ Finset.range n, ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [ih, (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem exp_one_mul_le_exp (x : ℝ) : Real.exp 1 * x ≤ Real.exp x := by
  have h := Real.add_one_le_exp (x - 1)
  rw [Real.exp_sub] at h
  have h1 : x ≤ Real.exp x / Real.exp 1 := by linarith
  rw [le_div_iff₀ (Real.exp_pos 1)] at h1
  linarith

theorem three_mul_pairwise_le_sq_sum (a b c : ℝ) : 3 * (a * b + b * c + c * a) ≤ (a + b + c) ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

lemma aux_two_pow_le_factorial_succ (m : ℕ) : 2 ^ m ≤ (m + 1).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : (m + 1 + 1).factorial = (m + 1 + 1) * (m + 1).factorial := Nat.factorial_succ (m + 1)
    rw [h, pow_succ]
    nlinarith [ih, Nat.zero_le m, Nat.zero_le (m + 1).factorial]

theorem two_pow_pred_le_factorial (n : ℕ) (hn : 1 ≤ n) : 2 ^ (n - 1) ≤ n.factorial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa using aux_two_pow_le_factorial_succ m

theorem abs_chebyshev_three_le_one (x : ℝ) (hx : |x| ≤ 1) : |4 * x ^ 3 - 3 * x| ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  rw [abs_le]
  have a : 0 ≤ (1 + x) * (1 - 2 * x) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have b : 0 ≤ (1 - x) * (1 + 2 * x) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  constructor
  · nlinarith [a]
  · nlinarith [b]

theorem choose_le_two_pow_self (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases h : k ≤ n
  · have hk : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have h2 : n.choose k ≤ ∑ i ∈ Finset.range (n + 1), n.choose i :=
      Finset.single_le_sum (f := fun i => n.choose i) (fun i _ => Nat.zero_le _) hk
    rw [Nat.sum_range_choose] at h2
    exact h2
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

theorem succ_sq_le_two_mul_sq (n : ℕ) (hn : 3 ≤ n) : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by
  have h : 3 * n ≤ n * n := Nat.mul_le_mul_right n hn
  nlinarith [h]

theorem sqrt_six_bounds : 12 / 5 < Real.sqrt 6 ∧ Real.sqrt 6 < 5 / 2 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)
  have h0 := Real.sqrt_nonneg 6
  constructor
  · by_contra hc
    push_neg at hc
    nlinarith [hc, h, h0]
  · by_contra hc
    push_neg at hc
    nlinarith [hc, h, h0]

theorem mul_sin_add_mul_cos_le_sqrt (a b x : ℝ) : a * Real.sin x + b * Real.cos x ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  have h := Real.sin_sq_add_cos_sq x
  have key : (a * Real.sin x + b * Real.cos x) ^ 2 + (a * Real.cos x - b * Real.sin x) ^ 2 = a ^ 2 + b ^ 2 := by
    calc (a * Real.sin x + b * Real.cos x) ^ 2 + (a * Real.cos x - b * Real.sin x) ^ 2
        = (a ^ 2 + b ^ 2) * (Real.sin x ^ 2 + Real.cos x ^ 2) := by ring
      _ = a ^ 2 + b ^ 2 := by rw [h, mul_one]
  have h2 : (a * Real.sin x + b * Real.cos x) ^ 2 ≤ a ^ 2 + b ^ 2 := by
    nlinarith [sq_nonneg (a * Real.cos x - b * Real.sin x)]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt h2)

theorem quarter_le_sin_pow_six_add_cos_pow_six (x : ℝ) : 1 / 4 ≤ Real.sin x ^ 6 + Real.cos x ^ 6 := by
  have h := Real.sin_sq_add_cos_sq x
  have e1 : Real.sin x ^ 6 = (Real.sin x ^ 2) ^ 3 := by ring
  have e2 : Real.cos x ^ 6 = (Real.cos x ^ 2) ^ 3 := by ring
  rw [e1, e2]
  generalize Real.sin x ^ 2 = s at *
  generalize Real.cos x ^ 2 = c at *
  have hc : c = 1 - s := by linarith
  subst hc
  nlinarith [sq_nonneg (s - 1/2)]

theorem sum_inv_succ_le_card (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ≤ (n : ℝ) := by
  calc ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ≤ ∑ i ∈ Finset.range n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have hi : (0:ℝ) ≤ i := Nat.cast_nonneg i
        rw [div_le_one (by positivity)]
        linarith
    _ = (n : ℝ) := by simp

theorem abs_mul_sub_mul_le (x y a b : ℝ) : |x * y - a * b| ≤ |x| * |y - b| + |b| * |x - a| := by
  have h : x * y - a * b = x * (y - b) + b * (x - a) := by ring
  rw [h]
  calc |x * (y - b) + b * (x - a)| ≤ |x * (y - b)| + |b * (x - a)| := abs_add_le _ _
    _ = |x| * |y - b| + |b| * |x - a| := by rw [abs_mul, abs_mul]

theorem two_mul_factorial_le_factorial_succ (n : ℕ) (hn : 1 ≤ n) : 2 * n.factorial ≤ (n + 1).factorial := by
  rw [Nat.factorial_succ]
  exact Nat.mul_le_mul_right _ (by omega)

theorem add_mul_inv_add_inv_ge_four (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 ≤ (a + b) * (1 / a + 1 / b) := by
  have h : (a + b) * (1 / a + 1 / b) = (a + b) ^ 2 / (a * b) := by
    field_simp
    ring
  rw [h, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a - b)]

theorem exp_neg_le_inv_one_add (x : ℝ) (hx : -1 < x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  have h := Real.add_one_le_exp x
  have hx' : 0 < 1 + x := by linarith
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hx' (by linarith)

theorem abs_sqrt_sub_sqrt_le_sqrt_abs_sub (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  apply Real.abs_le_sqrt
  have hx := Real.sq_sqrt ha
  have hy := Real.sq_sqrt hb
  have x0 := Real.sqrt_nonneg a
  have y0 := Real.sqrt_nonneg b
  rcases le_total (Real.sqrt a) (Real.sqrt b) with h | h
  · have hab : a ≤ b := by
      nlinarith [mul_nonneg (sub_nonneg.2 h) (add_nonneg x0 y0)]
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 h) x0]
  · have hab : b ≤ a := by
      nlinarith [mul_nonneg (sub_nonneg.2 h) (add_nonneg x0 y0)]
    rw [abs_of_nonneg (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 h) y0]

theorem pairwise_sum_le_third_of_sum_one (a b c : ℝ) (h : a + b + c = 1) : a * b + b * c + c * a ≤ 1 / 3 := by
  have h2 := three_mul_pairwise_le_sq_sum a b c
  rw [h] at h2
  linarith

theorem sq_lt_two_pow_of_five_le (n : ℕ) (hn : 5 ≤ n) : n ^ 2 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h := succ_sq_le_two_mul_sq n (by omega)
    rw [pow_succ (2:ℕ) n]
    linarith

theorem two_mul_sum_range_le_sq_nat (n : ℕ) : 2 * ∑ i ∈ Finset.range n, i ≤ n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem mul_exp_neg_le_exp_neg_one (x : ℝ) : x * Real.exp (-x) ≤ Real.exp (-1) := by
  have h := exp_one_mul_le_exp x
  have hF := Real.exp_pos (-x)
  have h1 : Real.exp 1 * x * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
    mul_le_mul_of_nonneg_right h hF.le
  have h2 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 : Real.exp (-1) = 1 / Real.exp 1 := by
    rw [Real.exp_neg]; simp
  rw [h3, le_div_iff₀ (Real.exp_pos 1)]
  nlinarith [h1, h2]

theorem sum_range_sq_le_cube_nat (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih, Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem sum_range_succ_le_sq_nat (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) ≤ n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih, Nat.zero_le n]

theorem min_le_avg_and_avg_le_max (a b : ℝ) : min a b ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ max a b := by
  constructor
  · rcases le_total a b with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  · rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith

theorem eight_le_prod_one_add_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 8 ≤ (1 + a / b) * (1 + b / c) * (1 + c / a) := by
  have h : (1 + a / b) * (1 + b / c) * (1 + c / a) = (a + b) * (b + c) * (c + a) / (a * b * c) := by
    field_simp <;> ring
  rw [h, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (c - a)), mul_nonneg hc.le (sq_nonneg (a - b))]

theorem two_pow_le_central_binom (n : ℕ) : 2 ^ n ≤ Nat.choose (2 * n) n := by
  rw [← Nat.centralBinom_eq_two_mul_choose]
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    have h2 := Nat.mul_le_mul_left (2 * (2 * n + 1)) ih
    have h3 : (n + 1) * 2 ^ (n + 1) ≤ (n + 1) * Nat.centralBinom (n + 1) := by
      rw [pow_succ]
      nlinarith [h, h2, Nat.zero_le (n * 2 ^ n)]
    exact Nat.le_of_mul_le_mul_left h3 (Nat.succ_pos n)

theorem sum_range_pow_le_pow_succ_nat (n k : ℕ) : ∑ i ∈ Finset.range n, i ^ k ≤ n ^ (k + 1) := by
  calc ∑ i ∈ Finset.range n, i ^ k ≤ ∑ i ∈ Finset.range n, n ^ k := by
        apply Finset.sum_le_sum
        intro i hi
        exact Nat.pow_le_pow_left (le_of_lt (Finset.mem_range.mp hi)) k
    _ = n ^ (k + 1) := by
        simp [pow_succ, mul_comm]

theorem two_mul_sub_le_sq_div (a b : ℝ) (hb : 0 < b) : 2 * a - b ≤ a ^ 2 / b := by
  rw [le_div_iff₀ hb]
  nlinarith [sq_nonneg (a - b)]

theorem mul_div_sq_add_sq_le_half (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a * b / (a ^ 2 + b ^ 2) ≤ 1 / 2 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (a - b)]

theorem two_mul_sum_le_sum_sq_add_three (a b c : ℝ) : 2 * (a + b + c) ≤ a ^ 2 + b ^ 2 + c ^ 2 + 3 := by
  nlinarith [sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg (c - 1)]

theorem fib_lt_two_pow (n : ℕ) : Nat.fib n < 2 ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp
    | 1, _ => simp
    | n + 2, ih =>
      have h1 := ih n (by omega)
      have h2 := ih (n + 1) (by omega)
      rw [Nat.fib_add_two]
      have e1 : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
      have e2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      rw [e1]
      rw [e2] at h2
      omega

theorem abs_sub_le_max_of_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |a - b| ≤ max a b := by
  rcases le_total a b with h | h
  · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have := le_max_right a b
    linarith
  · rw [abs_of_nonneg (by linarith)]
    have := le_max_left a b
    linarith

end Inequalities
