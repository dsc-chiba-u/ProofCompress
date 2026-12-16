import Mathlib

namespace Inequalities

theorem two_mul_le_sq_add_sq (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := two_mul_le_add_sq a b

theorem cauchy_schwarz_two_pairs (a b c d : ℝ) : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a * d - b * c)]

theorem sq_sum_three_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

theorem nesbitt_inequality (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 / 2 ≤ a / (b + c) + b / (c + a) + c / (a + b) := by
  rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (add_pos ha hb).le (sq_nonneg (a - b)), mul_nonneg (add_pos hb hc).le (sq_nonneg (b - c)), mul_nonneg (add_pos hc ha).le (sq_nonneg (c - a))]

theorem cube_sum_ge_mixed (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b + a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by
  nlinarith [sq_nonneg (a - b)]

theorem sq_lt_two_pow_of_five_le (n : ℕ) (h : 5 ≤ n) : n ^ 2 < 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2]
    nlinarith [hn, ih, Nat.mul_le_mul_right n hn]

theorem two_pow_pred_le_factorial (n : ℕ) : 2 ^ (n - 1) ≤ n.factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simp
    · rw [Nat.factorial_succ, Nat.add_sub_cancel, pow_succ]
      rw [Nat.add_sub_cancel] at ih
      exact (Nat.mul_le_mul ih (by omega : 2 ≤ k + 1 + 1)).trans_eq (Nat.mul_comm _ _)

theorem sum_range_succ_le_sq (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i ≤ n ^ 2 + n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith

theorem sqrt_le_sum_inv_sqrt (n : ℕ) : Real.sqrt (n : ℝ) ≤ ∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 := Real.sq_sqrt (show (0:ℝ) ≤ k+1 by positivity)
    have h2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k)
    have h3 : Real.sqrt (k:ℝ) ≤ Real.sqrt ((k:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
    have key : Real.sqrt ((k:ℝ)+1) ≤ Real.sqrt (k:ℝ) + 1 / Real.sqrt ((k:ℝ)+1) := by
      rw [show Real.sqrt (k:ℝ) + 1 / Real.sqrt ((k:ℝ)+1)
          = (Real.sqrt (k:ℝ) * Real.sqrt ((k:ℝ)+1) + 1) / Real.sqrt ((k:ℝ)+1) by
            field_simp, le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      nlinarith [Real.sqrt_nonneg (k:ℝ)]
    push_cast
    linarith

theorem sq_avg_le_avg_sq (a b : ℝ) : ((a + b) / 2) ^ 2 ≤ (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem convex_combination_sq_le (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t * a + (1 - t) * b) ^ 2 ≤ t * a ^ 2 + (1 - t) * b ^ 2 := by
  nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (a - b))]

theorem four_mul_le_sq_add_nat (a b : ℕ) : 4 * a * b ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg ((a:ℤ) - b)]

theorem two_pow_le_factorial_succ (n : ℕ) : 2 ^ n ≤ (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.factorial_succ]
    nlinarith [Nat.zero_le (k * (k+1).factorial)]

theorem am_gm_three_cube (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (a-c), ha, hb, hc]

theorem rearrangement_two_terms (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : a * d + b * c ≤ a * c + b * d := by nlinarith

theorem sum_inv_mul_succ_lt_one (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) < 1 := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = 1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  rw [h n]
  linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]

theorem min_le_avg_le_max (a b : ℝ) : min a b ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ max a b := ⟨by linarith [min_le_left a b, min_le_right a b], by linarith [le_max_left a b, le_max_right a b]⟩

theorem card_le_sum_succ (n : ℕ) : n ≤ ∑ i ∈ Finset.range n, (i + 1) := by
  induction n <;> simp [Finset.sum_range_succ] <;> omega

theorem sqrt_add_le_sqrt_add_sqrt (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

theorem four_div_add_le_inv_add_inv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 / (a + b) ≤ 1 / a + 1 / b := by
  rw [div_add_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (a - b)]

theorem sum_cubes_ge_three_mul (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 3 * (a * b * c) ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  have h : 0 ≤ (a+b+c) * ((a-b)^2+(b-c)^2+(c-a)^2) := by positivity
  nlinarith

theorem sum_cube_le_pow_four_nat (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 3 ≤ n ^ 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [Nat.zero_le (n^3), Nat.zero_le (n^2)]

theorem add_pow_succ_le_two_pow_mul_add_pow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : (a + b) ^ (n + 1) ≤ 2 ^ n * (a ^ (n + 1) + b ^ (n + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : 0 ≤ (a^(k+1)-b^(k+1))*(a-b) := by
      rcases le_total a b with h|h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (pow_le_pow_left₀ ha h _)) (sub_nonpos.2 h)
      · exact mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hb h _)) (sub_nonneg.2 h)
    simp only [pow_succ] at *
    nlinarith [mul_le_mul_of_nonneg_right ih (add_nonneg ha hb), mul_nonneg (pow_nonneg (zero_le_two (α := ℝ)) k) h]

theorem abs_max_sub_max_le (a b c d : ℝ) : |max a b - max c d| ≤ max |a - c| |b - d| := abs_max_sub_max_le_max a b c d

theorem eight_mul_prod_le_prod_add (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 8 * (a * b * c) ≤ (a + b) * (b + c) * (c + a) := by
  nlinarith [sq_nonneg (b-c), sq_nonneg (c-a), sq_nonneg (a-b)]

theorem mixed_fourth_le_sum_fourth (a b : ℝ) : a ^ 3 * b + a * b ^ 3 ≤ a ^ 4 + b ^ 4 := by
  nlinarith [sq_nonneg (a^2-b^2), sq_nonneg (a^2-a*b), sq_nonneg (a*b-b^2)]

theorem avg_le_sqrt_avg_sq (a b : ℝ) : (a + b) / 2 ≤ Real.sqrt ((a ^ 2 + b ^ 2) / 2) := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (a - b)]

theorem inv_two_sqrt_succ_le_sqrt_sub_sqrt (x : ℝ) (hx : 0 ≤ x) : 1 / (2 * Real.sqrt (x + 1)) ≤ Real.sqrt (x + 1) - Real.sqrt x := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [x.sq_sqrt hx, (x + 1).sq_sqrt (by linarith), sq_nonneg (√(x + 1) - √x)]

theorem abs_sqrt_sub_sqrt_le_sqrt_abs_sub (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  apply Real.abs_le_sqrt
  have hx := Real.sq_sqrt ha
  have hy := Real.sq_sqrt hb
  rcases le_total a b with h | h <;> nlinarith [Real.sqrt_le_sqrt h, le_abs_self (a - b), neg_abs_le (a - b), Real.sqrt_nonneg a, Real.sqrt_nonneg b]

theorem exp_le_inv_one_sub (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (by linarith)]
  have h2 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith [Real.add_one_le_exp (-x), Real.exp_pos x, h2]

theorem one_sub_sum_le_prod_one_sub (a : ℕ → ℝ) (h : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (n : ℕ) : 1 - ∑ i ∈ Finset.range n, a i ≤ ∏ i ∈ Finset.range n, (1 - a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (sub_nonneg.2 (h n).2), mul_nonneg (Finset.sum_nonneg (s := Finset.range n) fun i _ => (h i).1) (h n).1]

theorem one_sub_pow_le_inv_one_add_mul (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : (1 - x) ^ n ≤ 1 / (1 + (n : ℝ) * x) := by
  rw [le_div_iff₀ (by positivity)]
  calc (1-x)^n * (1+(n:ℝ)*x) ≤ (1-x)^n * (1+x)^n :=
        mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith) n) (pow_nonneg (by linarith) n)
    _ ≤ 1 := by rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)

theorem add_inv_le_neg_two (x : ℝ) (hx : x < 0) : x + 1 / x ≤ -2 := by
  have := hx.ne
  linarith [div_nonpos_of_nonneg_of_nonpos (sq_nonneg (x+1)) hx.le, show x+1/x+2 = (x+1)^2/x by field_simp <;> ring]

theorem two_le_abs_add_inv (x : ℝ) (hx : x ≠ 0) : 2 ≤ |x + 1 / x| := by
  have h1 : x * (1 / x) = 1 := by field_simp
  rcases lt_or_gt_of_ne hx with h | h
  · have := mul_nonneg (neg_nonneg.mpr (one_div_neg.mpr h).le) (sq_nonneg (x + 1))
    have : (-(1 / x)) * (x + 1) ^ 2 = -(x + 1 / x) - 2 := by
      linear_combination (-(x + 2)) * h1
    exact le_trans (by linarith) (neg_le_abs _)
  · have := mul_nonneg (one_div_pos.mpr h).le (sq_nonneg (x - 1))
    have : (1 / x) * (x - 1) ^ 2 = x + 1 / x - 2 := by
      linear_combination (x - 2) * h1
    exact le_trans (by linarith) (le_abs_self _)

theorem mul_add_le_sqrt_mul_sqrt (a b c d : ℝ) : a * c + b * d ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (a*d - b*c)]

theorem avg_le_sum_sq_div_sum (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : (a + b + c) / 3 ≤ (a ^ 2 + b ^ 2 + c ^ 2) / (a + b + c) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (a-c)]

theorem sum_sqrt_le_sqrt_three_mul (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : Real.sqrt a + Real.sqrt b + Real.sqrt c ≤ Real.sqrt (3 * (a + b + c)) := (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc, sq_nonneg (√a - √b), sq_nonneg (√b - √c), sq_nonneg (√a - √c)]))

theorem three_mul_sub_two_le_cube (a : ℝ) (ha : -2 ≤ a) : 3 * a - 2 ≤ a ^ 3 := by
  nlinarith [mul_nonneg (sq_nonneg (a-1)) (sub_nonneg.2 ha)]

theorem div_succ_lt_succ_div_succ (n : ℕ) : (n : ℝ) / ((n : ℝ) + 1) < ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem two_mul_abs_le_one_add_sq (x : ℝ) : 2 * |x| ≤ 1 + x ^ 2 := by simpa [add_comm] using two_mul_le_add_sq |x| 1

theorem abs_cube_le_sq_of_abs_le_one (x : ℝ) (h : |x| ≤ 1) : |x ^ 3| ≤ x ^ 2 := by
  rw [abs_pow, ← sq_abs]
  nlinarith [mul_nonneg (sq_nonneg |x|) (sub_nonneg.2 h)]

theorem exp_neg_le_inv_one_add (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])

theorem sum_half_pow_lt_two (n : ℕ) : ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ i < 2 := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ i = 2 - 2 * ((1 : ℝ) / 2) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [h]
  linarith [pow_pos (by norm_num : (0:ℝ) < 1 / 2) n]

theorem mul_add_add_le_sq_add_sq_add_one (a b : ℝ) : a * b + a + b ≤ a ^ 2 + b ^ 2 + 1 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b - 2)]

theorem sq_add_sq_sq_le_two_mul_fourth (a b : ℝ) : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by
  nlinarith [sq_nonneg (a^2 - b^2)]

theorem add_cube_le_four_mul_cube_sum (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  nlinarith [sq_nonneg (a - b)]

theorem sqrt_succ_sub_sqrt_le_inv_two_sqrt (x : ℝ) (hx : 0 < x) : Real.sqrt (x + 1) - Real.sqrt x ≤ 1 / (2 * Real.sqrt x) := by
  rw [le_div_iff₀ (mul_pos two_pos (Real.sqrt_pos.mpr hx))]
  nlinarith [Real.mul_self_sqrt hx.le, Real.mul_self_sqrt (by linarith : 0 ≤ x + 1), sq_nonneg (Real.sqrt (x + 1) - Real.sqrt x)]

theorem log_le_two_mul_sqrt_sub_one (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * (Real.sqrt x - 1) := by
  linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx), Real.log_sqrt hx.le]

theorem mul_le_weighted_sq_add (a b t : ℝ) (ht : 0 < t) : a * b ≤ t / 2 * a ^ 2 + b ^ 2 / (2 * t) := by
  rw [← sub_nonneg, show t/2*a^2 + b^2/(2*t) - a*b = (t*a-b)^2/(2*t) by field_simp [ht.ne']; ring]
  positivity

theorem sum_inv_factorial_le_two_sub (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((Nat.factorial (i + 1) : ℕ) : ℝ) ≤ 2 - 2 / (2 : ℝ) ^ n := by
  have h : ∀ k : ℕ, 2 ^ k ≤ Nat.factorial (k + 1) := fun k => by
    induction k with
    | zero => simp
    | succ m ihm =>
      rw [Nat.factorial_succ (m + 1), pow_succ]
      linarith [Nat.mul_le_mul (by omega : 2 ≤ m + 1 + 1) ihm]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 : (1:ℝ) / ((Nat.factorial (k + 1) : ℕ) : ℝ) ≤ 1 / (2:ℝ) ^ k :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h k)
    have e : (2:ℝ) - 2 / (2 ^ k * 2) = 2 - 2 / 2 ^ k + 1 / 2 ^ k := by
      first
        | (field_simp; ring)
        | field_simp
    linarith

theorem sq_add_three_le_nat (a b c : ℕ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg ((a:ℤ) - b), sq_nonneg ((b:ℤ) - c), sq_nonneg ((a:ℤ) - c)]

theorem abs_min_sub_min_le_max (a b c d : ℝ) : |min a b - min c d| ≤ max |a - c| |b - d| := _root_.abs_min_sub_min_le_max a b c d

theorem one_div_lt_two_of_abs_sub_one_lt_half (x : ℝ) (h : |x - 1| < 1 / 2) : 1 / x < 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  rw [div_lt_iff₀ (by linarith)]
  linarith

theorem three_quarters_sq_add_le_sq_add_mul_add_sq (x y : ℝ) : 3 / 4 * (x + y) ^ 2 ≤ x ^ 2 + x * y + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

theorem abs_div_one_add_sq_le_half (x : ℝ) : |x / (1 + x ^ 2)| ≤ 1 / 2 := by
  have h : (0:ℝ) < 1 + x ^ 2 := by positivity
  rw [abs_div, abs_of_pos h, div_le_iff₀ h]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

theorem mediant_le_right (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) (h : a / b ≤ c / d) : (a + c) / (b + d) ≤ c / d := by
  rw [div_le_div_iff₀ hb hd] at h
  rw [div_le_div_iff₀ (add_pos hb hd) hd]
  nlinarith

theorem sqrt_sq_add_sq_le_abs_add_abs (a b : ℝ) : Real.sqrt (a ^ 2 + b ^ 2) ≤ |a| + |b| := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_abs a, sq_abs b, mul_nonneg (abs_nonneg a) (abs_nonneg b)]⟩

theorem sqrt_add_sq_add_sq_le_add_sqrt (a b c d : ℝ) : Real.sqrt ((a + c) ^ 2 + (b + d) ^ 2) ≤ Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (c ^ 2 + d ^ 2) := by
  have hx := Real.sq_sqrt (by positivity : (0:ℝ) ≤ a ^ 2 + b ^ 2)
  have hy := Real.sq_sqrt (by positivity : (0:ℝ) ≤ c ^ 2 + d ^ 2)
  have key : a * c + b * d ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) := by
    rw [← Real.sqrt_mul (by positivity : (0:ℝ) ≤ a ^ 2 + b ^ 2)]
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (a * d - b * c)]))
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [key, hx, hy]⟩

theorem schur_inequality_degree_one (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ a * (a - b) * (a - c) + b * (b - a) * (b - c) + c * (c - a) * (c - b) := by
  suffices key : ∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x →
      0 ≤ x * (x - y) * (x - z) + y * (y - x) * (y - z) + z * (z - x) * (z - y) by
    rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
      rcases le_total a c with h3 | h3 <;>
      first
      | linarith [key a b c hc ‹_› ‹_›]
      | linarith [key a c b hb ‹_› ‹_›]
      | linarith [key b a c hc ‹_› ‹_›]
      | linarith [key b c a ha ‹_› ‹_›]
      | linarith [key c a b hb ‹_› ‹_›]
      | linarith [key c b a ha ‹_› ‹_›]
  intro x y z hz hzy hyx
  nlinarith [mul_nonneg (mul_nonneg hz (sub_nonneg.2 (hzy.trans hyx))) (sub_nonneg.2 hzy),
    mul_nonneg (sq_nonneg (x - y)) (by linarith : 0 ≤ x + y - z)]

theorem cyclic_sq_mul_le_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : a ^ 2 * b + b ^ 2 * c + c ^ 2 * a ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a), ha, hb, hc]

theorem sum_sq_le_cube_div_three (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 / 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [(k.cast_nonneg : (0:ℝ) ≤ k)]

theorem cube_div_three_le_sum_succ_sq (n : ℕ) : (n : ℝ) ^ 3 / 3 ≤ ∑ i ∈ Finset.range n, ((i : ℝ) + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [(n.cast_nonneg : (0:ℝ) ≤ n)]

theorem sum_inv_triple_prod_le_quarter (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2) * ((i : ℝ) + 3)) ≤ 1 / 4 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, (1:ℝ)/(((i:ℝ)+1)*((i:ℝ)+2)*((i:ℝ)+3)) = 1/4 - 1/(2*((m:ℝ)+1)*((m:ℝ)+2)) := by
    intro m
    induction m with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  rw [h n, sub_le_self_iff]
  positivity

theorem sum_cube_le_pow_four_div_four (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 / 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [sq_nonneg (n:ℝ), (n.cast_nonneg : (0:ℝ) ≤ n)]

theorem two_mul_alt_sum_le_sum_sq_three (x y z : ℝ) : 2 * x * y + 2 * y * z - 2 * x * z ≤ x ^ 2 + y ^ 2 + z ^ 2 := by linear_combination sq_nonneg (x - y + z)

theorem six_mul_prod_le_sum_sq_mul (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 6 * (a * b * c) ≤ a ^ 2 * b + a ^ 2 * c + b ^ 2 * a + b ^ 2 * c + c ^ 2 * a + c ^ 2 * b := by
  nlinarith [sq_nonneg (b - c), sq_nonneg (c - a), sq_nonneg (a - b)]

theorem chebyshev_three_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) ≤ 3 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (b-c)]

theorem sqrt_one_add_le_one_add_half (x : ℝ) (hx : -1 ≤ x) : Real.sqrt (1 + x) ≤ 1 + x / 2 := by rw [Real.sqrt_le_iff]; constructor <;> nlinarith [sq_nonneg x]

theorem inv_succ_le_log_succ_sub_log (n : ℕ) (hn : 0 < n) : 1 / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h := Real.log_le_sub_one_of_pos (x := (n:ℝ)/(n+1)) (by positivity)
  rw [Real.log_div hn'.ne' (by positivity)] at h
  have h2 : (n:ℝ)/(n+1) - 1 = -(1/(n+1)) := by field_simp <;> ring
  linarith

theorem abs_cube_sub_three_mul_le_two (x : ℝ) (h : |x| ≤ 1) : |x ^ 3 - 3 * x| ≤ 2 := by
  rw [abs_le] at *
  obtain ⟨h1, h2⟩ := h
  constructor <;> nlinarith [sq_nonneg (x-1), sq_nonneg (x+1)]

theorem abs_max_le_max_abs (a b : ℝ) : |max a b| ≤ max |a| |b| := by
  rcases le_total a b with h | h <;> simp [h]

theorem self_le_sq_le_cube_of_one_le (x : ℝ) (h : 1 ≤ x) : x ≤ x ^ 2 ∧ x ^ 2 ≤ x ^ 3 := by
  constructor <;> nlinarith [sq_nonneg x]

theorem inv_one_add_le_one_sub_add_sq (x : ℝ) (hx : 0 ≤ x) : 1 / (1 + x) ≤ 1 - x + x ^ 2 := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith [pow_nonneg hx 3]

theorem one_sub_mul_le_one_sub_pow (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : 1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  simpa only [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow (show (-2:ℝ) ≤ -x by linarith) n

theorem one_add_pow_le_exp_mul (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : (1 + x) ^ n ≤ Real.exp ((n : ℝ) * x) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) n

theorem add_mul_add_le_two_mul_add_of_le (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : (a + b) * (c + d) ≤ 2 * (a * c + b * d) := by nlinarith

theorem prod_sub_le_prod (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b - c) * (b + c - a) * (c + a - b) ≤ a * b * c := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;> rcases le_total a c with h3 | h3 <;>
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
    mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3),
    mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg ha hc]

theorem sin_fourth_add_cos_fourth_ge_half (x : ℝ) : 1 / 2 ≤ Real.sin x ^ 4 + Real.cos x ^ 4 := by
  nlinarith [sq_nonneg (Real.sin x ^ 2 - Real.cos x ^ 2), Real.sin_sq_add_cos_sq x]

theorem two_mul_one_sub_inv_sqrt_le_log (x : ℝ) (hx : 0 < x) : 2 * (1 - 1 / Real.sqrt x) ≤ Real.log x := by
  have := Real.one_sub_inv_le_log_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at this
  rw [one_div]
  linarith

theorem exp_one_mul_le_exp (x : ℝ) : Real.exp 1 * x ≤ Real.exp x := by
  have h : Real.exp x = Real.exp 1 * Real.exp (x - 1) := by
    rw [← Real.exp_add]; ring_nf
  nlinarith [Real.add_one_le_exp (x - 1), Real.exp_pos 1]

theorem central_binom_le_four_pow (n : ℕ) : (2 * n).choose n ≤ 4 ^ n := by simpa [pow_mul] using Nat.choose_le_two_pow (2 * n) n

theorem sum_two_pow_lt_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := by
  induction n <;> simp_all [Finset.sum_range_succ, pow_succ] <;> omega

theorem add_cube_le_four_mul_nat (a b : ℕ) : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  zify
  nlinarith [mul_nonneg (by positivity : (0:ℤ) ≤ a + b) (sq_nonneg ((a:ℤ)-b))]

theorem three_le_sum_of_prod_eq_one (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a * b * c = 1) : 3 ≤ a + b + c := by
  have h1 : (a+b+c)^3 ≥ 27*(a*b*c) := by
    nlinarith [mul_nonneg ha.le (sq_nonneg (b-c)), mul_nonneg hb.le (sq_nonneg (a-c)), mul_nonneg hc.le (sq_nonneg (a-b)), mul_nonneg ha.le (sq_nonneg (a-b)), mul_nonneg ha.le (sq_nonneg (a-c)), mul_nonneg hb.le (sq_nonneg (a-b)), mul_nonneg hb.le (sq_nonneg (b-c)), mul_nonneg hc.le (sq_nonneg (a-c)), mul_nonneg hc.le (sq_nonneg (b-c))]
  nlinarith [h1, h, sq_nonneg (a+b+c+3/2)]

theorem two_pow_mul_factorial_le_factorial_two_mul (n : ℕ) : 2 ^ n * n.factorial ≤ (2 * n).factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by ring, pow_succ]
    simp only [Nat.factorial_succ]
    nlinarith [Nat.mul_le_mul_left (2*k+2) ih, Nat.zero_le (k*k*(2*k).factorial), Nat.zero_le (k*(2*k).factorial)]

theorem one_sub_inv_succ_le_sum_inv_sq (n : ℕ) : 1 - 1 / ((n : ℝ) + 1) ≤ ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have : 1 / ((n:ℝ) + 1) - 1 / ((n:ℝ) + 1 + 1) ≤ 1 / ((n:ℝ) + 1) ^ 2 := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    linarith

theorem abs_sub_le_four_point (a b c d : ℝ) : |a - b| ≤ |a - c| + |c - d| + |d - b| := by linarith [abs_sub_le a c b, abs_sub_le c d b]

theorem three_mul_prod_sum_le_sq_sum_pairs (a b c : ℝ) : 3 * (a * b * c * (a + b + c)) ≤ (a * b + b * c + c * a) ^ 2 := by
  nlinarith [sq_nonneg (b*c-c*a), sq_nonneg (2*a*b-b*c-c*a)]

theorem sq_add_le_weighted_sq_add_sq (a b t : ℝ) (ht : 0 < t) : (a + b) ^ 2 ≤ (1 + t) * a ^ 2 + (1 + 1 / t) * b ^ 2 := by
  rw [← sub_nonneg]
  convert (by positivity : 0 ≤ (t*a - b)^2 / t) using 1
  field_simp
  ring

theorem sq_sum_sq_three_le_three_mul_fourth (a b c : ℝ) : (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 ≤ 3 * (a ^ 4 + b ^ 4 + c ^ 4) := by
  nlinarith [sq_nonneg (a^2 - b^2), sq_nonneg (b^2 - c^2), sq_nonneg (c^2 - a^2)]

theorem pow_succ_add_pow_succ_le_add_pow_succ (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : a ^ (n + 1) + b ^ (n + 1) ≤ (a + b) ^ (n + 1) := pow_add_pow_le ha hb n.succ_ne_zero

theorem sq_le_two_pow_of_four_le (n : ℕ) (h : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith [Nat.mul_le_mul_right n hn]

theorem exp_one_lt_three : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]

theorem floor_mul_floor_le_floor_mul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : Int.floor x * Int.floor y ≤ Int.floor (x * y) := Int.le_floor.2 (by push_cast; exact mul_le_mul (Int.floor_le x) (Int.floor_le y) (Int.cast_nonneg (Int.floor_nonneg.2 hy)) hx)

theorem abs_sq_sub_sq_le_mul_abs_sub (a b : ℝ) : |a ^ 2 - b ^ 2| ≤ (|a| + |b|) * |a - b| := by
  rw [show a ^ 2 - b ^ 2 = (a + b) * (a - b) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le a b) (abs_nonneg _)

theorem min_le_sqrt_mul_le_max (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : min a b ≤ Real.sqrt (a * b) ∧ Real.sqrt (a * b) ≤ max a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact ⟨(Real.sqrt_mul_self ha).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith)), (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_mul_self hb)⟩
  · rw [min_eq_right h, max_eq_left h]
    exact ⟨(Real.sqrt_mul_self hb).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith)), (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_mul_self ha)⟩

theorem two_mul_sum_le_sum_sq_add_three (a b c : ℝ) : 2 * (a + b + c) ≤ a ^ 2 + b ^ 2 + c ^ 2 + 3 := by
  nlinarith [sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg (c - 1)]

theorem eight_mul_sum_mul_pairs_le_nine_mul_prod_add (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 8 * (a + b + c) * (a * b + b * c + c * a) ≤ 9 * ((a + b) * (b + c) * (c + a)) := by
  nlinarith [sq_nonneg (b-c), sq_nonneg (c-a), sq_nonneg (a-b)]

theorem div_le_add_div_add_of_le (a b c : ℝ) (ha : 0 < a) (hab : a ≤ b) (hc : 0 ≤ c) : a / b ≤ (a + c) / (b + c) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg hc (sub_nonneg.2 hab)]

theorem geom_sum_le_card_mul_pow_of_one_le (x : ℝ) (hx : 1 ≤ x) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ (n : ℝ) * x ^ n := by
  simpa using Finset.sum_le_card_nsmul (Finset.range n) (x ^ ·) (x ^ n) fun i hi => pow_le_pow_right₀ hx (Finset.mem_range.mp hi).le

theorem sqrt_three_mul_pairs_le_sum (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : Real.sqrt (3 * (a * b + b * c + c * a)) ≤ a + b + c := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith [sq_nonneg (a-b), sq_nonneg (a+b-2*c)]⟩

theorem sin_sq_mul_cos_sq_le_quarter (x : ℝ) : Real.sin x ^ 2 * Real.cos x ^ 2 ≤ 1 / 4 := by
  nlinarith [sq_nonneg (Real.sin x ^ 2 - Real.cos x ^ 2), Real.sin_sq_add_cos_sq x]

theorem wallis_product_sq_le_inv (n : ℕ) : (∏ i ∈ Finset.range n, ((2 * (i : ℝ) + 1) / (2 * (i : ℝ) + 2))) ^ 2 ≤ 1 / (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_pow]
    refine (mul_le_mul_of_nonneg_right ih (sq_nonneg _)).trans ?_
    have h1 : (0:ℝ) < 2*(k:ℝ)+1 := by positivity
    have h2 : (0:ℝ) < 2*(k:ℝ)+2 := by positivity
    have eq : 1 / (2 * (k : ℝ) + 1) * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 = (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) ^ 2 := by
      field_simp <;> ring_nf
    rw [eq]
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

theorem mul_exp_neg_le_exp_neg_one (x : ℝ) : x * Real.exp (-x) ≤ Real.exp (-1) := by
  have := Real.add_one_le_exp (x - 1)
  rw [show (-1:ℝ) = x - 1 + -x by ring, Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

theorem sum_mul_succ_le_cube_div_three (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) * ((i : ℝ) + 1) ≤ (n : ℝ) ^ 3 / 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith

theorem abs_sum_sub_sum_le_sum_abs_sub (a b : ℕ → ℝ) (n : ℕ) : |∑ i ∈ Finset.range n, a i - ∑ i ∈ Finset.range n, b i| ≤ ∑ i ∈ Finset.range n, |a i - b i| := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

theorem sum_le_cyclic_sq_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a + b + c ≤ a ^ 2 / b + b ^ 2 / c + c ^ 2 / a := by
  have h1 : ∀ x y : ℝ, 0 < y → 2*x - y ≤ x^2/y := by
    intro x y hy
    rw [le_div_iff₀ hy]
    nlinarith [sq_nonneg (x-y)]
  linarith [h1 a b hb, h1 b c hc, h1 c a ha]

theorem sq_sub_mul_add_sq_nonneg (a b : ℝ) : 0 ≤ a ^ 2 - a * b + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem nine_div_sum_le_sum_inv (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 9 / (a + b + c) ≤ 1 / a + 1 / b + 1 / c := by
  rw [div_add_div _ _ ha.ne' hb.ne', div_add_div _ _ (by positivity) hc.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (a - c)), mul_nonneg hc.le (sq_nonneg (a - b))]

theorem div_one_add_sq_le_quarter (x : ℝ) (hx : 0 ≤ x) : x / (1 + x) ^ 2 ≤ 1 / 4 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (1 - x)]

theorem sqrt_succ_le_sqrt_add_one (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (x + 1) ≤ Real.sqrt x + 1 := by
  rw [Real.sqrt_le_iff]
  constructor <;> nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]

theorem log_succ_le_self_nat (n : ℕ) : Real.log ((n : ℝ) + 1) ≤ (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < n + 1)]

theorem log_factorial_le_mul_log (n : ℕ) : Real.log ((n.factorial : ℕ) : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow n)

theorem add_four_div_ge_four (x : ℝ) (hx : 0 < x) : 4 ≤ x + 4 / x := by nlinarith [sq_nonneg (x - 2), div_mul_cancel₀ (4 : ℝ) hx.ne']

theorem titu_three_terms (a b c x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (a + b + c) ^ 2 / (x + y + z) ≤ a ^ 2 / x + b ^ 2 / y + c ^ 2 / z := by
  simpa [Fin.sum_univ_three] using Finset.univ.sq_sum_div_le_sum_sq_div ![a, b, c] (g := ![x, y, z]) (by simp [Fin.forall_fin_succ, hx, hy, hz])

theorem avg_log_three_le_log_avg (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : (Real.log a + Real.log b + Real.log c) / 3 ≤ Real.log ((a + b + c) / 3) := by
  have hm : 0 < (a + b + c) / 3 := by positivity
  have key : a / ((a + b + c) / 3) + b / ((a + b + c) / 3) + c / ((a + b + c) / 3) = 3 := by
    rw [← add_div, ← add_div, div_eq_iff hm.ne']
    ring
  have h := fun x (hx : 0 < x) => (Real.log_div hx.ne' hm.ne').symm.trans_le (Real.log_le_sub_one_of_pos (div_pos hx hm))
  linarith [h a ha, h b hb, h c hc]

theorem left_le_harmonic_le_right (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) : a ≤ 2 * a * b / (a + b) ∧ 2 * a * b / (a + b) ≤ b := by
  have hs : 0 < a + b := by linarith
  refine ⟨(le_div_iff₀ hs).2 ?_, (div_le_iff₀ hs).2 ?_⟩ <;> nlinarith

theorem choose_le_choose_succ (n k : ℕ) : n.choose k ≤ (n + 1).choose k := Nat.choose_le_succ n k

theorem div_two_add_div_three_add_div_six_le (n : ℕ) : n / 2 + n / 3 + n / 6 ≤ n := by
  omega

theorem floor_sub_floor_le_floor_sub_add_one (x y : ℝ) : Int.floor x - Int.floor y ≤ Int.floor (x - y) + 1 := by
  have := Int.le_floor_add_floor (x - y) y
  rw [sub_add_cancel] at this
  omega

theorem fract_add_le_fract_add_fract (x y : ℝ) : Int.fract (x + y) ≤ Int.fract x + Int.fract y := Int.fract_add_le x y

theorem two_mul_floor_half_le_floor (x : ℝ) : 2 * Int.floor (x / 2) ≤ Int.floor x := Int.le_floor.2 <| by
  push_cast
  linarith [Int.floor_le <| x / 2]

theorem max_le_abs_add_abs (a b : ℝ) : max a b ≤ |a| + |b| := by apply max_le <;> linarith [le_abs_self a, le_abs_self b, abs_nonneg a, abs_nonneg b]

theorem abs_cube_sub_eight_le (x : ℝ) (h : |x - 2| < 1) : |x ^ 3 - 8| ≤ 19 * |x - 2| := by
  obtain ⟨ha, hb⟩ := abs_lt.mp h
  have hq0 : 0 ≤ x ^ 2 + 2 * x + 4 := by nlinarith [sq_nonneg (x + 1)]
  rw [show x ^ 3 - 8 = (x - 2) * (x ^ 2 + 2 * x + 4) by ring, abs_mul, abs_of_nonneg hq0]
  nlinarith [mul_le_mul_of_nonneg_left (show x ^ 2 + 2 * x + 4 ≤ 19 by nlinarith) (abs_nonneg (x - 2))]

theorem cube_le_cube_of_le (x y : ℝ) (h : x ≤ y) : x ^ 3 ≤ y ^ 3 := by
  nlinarith [mul_nonneg (sub_nonneg.2 h) (add_nonneg (sq_nonneg (x+y)) (add_nonneg (sq_nonneg x) (sq_nonneg y)))]

theorem sum_inv_cube_le_five_quarters (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ^ 3 ≤ 5 / 4 := by
  have key : ∀ n : ℕ, 1 ≤ n → ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ^ 3 ≤ 5 / 4 - 1 / (2 * (n:ℝ) * ((n:ℝ) + 1)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num [Finset.sum_range_succ]
    | succ n hn ih =>
      rw [Finset.sum_range_succ]
      have hpos : (0:ℝ) < n := Nat.cast_pos.2 hn
      have e : 1/(2*(n:ℝ)*((n:ℝ)+1)) - 1/(2*((n:ℝ)+1)*((n:ℝ)+1+1)) = 1/((n:ℝ)*((n:ℝ)+1)*((n:ℝ)+2)) := by
        field_simp
        ring
      have h2 : 1/((n:ℝ)+1)^3 ≤ 1/((n:ℝ)*((n:ℝ)+1)*((n:ℝ)+2)) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      push_cast
      linarith
  rcases n with _ | n
  · norm_num
  · exact (key _ n.succ_pos).trans (sub_le_self _ (by positivity))

theorem pow_four_div_four_le_sum_cubes (n : ℕ) : (n : ℝ) ^ 4 / 4 ≤ ∑ i ∈ Finset.range (n + 1), (i : ℝ) ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [sq_nonneg (3*(k:ℝ)+2)]

theorem two_le_pow_add_inv_pow (x : ℝ) (hx : 0 < x) (n : ℕ) : 2 ≤ x ^ n + 1 / x ^ n := by
  have hy := pow_pos hx n
  nlinarith [mul_self_nonneg (x ^ n - 1 / x ^ n), mul_pos hy (one_div_pos.mpr hy), mul_one_div_cancel hy.ne', one_div_pos.mpr hy]

end Inequalities
