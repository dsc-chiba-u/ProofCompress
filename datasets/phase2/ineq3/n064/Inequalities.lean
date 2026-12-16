import Mathlib

namespace Inequalities

theorem two_mul_le_sq_add_sq (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem two_pow_pred_le_factorial (n : ℕ) : 2 ^ (n - 1) ≤ n.factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [Nat.factorial_succ]
      have h : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [h]
      calc 2 * 2 ^ (k - 1) ≤ 2 * k.factorial := Nat.mul_le_mul_left 2 ih
        _ ≤ (k + 1) * k.factorial := Nat.mul_le_mul_right _ (by omega)

theorem sum_range_succ_le_sq (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i ≤ n ^ 2 + n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem sq_avg_le_avg_sq (a b : ℝ) : ((a + b) / 2) ^ 2 ≤ (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem convex_combination_sq_le (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t * a + (1 - t) * b) ^ 2 ≤ t * a ^ 2 + (1 - t) * b ^ 2 := by
  have h2 : 0 ≤ t * (1 - t) * (a - b) ^ 2 :=
    mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (a - b))
  nlinarith [h2]

theorem am_gm_three_cube (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  nlinarith [mul_nonneg ha (sq_nonneg (b-c)), mul_nonneg hb (sq_nonneg (a-c)), mul_nonneg hc (sq_nonneg (a-b)),
    mul_nonneg ha (sq_nonneg (a-b)), mul_nonneg ha (sq_nonneg (a-c)),
    mul_nonneg hb (sq_nonneg (a-b)), mul_nonneg hb (sq_nonneg (b-c)),
    mul_nonneg hc (sq_nonneg (a-c)), mul_nonneg hc (sq_nonneg (b-c))]

theorem sum_inv_mul_succ_lt_one (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) < 1 := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = 1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
      have h3 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp
      ring
  rw [h n]
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

theorem sum_cubes_ge_three_mul (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 3 * (a * b * c) ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  have h : 0 ≤ (a+b+c) * ((a-b)^2+(b-c)^2+(c-a)^2) := by positivity
  nlinarith [h]

theorem sum_cube_le_pow_four_nat (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 3 ≤ n ^ 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : (n+1)^4 = n^4 + 4*n^3 + 6*n^2 + 4*n + 1 := by ring
    rw [h1]
    nlinarith [Nat.zero_le (n^3), Nat.zero_le (n^2), Nat.zero_le n]

theorem add_pow_succ_le_two_pow_mul_add_pow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : (a + b) ^ (n + 1) ≤ 2 ^ n * (a ^ (n + 1) + b ^ (n + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have key : (a^(k+1)+b^(k+1))*(a+b) ≤ 2*(a^(k+1+1)+b^(k+1+1)) := by
      have h : 0 ≤ (a^(k+1)-b^(k+1))*(a-b) := by
        rcases le_total a b with h|h
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (pow_le_pow_left₀ ha h _)) (sub_nonpos.2 h)
        · exact mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hb h _)) (sub_nonneg.2 h)
      have e1 : a^(k+1+1) = a^(k+1)*a := pow_succ a (k+1)
      have e2 : b^(k+1+1) = b^(k+1)*b := pow_succ b (k+1)
      rw [e1, e2]
      nlinarith [h]
    calc (a+b)^(k+1+1) = (a+b)^(k+1)*(a+b) := pow_succ _ _
      _ ≤ 2^k*(a^(k+1)+b^(k+1))*(a+b) := mul_le_mul_of_nonneg_right ih (by positivity)
      _ = 2^k*((a^(k+1)+b^(k+1))*(a+b)) := by ring
      _ ≤ 2^k*(2*(a^(k+1+1)+b^(k+1+1))) := mul_le_mul_of_nonneg_left key (by positivity)
      _ = 2^(k+1)*(a^(k+1+1)+b^(k+1+1)) := by ring

theorem abs_max_sub_max_le (a b c d : ℝ) : |max a b - max c d| ≤ max |a - c| |b - d| := by
  have h1 : |a - c| ≤ max |a - c| |b - d| := le_max_left _ _
  have h2 : |b - d| ≤ max |a - c| |b - d| := le_max_right _ _
  obtain ⟨h1a, h1b⟩ := abs_le.mp h1
  obtain ⟨h2a, h2b⟩ := abs_le.mp h2
  have hc := le_max_left c d
  have hd := le_max_right c d
  have ha := le_max_left a b
  have hb := le_max_right a b
  rw [abs_sub_le_iff]
  constructor
  · have : max a b ≤ max c d + max |a - c| |b - d| := by
      apply max_le
      · linarith
      · linarith
    linarith
  · have : max c d ≤ max a b + max |a - c| |b - d| := by
      apply max_le
      · linarith
      · linarith
    linarith

theorem mixed_fourth_le_sum_fourth (a b : ℝ) : a ^ 3 * b + a * b ^ 3 ≤ a ^ 4 + b ^ 4 := by
  have h : 0 ≤ a^2 + a*b + b^2 := by
    nlinarith [sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
  have h2 := mul_nonneg (sq_nonneg (a-b)) h
  nlinarith [h2]

theorem avg_le_sqrt_avg_sq (a b : ℝ) : (a + b) / 2 ≤ Real.sqrt ((a ^ 2 + b ^ 2) / 2) := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (a - b)]

theorem inv_two_sqrt_succ_le_sqrt_sub_sqrt (x : ℝ) (hx : 0 ≤ x) : 1 / (2 * Real.sqrt (x + 1)) ≤ Real.sqrt (x + 1) - Real.sqrt x := by
  have ha : 0 < Real.sqrt (x + 1) := Real.sqrt_pos.mpr (by linarith)
  have ha2 : Real.sqrt (x + 1) ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
  have hb2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt (x + 1) - Real.sqrt x)]

theorem exp_le_inv_one_sub (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (by linarith)]
  have h := Real.add_one_le_exp (-x)
  have h2 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 := mul_le_mul_of_nonneg_left h (Real.exp_pos x).le
  nlinarith [h3, h2]

theorem one_sub_sum_le_prod_one_sub (a : ℕ → ℝ) (h : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (n : ℕ) : 1 - ∑ i ∈ Finset.range n, a i ≤ ∏ i ∈ Finset.range n, (1 - a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hS : 0 ≤ ∑ i ∈ Finset.range n, a i := Finset.sum_nonneg (fun i _ => (h i).1)
    have h1 : 0 ≤ 1 - a n := by linarith [(h n).2]
    have h2 := mul_le_mul_of_nonneg_right ih h1
    have h3 := mul_nonneg hS (h n).1
    nlinarith

theorem one_sub_pow_le_inv_one_add_mul (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : (1 - x) ^ n ≤ 1 / (1 + (n : ℝ) * x) := by
  have hb : 1 + (n:ℝ)*x ≤ (1+x)^n := one_add_mul_le_pow (by linarith) n
  have hpos : 0 < 1 + (n:ℝ)*x := by
    have := mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) h0
    linarith
  rw [le_div_iff₀ hpos]
  calc (1-x)^n * (1+(n:ℝ)*x) ≤ (1-x)^n * (1+x)^n :=
        mul_le_mul_of_nonneg_left hb (pow_nonneg (by linarith) n)
    _ = ((1-x)*(1+x))^n := (mul_pow _ _ _).symm
    _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)

theorem add_inv_le_neg_two (x : ℝ) (hx : x < 0) : x + 1 / x ≤ -2 := by
  have hne : x ≠ 0 := ne_of_lt hx
  have h : x + 1/x + 2 = (x+1)^2 / x := by
    first
      | (field_simp; ring)
      | field_simp
  have h2 : (x+1)^2 / x ≤ 0 := div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hx.le
  linarith

theorem mul_add_le_sqrt_mul_sqrt (a b c d : ℝ) : a * c + b * d ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (a*d - b*c)]

theorem sum_sqrt_le_sqrt_three_mul (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : Real.sqrt a + Real.sqrt b + Real.sqrt c ≤ Real.sqrt (3 * (a + b + c)) := by
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  have h3 := Real.sq_sqrt hc
  have key : (Real.sqrt a + Real.sqrt b + Real.sqrt c) ^ 2 ≤ 3 * (a + b + c) := by
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b), sq_nonneg (Real.sqrt b - Real.sqrt c), sq_nonneg (Real.sqrt a - Real.sqrt c)]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt key)

theorem div_succ_lt_succ_div_succ (n : ℕ) : (n : ℝ) / ((n : ℝ) + 1) < ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
  have h1 : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have h2 : (0:ℝ) < (n:ℝ) + 2 := by positivity
  have key : ((n:ℝ) + 1) / ((n:ℝ) + 2) - (n:ℝ) / ((n:ℝ) + 1) = 1 / (((n:ℝ) + 1) * ((n:ℝ) + 2)) := by
    first
      | (field_simp; ring)
      | field_simp
  have h3 : (0:ℝ) < 1 / (((n:ℝ) + 1) * ((n:ℝ) + 2)) := by positivity
  linarith

theorem abs_cube_le_sq_of_abs_le_one (x : ℝ) (h : |x| ≤ 1) : |x ^ 3| ≤ x ^ 2 := by
  rw [abs_pow]
  have h0 : 0 ≤ |x| := abs_nonneg x
  have h2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  rw [h2]
  have : 0 ≤ |x| ^ 2 * (1 - |x|) := mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith

theorem exp_neg_le_inv_one_add (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  have h1 : 0 < 1 + x := by linarith
  have h2 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ h1 h2

theorem sq_add_sq_sq_le_two_mul_fourth (a b : ℝ) : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by
  nlinarith [sq_nonneg (a^2 - b^2)]

theorem sum_inv_factorial_le_two_sub (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((Nat.factorial (i + 1) : ℕ) : ℝ) ≤ 2 - 2 / (2 : ℝ) ^ n := by
  have h : ∀ k : ℕ, 2 ^ k ≤ Nat.factorial (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ m ihm =>
      rw [Nat.factorial_succ (m + 1), pow_succ]
      have h2 : 2 ≤ m + 1 + 1 := by omega
      have := Nat.mul_le_mul h2 ihm
      linarith
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hr : (2:ℝ) ^ k ≤ ((Nat.factorial (k + 1) : ℕ) : ℝ) := by exact_mod_cast h k
    have hpos : (0:ℝ) < (2:ℝ) ^ k := by positivity
    have h1 : (1:ℝ) / ((Nat.factorial (k + 1) : ℕ) : ℝ) ≤ 1 / (2:ℝ) ^ k :=
      one_div_le_one_div_of_le hpos hr
    have e : 2 - 2 / (2:ℝ) ^ (k + 1) = (2 - 2 / (2:ℝ) ^ k) + 1 / (2:ℝ) ^ k := by
      rw [pow_succ]
      first
        | (field_simp; ring)
        | field_simp
    rw [e]
    linarith

theorem one_div_lt_two_of_abs_sub_one_lt_half (x : ℝ) (h : |x - 1| < 1 / 2) : 1 / x < 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have hx : 0 < x := by linarith
  rw [div_lt_iff₀ hx]
  linarith

theorem three_quarters_sq_add_le_sq_add_mul_add_sq (x y : ℝ) : 3 / 4 * (x + y) ^ 2 ≤ x ^ 2 + x * y + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

theorem abs_div_one_add_sq_le_half (x : ℝ) : |x / (1 + x ^ 2)| ≤ 1 / 2 := by
  have h : (0:ℝ) < 1 + x ^ 2 := by positivity
  rw [abs_div, abs_of_pos h, div_le_iff₀ h]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

theorem mediant_le_right (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) (h : a / b ≤ c / d) : (a + c) / (b + d) ≤ c / d := by
  have h1 : a ≤ c / d * b := (div_le_iff₀ hb).mp h
  have hbd : 0 < b + d := by linarith
  rw [div_le_iff₀ hbd]
  have h2 : c / d * d = c := by field_simp
  have h3 : c / d * (b + d) = c / d * b + c := by
    rw [mul_add, h2]
  rw [h3]
  linarith

theorem sqrt_add_sq_add_sq_le_add_sqrt (a b c d : ℝ) : Real.sqrt ((a + c) ^ 2 + (b + d) ^ 2) ≤ Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (c ^ 2 + d ^ 2) := by
  have hx0 : 0 ≤ Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_nonneg _
  have hy0 : 0 ≤ Real.sqrt (c ^ 2 + d ^ 2) := Real.sqrt_nonneg _
  have hx : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hy : Real.sqrt (c ^ 2 + d ^ 2) ^ 2 = c ^ 2 + d ^ 2 := Real.sq_sqrt (by positivity)
  set x := Real.sqrt (a ^ 2 + b ^ 2) with hxdef
  set y := Real.sqrt (c ^ 2 + d ^ 2) with hydef
  have hxy : 0 ≤ x * y := mul_nonneg hx0 hy0
  have hxy2 : (x * y) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
    rw [mul_pow, hx, hy]
  have key : a * c + b * d ≤ x * y := by
    by_contra h
    push_neg at h
    nlinarith [sq_nonneg (a * d - b * c), mul_pos (by linarith : (0:ℝ) < a * c + b * d - x * y) (by linarith : (0:ℝ) < a * c + b * d + x * y)]
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith [key, hx, hy]

theorem schur_inequality_degree_one (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ a * (a - b) * (a - c) + b * (b - a) * (b - c) + c * (c - a) * (c - b) := by
  have key : ∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x →
      0 ≤ x * (x - y) * (x - z) + y * (y - x) * (y - z) + z * (z - x) * (z - y) := by
    intro x y z hz hzy hyx
    nlinarith [mul_nonneg (mul_nonneg hz (sub_nonneg.2 (hzy.trans hyx))) (sub_nonneg.2 hzy),
      mul_nonneg (sq_nonneg (x - y)) (by linarith : 0 ≤ x + y - z)]
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3 <;>
    first
    | linarith [key a b c hc (by assumption) (by assumption)]
    | linarith [key a c b hb (by assumption) (by assumption)]
    | linarith [key b a c hc (by assumption) (by assumption)]
    | linarith [key b c a ha (by assumption) (by assumption)]
    | linarith [key c a b hb (by assumption) (by assumption)]
    | linarith [key c b a ha (by assumption) (by assumption)]

theorem sum_inv_triple_prod_le_quarter (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2) * ((i : ℝ) + 3)) ≤ 1 / 4 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, (1:ℝ)/(((i:ℝ)+1)*((i:ℝ)+2)*((i:ℝ)+3)) = 1/4 - 1/(2*((m:ℝ)+1)*((m:ℝ)+2)) := by
    intro m
    induction m with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
      have h1 : (k:ℝ) + 1 ≠ 0 := by positivity
      have h2 : (k:ℝ) + 2 ≠ 0 := by positivity
      have h3 : (k:ℝ) + 3 ≠ 0 := by positivity
      have h4 : (k:ℝ) + 1 + 1 ≠ 0 := by positivity
      have h5 : (k:ℝ) + 1 + 2 ≠ 0 := by positivity
      field_simp
      ring
  rw [h n]
  have : 0 ≤ 1/(2*((n:ℝ)+1)*((n:ℝ)+2)) := by positivity
  linarith

theorem two_mul_alt_sum_le_sum_sq_three (x y z : ℝ) : 2 * x * y + 2 * y * z - 2 * x * z ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
  nlinarith [sq_nonneg (x - y + z)]

theorem chebyshev_three_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) ≤ 3 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a-b)), mul_nonneg (add_nonneg ha hc) (sq_nonneg (a-c)), mul_nonneg (add_nonneg hb hc) (sq_nonneg (b-c))]

theorem abs_cube_sub_three_mul_le_two (x : ℝ) (h : |x| ≤ 1) : |x ^ 3 - 3 * x| ≤ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (sq_nonneg (x-1)) (by linarith : (0:ℝ) ≤ x + 2)]
  · nlinarith [mul_nonneg (sq_nonneg (x+1)) (by linarith : (0:ℝ) ≤ 2 - x)]

theorem one_add_pow_le_exp_mul (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : (1 + x) ^ n ≤ Real.exp ((n : ℝ) * x) := by
  have h1 : 1 + x ≤ Real.exp x := by
    have := Real.add_one_le_exp x
    linarith
  have h0 : (0:ℝ) ≤ 1 + x := by linarith
  have h2 : (1 + x)^n ≤ (Real.exp x)^n := by
    first
      | exact pow_le_pow_left₀ h0 h1 n
      | exact pow_le_pow_left h0 h1 n
  rw [Real.exp_nat_mul]
  exact h2

theorem two_mul_one_sub_inv_sqrt_le_log (x : ℝ) (hx : 0 < x) : 2 * (1 - 1 / Real.sqrt x) ≤ Real.log x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (1 / Real.sqrt x) ≤ 1 / Real.sqrt x - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (1 / Real.sqrt x) = -Real.log (Real.sqrt x) := by
    rw [one_div, Real.log_inv]
  have h3 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt hx.le]
    rw [Real.log_pow]
    norm_num
  linarith

theorem central_binom_le_four_pow (n : ℕ) : (2 * n).choose n ≤ 4 ^ n := by
  have h := Nat.sum_range_choose (2 * n)
  have h2 : (2 * n).choose n ≤ ∑ i ∈ Finset.range (2 * n + 1), (2 * n).choose i :=
    Finset.single_le_sum (f := fun i => (2 * n).choose i) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  rw [h] at h2
  calc (2 * n).choose n ≤ 2 ^ (2 * n) := h2
    _ = 4 ^ n := by rw [pow_mul]; norm_num

theorem two_pow_mul_factorial_le_factorial_two_mul (n : ℕ) : 2 ^ n * n.factorial ≤ (2 * n).factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : (2*(k+1)).factorial = (2*k+1+1)*((2*k+1)*(2*k).factorial) := by
      rw [show 2*(k+1) = 2*k+1+1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    rw [h, pow_succ, Nat.factorial_succ]
    have h1 : (2*k+1+1) * (2^k*k.factorial) ≤ (2*k+1+1)*(2*k).factorial :=
      Nat.mul_le_mul_left _ ih
    have h2 : (2*k).factorial ≤ (2*k+1)*(2*k).factorial :=
      Nat.le_mul_of_pos_left _ (by omega)
    have h3 := Nat.mul_le_mul_left (2*k+1+1) h2
    nlinarith [h1, h3]

theorem one_sub_inv_succ_le_sum_inv_sq (n : ℕ) : 1 - 1 / ((n : ℝ) + 1) ≤ ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have hx : (0:ℝ) < (n:ℝ) + 1 := by positivity
    have key : 1 / ((n:ℝ) + 1) - 1 / ((n:ℝ) + 1 + 1) ≤ 1 / ((n:ℝ) + 1) ^ 2 := by
      have h1 : 1 / ((n:ℝ) + 1) - 1 / ((n:ℝ) + 1 + 1) = 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1 + 1)) := by
        field_simp
        ring
      rw [h1]
      apply one_div_le_one_div_of_le
      · positivity
      · nlinarith
    linarith

theorem sq_sum_sq_three_le_three_mul_fourth (a b c : ℝ) : (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 ≤ 3 * (a ^ 4 + b ^ 4 + c ^ 4) := by
  nlinarith [sq_nonneg (a^2 - b^2), sq_nonneg (b^2 - c^2), sq_nonneg (c^2 - a^2)]

theorem pow_succ_add_pow_succ_le_add_pow_succ (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : a ^ (n + 1) + b ^ (n + 1) ≤ (a + b) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : 0 ≤ a^(k+1)*b := by positivity
    have h2 : 0 ≤ b^(k+1)*a := by positivity
    calc a^(k+1+1)+b^(k+1+1) ≤ (a^(k+1)+b^(k+1))*(a+b) := by
          rw [pow_succ a (k+1), pow_succ b (k+1)]
          nlinarith [h1, h2]
      _ ≤ (a+b)^(k+1)*(a+b) := by
          apply mul_le_mul_of_nonneg_right ih (by positivity)
      _ = (a+b)^(k+1+1) := (pow_succ _ _).symm

theorem sq_le_two_pow_of_four_le (n : ℕ) (h : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : 4 * n ≤ n * n := Nat.mul_le_mul_right n hn
    have h2 : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
    rw [h2]
    nlinarith [h1, ih, hn]

theorem exp_one_lt_three : Real.exp 1 < 3 := by
  have h := Real.exp_one_lt_d9
  linarith

theorem floor_mul_floor_le_floor_mul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : Int.floor x * Int.floor y ≤ Int.floor (x * y) := by
  have h : (0:ℝ) ≤ (⌊y⌋ : ℝ) := by
    exact_mod_cast Int.floor_nonneg.mpr hy
  rw [Int.le_floor]
  push_cast
  exact mul_le_mul (Int.floor_le x) (Int.floor_le y) h hx

theorem abs_sq_sub_sq_le_mul_abs_sub (a b : ℝ) : |a ^ 2 - b ^ 2| ≤ (|a| + |b|) * |a - b| := by
  have h : a^2 - b^2 = (a+b)*(a-b) := by ring
  rw [h, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  first
    | exact abs_add_le a b
    | exact abs_add a b

theorem min_le_sqrt_mul_le_max (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : min a b ≤ Real.sqrt (a * b) ∧ Real.sqrt (a * b) ≤ max a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor
    · calc a = Real.sqrt (a*a) := (Real.sqrt_mul_self ha).symm
        _ ≤ Real.sqrt (a*b) := Real.sqrt_le_sqrt (by nlinarith)
    · calc Real.sqrt (a*b) ≤ Real.sqrt (b*b) := Real.sqrt_le_sqrt (by nlinarith)
        _ = b := Real.sqrt_mul_self hb
  · rw [min_eq_right h, max_eq_left h]
    constructor
    · calc b = Real.sqrt (b*b) := (Real.sqrt_mul_self hb).symm
        _ ≤ Real.sqrt (a*b) := Real.sqrt_le_sqrt (by nlinarith)
    · calc Real.sqrt (a*b) ≤ Real.sqrt (a*a) := Real.sqrt_le_sqrt (by nlinarith)
        _ = a := Real.sqrt_mul_self ha

theorem div_le_add_div_add_of_le (a b c : ℝ) (ha : 0 < a) (hab : a ≤ b) (hc : 0 ≤ c) : a / b ≤ (a + c) / (b + c) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hbc : 0 < b + c := by linarith
  rw [div_le_div_iff₀ hb hbc]
  nlinarith [mul_nonneg hc (sub_nonneg.2 hab)]

theorem geom_sum_le_card_mul_pow_of_one_le (x : ℝ) (hx : 1 ≤ x) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ (n : ℝ) * x ^ n := by
  have h : ∑ i ∈ Finset.range n, x ^ i ≤ (Finset.range n).card • (x ^ n) := by
    apply Finset.sum_le_card_nsmul
    intro i hi
    exact pow_le_pow_right₀ hx (Finset.mem_range.mp hi).le
  rw [Finset.card_range, nsmul_eq_mul] at h
  exact h

theorem sqrt_three_mul_pairs_le_sum (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : Real.sqrt (3 * (a * b + b * c + c * a)) ≤ a + b + c := by
  rw [Real.sqrt_le_iff]
  constructor
  · linarith
  · nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]

theorem mul_exp_neg_le_exp_neg_one (x : ℝ) : x * Real.exp (-x) ≤ Real.exp (-1) := by
  have h := Real.add_one_le_exp (x - 1)
  have h2 : Real.exp (-1) = Real.exp (x - 1) * Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : x ≤ Real.exp (x - 1) := by linarith
  rw [h2]
  exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

theorem sum_mul_succ_le_cube_div_three (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) * ((i : ℝ) + 1) ≤ (n : ℝ) ^ 3 / 3 := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, (i:ℝ)*((i:ℝ)+1) = ((n:ℝ)^3 - n)/3 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [h]
  have : (0:ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem abs_sum_sub_sum_le_sum_abs_sub (a b : ℕ → ℝ) (n : ℕ) : |∑ i ∈ Finset.range n, a i - ∑ i ∈ Finset.range n, b i| ≤ ∑ i ∈ Finset.range n, |a i - b i| := by
  have h : ∑ i ∈ Finset.range n, a i - ∑ i ∈ Finset.range n, b i = ∑ i ∈ Finset.range n, (a i - b i) := by
    rw [Finset.sum_sub_distrib]
  rw [h]
  exact Finset.abs_sum_le_sum_abs _ _

theorem sum_le_cyclic_sq_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a + b + c ≤ a ^ 2 / b + b ^ 2 / c + c ^ 2 / a := by
  have h1 : ∀ x y : ℝ, 0 < y → 2*x - y ≤ x^2/y := by
    intro x y hy
    rw [le_div_iff₀ hy]
    nlinarith [sq_nonneg (x-y)]
  linarith [h1 a b hb, h1 b c hc, h1 c a ha]

theorem sq_sub_mul_add_sq_nonneg (a b : ℝ) : 0 ≤ a ^ 2 - a * b + b ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]

theorem nine_div_sum_le_sum_inv (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 9 / (a + b + c) ≤ 1 / a + 1 / b + 1 / c := by
  have key : 1 / a + 1 / b + 1 / c - 9 / (a + b + c)
      = (a * (b - c)^2 + b * (a - c)^2 + c * (a - b)^2) / (a * b * c * (a + b + c)) := by
    field_simp
    ring
  have h : 0 ≤ (a * (b - c)^2 + b * (a - c)^2 + c * (a - b)^2) / (a * b * c * (a + b + c)) := by
    positivity
  linarith

theorem sqrt_succ_le_sqrt_add_one (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (x + 1) ≤ Real.sqrt x + 1 := by
  rw [Real.sqrt_le_iff]
  have h1 := Real.sq_sqrt hx
  have h2 := Real.sqrt_nonneg x
  constructor
  · linarith
  · nlinarith

theorem log_factorial_le_mul_log (n : ℕ) : Real.log ((n.factorial : ℕ) : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp
  · have h : ((n.factorial : ℕ) : ℝ) ≤ (n : ℝ) ^ n := by
      exact_mod_cast Nat.factorial_le_pow n
    have hp : (0 : ℝ) < ((n.factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_pos n
    calc Real.log ((n.factorial : ℕ) : ℝ) ≤ Real.log ((n : ℝ) ^ n) := Real.log_le_log hp h
      _ = (n : ℝ) * Real.log (n : ℝ) := by rw [Real.log_pow]

theorem div_two_add_div_three_add_div_six_le (n : ℕ) : n / 2 + n / 3 + n / 6 ≤ n := by
  omega

theorem floor_sub_floor_le_floor_sub_add_one (x y : ℝ) : Int.floor x - Int.floor y ≤ Int.floor (x - y) + 1 := by
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one y
  have h3 : ((⌊x⌋ - ⌊y⌋ - 1 : ℤ) : ℝ) ≤ x - y := by
    push_cast
    linarith
  have h4 := Int.le_floor.mpr h3
  omega

theorem two_mul_floor_half_le_floor (x : ℝ) : 2 * Int.floor (x / 2) ≤ Int.floor x := by
  apply Int.le_floor.mpr
  push_cast
  have := Int.floor_le (x / 2)
  linarith

theorem abs_cube_sub_eight_le (x : ℝ) (h : |x - 2| < 1) : |x ^ 3 - 8| ≤ 19 * |x - 2| := by
  have h1 := abs_lt.mp h
  obtain ⟨ha, hb⟩ := h1
  have hq0 : 0 ≤ x ^ 2 + 2 * x + 4 := by nlinarith [sq_nonneg x]
  have hq1 : x ^ 2 + 2 * x + 4 ≤ 19 := by nlinarith
  have e : x ^ 3 - 8 = (x - 2) * (x ^ 2 + 2 * x + 4) := by ring
  rw [e, abs_mul, abs_of_nonneg hq0]
  have := mul_le_mul_of_nonneg_left hq1 (abs_nonneg (x - 2))
  linarith

theorem cube_le_cube_of_le (x y : ℝ) (h : x ≤ y) : x ^ 3 ≤ y ^ 3 := by
  have h1 : 0 ≤ y - x := sub_nonneg.mpr h
  have h2 : 0 ≤ x^2 + x*y + y^2 := by
    nlinarith [sq_nonneg (x+y), sq_nonneg x, sq_nonneg y]
  have h3 := mul_nonneg h1 h2
  nlinarith [h3]

theorem pow_four_div_four_le_sum_cubes (n : ℕ) : (n : ℝ) ^ 4 / 4 ≤ ∑ i ∈ Finset.range (n + 1), (i : ℝ) ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hk : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
    push_cast
    nlinarith [ih, hk, sq_nonneg (k:ℝ), mul_nonneg hk hk]

end Inequalities
