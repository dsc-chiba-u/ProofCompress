import Mathlib

namespace Inequalities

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

theorem add_inv_le_neg_two (x : ℝ) (hx : x < 0) : x + 1 / x ≤ -2 := by
  have hne : x ≠ 0 := ne_of_lt hx
  have h : x + 1/x + 2 = (x+1)^2 / x := by
    first
      | (field_simp; ring)
      | field_simp
  have h2 : (x+1)^2 / x ≤ 0 := div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hx.le
  linarith

theorem exp_neg_le_inv_one_add (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  have h1 : 0 < 1 + x := by linarith
  have h2 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ h1 h2

theorem three_quarters_sq_add_le_sq_add_mul_add_sq (x y : ℝ) : 3 / 4 * (x + y) ^ 2 ≤ x ^ 2 + x * y + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

theorem abs_div_one_add_sq_le_half (x : ℝ) : |x / (1 + x ^ 2)| ≤ 1 / 2 := by
  have h : (0:ℝ) < 1 + x ^ 2 := by positivity
  rw [abs_div, abs_of_pos h, div_le_iff₀ h]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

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

theorem two_mul_alt_sum_le_sum_sq_three (x y z : ℝ) : 2 * x * y + 2 * y * z - 2 * x * z ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
  nlinarith [sq_nonneg (x - y + z)]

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

theorem floor_mul_floor_le_floor_mul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : Int.floor x * Int.floor y ≤ Int.floor (x * y) := by
  have h : (0:ℝ) ≤ (⌊y⌋ : ℝ) := by
    exact_mod_cast Int.floor_nonneg.mpr hy
  rw [Int.le_floor]
  push_cast
  exact mul_le_mul (Int.floor_le x) (Int.floor_le y) h hx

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

theorem geom_sum_le_card_mul_pow_of_one_le (x : ℝ) (hx : 1 ≤ x) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ (n : ℝ) * x ^ n := by
  have h : ∑ i ∈ Finset.range n, x ^ i ≤ (Finset.range n).card • (x ^ n) := by
    apply Finset.sum_le_card_nsmul
    intro i hi
    exact pow_le_pow_right₀ hx (Finset.mem_range.mp hi).le
  rw [Finset.card_range, nsmul_eq_mul] at h
  exact h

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

theorem sqrt_succ_le_sqrt_add_one (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (x + 1) ≤ Real.sqrt x + 1 := by
  rw [Real.sqrt_le_iff]
  have h1 := Real.sq_sqrt hx
  have h2 := Real.sqrt_nonneg x
  constructor
  · linarith
  · nlinarith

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
