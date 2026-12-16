import Mathlib

namespace Inequalities

theorem add_inv_le_neg_two (x : ℝ) (hx : x < 0) : x + 1 / x ≤ -2 := by
  have hne : x ≠ 0 := hx.ne
  have h : (x+1)^2/x = x + 2 + 1/x := by
    field_simp <;> ring_nf
  have h2 : (x+1)^2/x ≤ 0 := div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hx.le
  linarith

theorem two_pow_mul_factorial_le_factorial_two_mul (n : ℕ) : 2 ^ n * n.factorial ≤ (2 * n).factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : (2*(k+1)).factorial = (2*k+2)*(2*k+1)*(2*k).factorial := by
      have : 2*(k+1) = (2*k+1)+1 := by ring
      rw [this, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have h2 : 2*(k+1) ≤ (2*k+2)*(2*k+1) := by nlinarith
    rw [h1, pow_succ, Nat.factorial_succ]
    calc 2^k*2*((k+1)*k.factorial) = (2*(k+1))*(2^k*k.factorial) := by ring
      _ ≤ ((2*k+2)*(2*k+1))*(2*k).factorial := Nat.mul_le_mul h2 ih

theorem abs_sum_sub_sum_le_sum_abs_sub (a b : ℕ → ℝ) (n : ℕ) : |∑ i ∈ Finset.range n, a i - ∑ i ∈ Finset.range n, b i| ≤ ∑ i ∈ Finset.range n, |a i - b i| := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

theorem abs_cube_sub_eight_le (x : ℝ) (h : |x - 2| < 1) : |x ^ 3 - 8| ≤ 19 * |x - 2| := by
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have e : x^3 - 8 = (x-2)*(x^2+2*x+4) := by ring
  have hpos : 0 ≤ x^2+2*x+4 := by nlinarith [sq_nonneg (x+1)]
  have hq : x^2+2*x+4 ≤ 19 := by nlinarith
  rw [e, abs_mul, abs_of_nonneg hpos]
  calc |x-2| * (x^2+2*x+4) ≤ |x-2| * 19 := mul_le_mul_of_nonneg_left hq (abs_nonneg _)
    _ = 19 * |x-2| := by ring

theorem exp_neg_le_inv_one_add (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp x])

theorem floor_mul_floor_le_floor_mul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : Int.floor x * Int.floor y ≤ Int.floor (x * y) := by
  rw [Int.le_floor]
  push_cast
  have ha : (0:ℝ) ≤ (Int.floor x : ℝ) := by
    exact_mod_cast Int.floor_nonneg.mpr hx
  have hb : (0:ℝ) ≤ (Int.floor y : ℝ) := by
    exact_mod_cast Int.floor_nonneg.mpr hy
  exact mul_le_mul (Int.floor_le x) (Int.floor_le y) hb hx

theorem convex_combination_sq_le (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t * a + (1 - t) * b) ^ 2 ≤ t * a ^ 2 + (1 - t) * b ^ 2 := by
  have h := mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg (a - b))
  nlinarith [h]

theorem floor_sub_floor_le_floor_sub_add_one (x y : ℝ) : Int.floor x - Int.floor y ≤ Int.floor (x - y) + 1 := by
  have h : Int.floor x - Int.floor y - 1 ≤ Int.floor (x - y) := by
    rw [Int.le_floor]
    push_cast
    linarith [Int.floor_le x, Int.lt_floor_add_one y]
  linarith

theorem abs_div_one_add_sq_le_half (x : ℝ) : |x / (1 + x ^ 2)| ≤ 1 / 2 := by
  have hpos : 0 < 1 + x ^ 2 := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

theorem abs_cube_sub_three_mul_le_two (x : ℝ) (h : |x| ≤ 1) : |x ^ 3 - 3 * x| ≤ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rw [abs_le]
  have a := mul_nonneg (sq_nonneg (x+1)) (by linarith : (0:ℝ) ≤ 2 - x)
  have b := mul_nonneg (sq_nonneg (x-1)) (by linarith : (0:ℝ) ≤ x + 2)
  constructor <;> nlinarith [a, b]

theorem cube_le_cube_of_le (x y : ℝ) (h : x ≤ y) : x ^ 3 ≤ y ^ 3 := by
  have hq : 0 ≤ y^2 + x*y + x^2 := by
    nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
  have := mul_nonneg (sub_nonneg.mpr h) hq
  nlinarith [this]

theorem mixed_fourth_le_sum_fourth (a b : ℝ) : a ^ 3 * b + a * b ^ 3 ≤ a ^ 4 + b ^ 4 := by
  have hq : 0 ≤ a^2 + a*b + b^2 := by
    nlinarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]
  have h := mul_nonneg (sq_nonneg (a - b)) hq
  nlinarith [h]

theorem min_le_sqrt_mul_le_max (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : min a b ≤ Real.sqrt (a * b) ∧ Real.sqrt (a * b) ≤ max a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor
    · have h2 : a ^ 2 ≤ a * b := by nlinarith
      exact le_trans (le_abs_self _) (Real.abs_le_sqrt h2)
    · rw [Real.sqrt_le_iff]
      exact ⟨hb, by nlinarith⟩
  · rw [min_eq_right h, max_eq_left h]
    constructor
    · have h2 : b ^ 2 ≤ a * b := by nlinarith
      exact le_trans (le_abs_self _) (Real.abs_le_sqrt h2)
    · rw [Real.sqrt_le_iff]
      exact ⟨ha, by nlinarith⟩

theorem div_two_add_div_three_add_div_six_le (n : ℕ) : n / 2 + n / 3 + n / 6 ≤ n := by
  omega

theorem sum_le_cyclic_sq_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a + b + c ≤ a ^ 2 / b + b ^ 2 / c + c ^ 2 / a := by
  have h1 : 2*a - b ≤ a^2/b := by
    rw [le_div_iff₀ hb]; nlinarith [sq_nonneg (a-b)]
  have h2 : 2*b - c ≤ b^2/c := by
    rw [le_div_iff₀ hc]; nlinarith [sq_nonneg (b-c)]
  have h3 : 2*c - a ≤ c^2/a := by
    rw [le_div_iff₀ ha]; nlinarith [sq_nonneg (c-a)]
  linarith

theorem geom_sum_le_card_mul_pow_of_one_le (x : ℝ) (hx : 1 ≤ x) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ (n : ℝ) * x ^ n := by
  have h := Finset.sum_le_card_nsmul (Finset.range n) (fun i => x ^ i) (x ^ n)
    (fun i hi => pow_le_pow_right₀ hx (Finset.mem_range.mp hi).le)
  rw [Finset.card_range, nsmul_eq_mul] at h
  exact h

lemma sum_inv_mul_succ_eq_aux (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = 1 - 1 / ((n : ℝ) + 1) := by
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

theorem sum_inv_mul_succ_lt_one (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) < 1 := by
  rw [sum_inv_mul_succ_eq_aux]
  have : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

theorem add_pow_succ_le_two_pow_mul_add_pow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : (a + b) ^ (n + 1) ≤ 2 ^ n * (a ^ (n + 1) + b ^ (n + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have key : (a+b)*(a^(k+1)+b^(k+1)) ≤ 2*(a^(k+1+1)+b^(k+1+1)) := by
      have h0 : 0 ≤ (a-b)*(a^(k+1)-b^(k+1)) := by
        rcases le_total a b with h|h
        · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [pow_le_pow_left₀ ha h (k+1)])
        · exact mul_nonneg (by linarith) (by linarith [pow_le_pow_left₀ hb h (k+1)])
      have e : 2*(a^(k+1+1)+b^(k+1+1)) - (a+b)*(a^(k+1)+b^(k+1)) = (a-b)*(a^(k+1)-b^(k+1)) := by ring
      linarith
    calc (a+b)^(k+1+1) = (a+b)*(a+b)^(k+1) := by ring
      _ ≤ (a+b)*(2^k*(a^(k+1)+b^(k+1))) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = 2^k*((a+b)*(a^(k+1)+b^(k+1))) := by ring
      _ ≤ 2^k*(2*(a^(k+1+1)+b^(k+1+1))) := mul_le_mul_of_nonneg_left key (by positivity)
      _ = 2^(k+1)*(a^(k+1+1)+b^(k+1+1)) := by ring

theorem abs_max_sub_max_le (a b c d : ℝ) : |max a b - max c d| ≤ max |a - c| |b - d| := by
  have h1 : |a - c| ≤ max |a - c| |b - d| := le_max_left _ _
  have h2 : |b - d| ≤ max |a - c| |b - d| := le_max_right _ _
  obtain ⟨h1a, h1b⟩ := abs_le.mp h1
  obtain ⟨h2a, h2b⟩ := abs_le.mp h2
  have m1 := le_max_left c d
  have m2 := le_max_right c d
  have m3 := le_max_left a b
  have m4 := le_max_right a b
  have e1 : max a b ≤ max c d + max |a - c| |b - d| := max_le (by linarith) (by linarith)
  have e2 : max c d ≤ max a b + max |a - c| |b - d| := max_le (by linarith) (by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem schur_inequality_degree_one (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ a * (a - b) * (a - c) + b * (b - a) * (b - c) + c * (c - a) * (c - b) := by
  have key : ∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x →
      0 ≤ x * (x - y) * (x - z) + y * (y - x) * (y - z) + z * (z - x) * (z - y) := by
    intro x y z hz hzy hyx
    have e : x * (x - y) * (x - z) + y * (y - x) * (y - z) + z * (z - x) * (z - y)
        = (x-y)^2*(x+y-z) + z*(x-z)*(y-z) := by ring
    rw [e]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (by linarith))
      (mul_nonneg (mul_nonneg hz (by linarith)) (by linarith))
  rcases le_total a b with h1|h1 <;> rcases le_total b c with h2|h2 <;> rcases le_total a c with h3|h3 <;>
  first
  | linarith [key a b c hc (by linarith) (by linarith)]
  | linarith [key a c b hb (by linarith) (by linarith)]
  | linarith [key b a c hc (by linarith) (by linarith)]
  | linarith [key b c a ha (by linarith) (by linarith)]
  | linarith [key c a b hb (by linarith) (by linarith)]
  | linarith [key c b a ha (by linarith) (by linarith)]

theorem sum_cube_le_pow_four_nat (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 3 ≤ n ^ 4 := by
  have h := Finset.sum_le_card_nsmul (Finset.range n) (fun i => i ^ 3) (n ^ 3)
    (fun i hi => Nat.pow_le_pow_left (Finset.mem_range.mp hi).le 3)
  rw [Finset.card_range, smul_eq_mul] at h
  calc ∑ i ∈ Finset.range n, i ^ 3 ≤ n * n ^ 3 := h
    _ = n ^ 4 := by ring

theorem am_gm_three_cube (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  nlinarith [mul_nonneg ha (sq_nonneg (a-b)), mul_nonneg ha (sq_nonneg (b-c)), mul_nonneg ha (sq_nonneg (c-a)),
    mul_nonneg hb (sq_nonneg (a-b)), mul_nonneg hb (sq_nonneg (b-c)), mul_nonneg hb (sq_nonneg (c-a)),
    mul_nonneg hc (sq_nonneg (a-b)), mul_nonneg hc (sq_nonneg (b-c)), mul_nonneg hc (sq_nonneg (c-a))]

theorem avg_le_sqrt_avg_sq (a b : ℝ) : (a + b) / 2 ≤ Real.sqrt ((a ^ 2 + b ^ 2) / 2) := by
  have h2 : ((a + b) / 2) ^ 2 ≤ (a ^ 2 + b ^ 2) / 2 := by
    nlinarith [sq_nonneg (a - b)]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt h2)

theorem sqrt_succ_le_sqrt_add_one (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (x + 1) ≤ Real.sqrt x + 1 := by
  rw [Real.sqrt_le_iff]
  have h1 := Real.sq_sqrt hx
  have h2 := Real.sqrt_nonneg x
  exact ⟨by linarith, by nlinarith⟩

theorem central_binom_le_four_pow (n : ℕ) : (2 * n).choose n ≤ 4 ^ n := by
  have h := Nat.sum_range_choose (2 * n)
  have h2 : (2 * n).choose n ≤ ∑ i ∈ Finset.range (2 * n + 1), (2 * n).choose i :=
    Finset.single_le_sum (f := fun i => (2 * n).choose i) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  rw [h] at h2
  calc (2 * n).choose n ≤ 2 ^ (2 * n) := h2
    _ = 4 ^ n := by rw [pow_mul]; norm_num

theorem two_mul_alt_sum_le_sum_sq_three (x y z : ℝ) : 2 * x * y + 2 * y * z - 2 * x * z ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
  nlinarith [sq_nonneg (x - y + z)]

theorem sq_sum_sq_three_le_three_mul_fourth (a b c : ℝ) : (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 ≤ 3 * (a ^ 4 + b ^ 4 + c ^ 4) := by
  nlinarith [sq_nonneg (a^2 - b^2), sq_nonneg (b^2 - c^2), sq_nonneg (c^2 - a^2)]

lemma sum_cube_closed_form_aux (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (i : ℝ) ^ 3 = ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem pow_four_div_four_le_sum_cubes (n : ℕ) : (n : ℝ) ^ 4 / 4 ≤ ∑ i ∈ Finset.range (n + 1), (i : ℝ) ^ 3 := by
  rw [sum_cube_closed_form_aux]
  have hn : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have e : ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ 2 - (n : ℝ) ^ 4 / 4 = (n : ℝ) ^ 2 * (2 * (n : ℝ) + 1) / 4 := by ring
  have : 0 ≤ (n : ℝ) ^ 2 * (2 * (n : ℝ) + 1) / 4 := by positivity
  linarith

theorem one_add_pow_le_exp_mul (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : (1 + x) ^ n ≤ Real.exp ((n : ℝ) * x) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) n

theorem two_mul_floor_half_le_floor (x : ℝ) : 2 * Int.floor (x / 2) ≤ Int.floor x := by
  rw [Int.le_floor]
  push_cast
  linarith [Int.floor_le (x / 2)]

theorem three_quarters_sq_add_le_sq_add_mul_add_sq (x y : ℝ) : 3 / 4 * (x + y) ^ 2 ≤ x ^ 2 + x * y + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

theorem pow_succ_add_pow_succ_le_add_pow_succ (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : a ^ (n + 1) + b ^ (n + 1) ≤ (a + b) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : 0 ≤ a * b^(k+1) := by positivity
    have h2 : 0 ≤ b * a^(k+1) := by positivity
    have e : (a+b)*(a^(k+1)+b^(k+1)) = a^(k+1+1) + b^(k+1+1) + a*b^(k+1) + b*a^(k+1) := by ring
    calc a^(k+1+1) + b^(k+1+1) ≤ (a+b)*(a^(k+1)+b^(k+1)) := by linarith
      _ ≤ (a+b)*(a+b)^(k+1) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (a+b)^(k+1+1) := by ring

end Inequalities
