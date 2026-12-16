import Mathlib

namespace Inequalities

theorem add_inv_le_neg_two (x : ℝ) (hx : x < 0) : x + 1 / x ≤ -2 := by
  have := (div_le_iff_of_neg hx).2 (by nlinarith [sq_nonneg (x+1)] : (-2-x)*x ≤ 1)
  linarith

theorem two_pow_mul_factorial_le_factorial_two_mul (n : ℕ) : 2 ^ n * n.factorial ≤ (2 * n).factorial := Nat.two_pow_mul_factorial_le_factorial_two_mul n

theorem abs_sum_sub_sum_le_sum_abs_sub (a b : ℕ → ℝ) (n : ℕ) : |∑ i ∈ Finset.range n, a i - ∑ i ∈ Finset.range n, b i| ≤ ∑ i ∈ Finset.range n, |a i - b i| := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

theorem abs_cube_sub_eight_le (x : ℝ) (h : |x - 2| < 1) : |x ^ 3 - 8| ≤ 19 * |x - 2| := by
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have hq : x^2+2*x+4 ≤ 19 := by nlinarith
  rw [show x^3 - 8 = (x-2)*(x^2+2*x+4) by ring, abs_mul,
    abs_of_nonneg (by nlinarith [sq_nonneg (x+1)] : (0:ℝ) ≤ x^2+2*x+4)]
  linarith [mul_le_mul_of_nonneg_left hq (abs_nonneg (x-2))]

theorem exp_neg_le_inv_one_add (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  rw [Real.exp_neg, ← one_div]
  gcongr
  linarith [Real.add_one_le_exp x]

theorem floor_mul_floor_le_floor_mul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : Int.floor x * Int.floor y ≤ Int.floor (x * y) := by
  rw [Int.le_floor]
  push_cast
  exact mul_le_mul (Int.floor_le x) (Int.floor_le y) (by exact_mod_cast Int.floor_nonneg.mpr hy) hx

theorem convex_combination_sq_le (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t * a + (1 - t) * b) ^ 2 ≤ t * a ^ 2 + (1 - t) * b ^ 2 := by
  nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg (a - b))]

theorem floor_sub_floor_le_floor_sub_add_one (x y : ℝ) : Int.floor x - Int.floor y ≤ Int.floor (x - y) + 1 := by
  have := Int.le_floor_add_floor (x - y) y
  rw [sub_add_cancel] at this
  omega

theorem abs_div_one_add_sq_le_half (x : ℝ) : |x / (1 + x ^ 2)| ≤ 1 / 2 := by
  rw [abs_div, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x, le_abs_self (1 + x ^ 2)]

theorem abs_cube_sub_three_mul_le_two (x : ℝ) (h : |x| ≤ 1) : |x ^ 3 - 3 * x| ≤ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x-1), sq_nonneg (x+1)]

theorem cube_le_cube_of_le (x y : ℝ) (h : x ≤ y) : x ^ 3 ≤ y ^ 3 := (Odd.strictMono_pow ⟨1, rfl⟩).monotone h

theorem mixed_fourth_le_sum_fourth (a b : ℝ) : a ^ 3 * b + a * b ^ 3 ≤ a ^ 4 + b ^ 4 := by
  nlinarith [sq_nonneg (a^2-b^2), sq_nonneg (a^2-a*b), sq_nonneg (a*b-b^2)]

theorem min_le_sqrt_mul_le_max (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : min a b ≤ Real.sqrt (a * b) ∧ Real.sqrt (a * b) ≤ max a b := by
  rcases le_total a b with h | h <;> simp only [h, min_eq_left, min_eq_right, max_eq_left, max_eq_right] <;>
    exact ⟨le_trans (le_abs_self _) (Real.abs_le_sqrt (by nlinarith)), Real.sqrt_le_iff.2 ⟨by assumption, by nlinarith⟩⟩

theorem div_two_add_div_three_add_div_six_le (n : ℕ) : n / 2 + n / 3 + n / 6 ≤ n := by
  omega

theorem sum_le_cyclic_sq_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a + b + c ≤ a ^ 2 / b + b ^ 2 / c + c ^ 2 / a := by
  have h : ∀ x y : ℝ, 0 < y → 2*x - y ≤ x^2/y := fun x y h => by
    rw [le_div_iff₀ h]; nlinarith [sq_nonneg (x-y)]
  linarith [h a b hb, h b c hc, h c a ha]

theorem geom_sum_le_card_mul_pow_of_one_le (x : ℝ) (hx : 1 ≤ x) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ (n : ℝ) * x ^ n := by simpa using Finset.sum_le_card_nsmul (Finset.range n) (x ^ ·) (x ^ n) fun i hi => pow_le_pow_right₀ hx (Finset.mem_range.mp hi).le

lemma sum_inv_mul_succ_eq_aux (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem sum_inv_mul_succ_lt_one (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) < 1 := by
  rw [sum_inv_mul_succ_eq_aux]
  exact sub_lt_self _ (by positivity)

theorem add_pow_succ_le_two_pow_mul_add_pow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : (a + b) ^ (n + 1) ≤ 2 ^ n * (a ^ (n + 1) + b ^ (n + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h0 : 0 ≤ (a-b)*(a^(k+1)-b^(k+1)) := by
      rcases le_total a b with h|h
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [pow_le_pow_left₀ ha h (k+1)])
      · exact mul_nonneg (by linarith) (by linarith [pow_le_pow_left₀ hb h (k+1)])
    linear_combination mul_le_mul_of_nonneg_left ih (add_nonneg ha hb) + mul_nonneg (pow_nonneg (zero_le_two (α := ℝ)) k) h0

theorem abs_max_sub_max_le (a b c d : ℝ) : |max a b - max c d| ≤ max |a - c| |b - d| := abs_max_sub_max_le_max a b c d

theorem schur_inequality_degree_one (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ a * (a - b) * (a - c) + b * (b - a) * (b - c) + c * (c - a) * (c - b) := by
  have key : ∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x →
      0 ≤ x * (x - y) * (x - z) + y * (y - x) * (y - z) + z * (z - x) * (z - y) :=
    fun x y z hz hzy hyx => by
      nlinarith [mul_nonneg (mul_nonneg hz (sub_nonneg.2 (hzy.trans hyx))) (sub_nonneg.2 hzy),
        mul_nonneg (sq_nonneg (x-y)) (by linarith : (0:ℝ) ≤ x+y-z)]
  rcases le_total a b with h1|h1 <;> rcases le_total b c with h2|h2 <;> rcases le_total a c with h3|h3 <;>
  first
  | linarith [key a b c hc (by linarith) (by linarith)]
  | linarith [key a c b hb (by linarith) (by linarith)]
  | linarith [key b a c hc (by linarith) (by linarith)]
  | linarith [key b c a ha (by linarith) (by linarith)]
  | linarith [key c a b hb (by linarith) (by linarith)]
  | linarith [key c b a ha (by linarith) (by linarith)]

theorem sum_cube_le_pow_four_nat (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 3 ≤ n ^ 4 := by
  calc _ ≤ (Finset.range n).card • n ^ 3 := Finset.sum_le_card_nsmul _ _ _ fun i hi => Nat.pow_le_pow_left (Finset.mem_range.mp hi).le 3
    _ = n ^ 4 := by rw [Finset.card_range, smul_eq_mul]; ring

theorem am_gm_three_cube (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a), ha, hb, hc]

theorem avg_le_sqrt_avg_sq (a b : ℝ) : (a + b) / 2 ≤ Real.sqrt ((a ^ 2 + b ^ 2) / 2) := (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (a - b)]))

theorem sqrt_succ_le_sqrt_add_one (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (x + 1) ≤ Real.sqrt x + 1 := by
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]⟩

theorem central_binom_le_four_pow (n : ℕ) : (2 * n).choose n ≤ 4 ^ n := (Nat.choose_le_two_pow _ _).trans (by rw [pow_mul]; norm_num)

theorem two_mul_alt_sum_le_sum_sq_three (x y z : ℝ) : 2 * x * y + 2 * y * z - 2 * x * z ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
  nlinarith [sq_nonneg (x - y + z)]

theorem sq_sum_sq_three_le_three_mul_fourth (a b c : ℝ) : (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 ≤ 3 * (a ^ 4 + b ^ 4 + c ^ 4) := by
  nlinarith [sq_nonneg (a^2 - b^2), sq_nonneg (b^2 - c^2), sq_nonneg (c^2 - a^2)]

lemma sum_cube_closed_form_aux (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (i : ℝ) ^ 3 = ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ 2 := by
  induction n <;> simp_all [Finset.sum_range_succ]; ring

theorem pow_four_div_four_le_sum_cubes (n : ℕ) : (n : ℝ) ^ 4 / 4 ≤ ∑ i ∈ Finset.range (n + 1), (i : ℝ) ^ 3 := by
  rw [sum_cube_closed_form_aux]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (n : ℝ)), sq_nonneg (n : ℝ)]

theorem one_add_pow_le_exp_mul (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : (1 + x) ^ n ≤ Real.exp ((n : ℝ) * x) := Real.exp_nat_mul x n ▸ pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) n

theorem two_mul_floor_half_le_floor (x : ℝ) : 2 * Int.floor (x / 2) ≤ Int.floor x := by
  rw [Int.le_floor]
  push_cast
  linarith [Int.floor_le (x / 2)]

theorem three_quarters_sq_add_le_sq_add_mul_add_sq (x y : ℝ) : 3 / 4 * (x + y) ^ 2 ≤ x ^ 2 + x * y + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

theorem pow_succ_add_pow_succ_le_add_pow_succ (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : a ^ (n + 1) + b ^ (n + 1) ≤ (a + b) ^ (n + 1) := pow_add_pow_le ha hb n.succ_ne_zero

end Inequalities
