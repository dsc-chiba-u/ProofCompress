import Mathlib

namespace Inequalities

theorem two_mul_le_sq_add_sq' (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

theorem am_gm_two_sqrt (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a * b) ≤ (a + b) / 2 := by
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith [two_mul_le_sq_add_sq' a b]

theorem abs_add_three_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := abs_add_three a b c

theorem sq_le_two_pow_of_four_le (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => nlinarith [pow_succ 2 n]

theorem two_pow_le_factorial_succ (n : ℕ) : 2 ^ n ≤ (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ (n+1), pow_succ']
    exact Nat.mul_le_mul (by omega) ih

theorem wsum_sq_nonneg {x y z : ℝ} (a b c : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ x*(b-c)^2 + y*(c-a)^2 + z*(a-b)^2 := by
  positivity

theorem nesbitt_inequality (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 / 2 ≤ a / (b + c) + b / (c + a) + c / (a + b) := by
  rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [wsum_sq_nonneg a b c (add_pos hb hc).le (add_pos hc ha).le (add_pos ha hb).le]

theorem L (a b : ℝ) : a * b * 4 ≤ (a + b) ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem add_mul_inv_add_inv_ge_four (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 ≤ (a + b) * (1 / a + 1 / b) := by
  rw [div_add_div _ _ ha.ne' hb.ne', mul_div_assoc', le_div_iff₀ (mul_pos ha hb)]
  nlinarith [L a b]

theorem sqrt_add_le_add_sqrt (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]⟩

theorem sqrt_le_half_add_one (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ≤ (x + 1) / 2 := by nlinarith [two_mul_le_sq_add_sq' (Real.sqrt x) 1, Real.sq_sqrt hx]

theorem one_sub_inv_le_log (x : ℝ) (hx : 0 < x) : 1 - 1 / x ≤ Real.log x := by simpa [one_div] using Real.one_sub_inv_le_log_of_pos hx

theorem G (a b : ℤ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := two_mul_le_add_sq a b

theorem four_mul_le_add_sq_nat (a b : ℕ) : 4 * a * b ≤ (a + b) ^ 2 := by nlinarith [G a b]

theorem factorial_le_pow_self (n : ℕ) : n.factorial ≤ n ^ n := Nat.factorial_le_pow n

theorem choose_le_two_pow_self (n k : ℕ) : n.choose k ≤ 2 ^ n := Nat.choose_le_two_pow n k

theorem sum_range_sq_le_cube_nat (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [Nat.zero_le n, Nat.zero_le (n^2)]

theorem arith_mean_le_quadratic_mean (a b : ℝ) : (a + b) / 2 ≤ Real.sqrt ((a ^ 2 + b ^ 2) / 2) := (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [two_mul_le_sq_add_sq' a b]))

theorem pow_succ_lt_pow_of_lt_one (x : ℝ) (h0 : 0 < x) (h1 : x < 1) (n : ℕ) : x ^ (n + 1) < x ^ n := pow_succ x n ▸ mul_lt_of_lt_one_right (pow_pos h0 n) h1

theorem one_sub_inv_le_of_exp_eq (y t : ℝ) (h : Real.exp y = t) : 1 - 1 / t ≤ y := by
  subst h; rw [one_div, ← Real.exp_neg]; linarith [Real.add_one_le_exp (-y)]

theorem exp_le_inv_one_sub (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  rw [le_one_div (Real.exp_pos x) (by linarith)]; linarith [one_sub_inv_le_of_exp_eq x _ rfl]

theorem sin_mul_cos_le_half (x : ℝ) : Real.sin x * Real.cos x ≤ 1 / 2 := by
  nlinarith [sq_nonneg (Real.sin x - Real.cos x), Real.sin_sq_add_cos_sq x]

theorem min_le_avg_and_avg_le_max (a b : ℝ) : min a b ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ max a b := ⟨by linarith [min_le_left a b, min_le_right a b], by linarith [le_max_left a b, le_max_right a b]⟩

theorem quartic_minus_linear_nonneg (x : ℝ) : 0 ≤ x ^ 4 - 4 * x + 3 := by nlinarith [sq_nonneg (x^2-1), sq_nonneg (x-1)]

theorem am_gm_three (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : a * b * c ≤ ((a + b + c) / 3) ^ 3 := by
  nlinarith [L a b, L b c, L c a]

theorem abs_div_one_add_sq_le_half (x : ℝ) : |x / (1 + x ^ 2)| ≤ 1 / 2 := by
  rw [abs_div, div_le_iff₀ (by positivity)]
  nlinarith [two_mul_le_sq_add_sq' |x| 1, sq_abs x, le_abs_self (1 + x ^ 2)]

theorem add_div_one_add_le_sum_div (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) / (1 + a + b) ≤ a / (1 + a) + b / (1 + b) := by
  rw [add_div]
  exact add_le_add (div_le_div_of_nonneg_left ha (by linarith) (by linarith)) (div_le_div_of_nonneg_left hb (by linarith) (by linarith))

theorem sq_sum_four_le (a b c d : ℝ) : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a + b - c - d), sq_nonneg (a - b + c - d), sq_nonneg (a - b - c + d)]

theorem mixed_fourth_le_sum_fourth (a b : ℝ) : a ^ 3 * b + a * b ^ 3 ≤ a ^ 4 + b ^ 4 := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a+b)]

theorem three_mul_pairwise_le_sq_sum (a b c : ℝ) : 3 * (a * b + b * c + c * a) ≤ (a + b + c) ^ 2 := by
  nlinarith [two_mul_le_sq_add_sq' a b, two_mul_le_sq_add_sq' b c, two_mul_le_sq_add_sq' c a]

theorem choose_le_pow_self (n k : ℕ) : n.choose k ≤ n ^ k := (Nat.choose_le_descFactorial n k).trans (Nat.descFactorial_le_pow n k)

theorem central_binom_le_four_pow (n : ℕ) : Nat.choose (2 * n) n ≤ 4 ^ n := (Nat.choose_le_two_pow _ _).trans (by rw [pow_mul]; norm_num)

theorem two_mul_add_one_le_three_pow (n : ℕ) : 2 * n + 1 ≤ 3 ^ n := by
  induction n <;> simp [pow_succ] at * <;> omega

theorem one_sub_pow_mul_one_add_mul_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : (1 - x) ^ n * (1 + (n : ℝ) * x) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [pow_succ]
    nlinarith [mul_nonneg (pow_nonneg (sub_nonneg.2 h1) k) (mul_nonneg (by positivity : (0:ℝ) ≤ k+1) (sq_nonneg x))]

theorem two_mul_sub_le_sq_div (a b : ℝ) (hb : 0 < b) : 2 * a - b ≤ a ^ 2 / b := by
  rw [le_div_iff₀ hb]
  nlinarith [two_mul_le_sq_add_sq' a b]

theorem titu_two_terms (a b x y : ℝ) (hx : 0 < x) (hy : 0 < y) : (a + b) ^ 2 / (x + y) ≤ a ^ 2 / x + b ^ 2 / y := by
  rw [div_add_div _ _ hx.ne' hy.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (a*y-b*x), mul_pos hx hy]

theorem harmonic_le_geometric_mean (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 * a * b / (a + b) ≤ Real.sqrt (a * b) := by
  have hs := Real.sqrt_nonneg (a * b)
  have hss := Real.mul_self_sqrt (mul_pos ha hb).le
  have h : √(a * b) ≤ (a + b) / 2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [L a b]⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h hs]

theorem sq_mul_one_sub_le_four_div_27 (x : ℝ) (hx : 0 ≤ x) : x ^ 2 * (1 - x) ≤ 4 / 27 := by
  nlinarith [mul_nonneg hx (sq_nonneg (x-2/3)), sq_nonneg (x-2/3)]

theorem abs_chebyshev_three_le_one (x : ℝ) (hx : |x| ≤ 1) : |4 * x ^ 3 - 3 * x| ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  exact abs_le.mpr ⟨by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ x + 1) (sq_nonneg (2*x-1))], by nlinarith [mul_nonneg (sub_nonneg.2 h2) (sq_nonneg (2*x+1))]⟩

theorem sum_range_sq_le_cube_div_three (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 / 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]

theorem two_mul_le_sq_add_sq_nat (a b : ℕ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by exact_mod_cast G a b

theorem add_inv_le_sq_add_inv_sq (x : ℝ) (hx : 0 < x) : x + 1 / x ≤ x ^ 2 + 1 / x ^ 2 := by
  have hy : 0 < 1 / x := by positivity
  have hxy : x * (1 / x) = 1 := by field_simp
  rw [← one_div_pow]
  generalize 1 / x = y at hy hxy ⊢
  nlinarith [mul_nonneg hy.le (sq_nonneg (x - 1)), sq_nonneg (x - 1), sq_nonneg (y - 1)]

theorem log_le_two_mul_sqrt_sub_one (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * (Real.sqrt x - 1) := by linarith [Real.log_sqrt hx.le, Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)]

theorem one_sub_sq_le_inv_one_add_sq (x : ℝ) : 1 - x ^ 2 ≤ 1 / (1 + x ^ 2) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x^2)]

theorem sum_geometric_half_lt_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i < 2 := by
  have := pow_pos (by norm_num : (0:ℝ) < 1/2) n
  rw [geom_sum_eq (by norm_num), div_lt_iff_of_neg (by norm_num)]
  linarith

theorem sum_two_pow_lt_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := by
  induction n <;> simp [Finset.sum_range_succ, pow_succ] at * <;> omega

theorem le_fib_succ (n : ℕ) : n ≤ Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : Nat.fib (n+1+1) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
    rcases n with _ | m
    · simp
    · have : 0 < Nat.fib (m+1) := Nat.fib_pos.mpr (by omega)
      omega

theorem cyclic_sq_mul_le_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : a ^ 2 * b + b ^ 2 * c + c ^ 2 * a ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem abs_sub_le_abs_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  rw [abs_sub_le_iff]
  constructor <;> linarith [le_abs_self a, neg_abs_le b, neg_abs_le a, le_abs_self b]

theorem le_sqrt_self_of_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ≤ Real.sqrt x := (Real.le_sqrt h0 h0).2 (by nlinarith)

theorem cube_mean_le_mean_cube (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : ((a + b) / 2) ^ 3 ≤ (a ^ 3 + b ^ 3) / 2 := by
  nlinarith [L a b]

theorem div_one_add_le_log_one_add (x : ℝ) (hx : -1 < x) : x / (1 + x) ≤ Real.log (1 + x) := by
  have h : 0 < 1 + x := by linarith
  convert Real.one_sub_inv_le_log_of_pos h using 1
  field_simp [h.ne'] <;> ring

theorem two_mul_sum_range_le_sq_nat (n : ℕ) : 2 * ∑ i ∈ Finset.range n, i ≤ n ^ 2 := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> nlinarith

theorem two_mul_sq_le_pow_four_add_one (x : ℝ) : 2 * x ^ 2 ≤ x ^ 4 + 1 := by
  nlinarith [sq_nonneg (x ^ 2 - 1)]

theorem sq_add_sq_ge_half_sq_sum (a b : ℝ) : (a + b) ^ 2 / 2 ≤ a ^ 2 + b ^ 2 := by
  nlinarith [two_mul_le_sq_add_sq' a b]

theorem cyclic_four_sum_le_sum_sq (a b c d : ℝ) : a * b + b * c + c * d + d * a ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  nlinarith [two_mul_le_sq_add_sq' a b, two_mul_le_sq_add_sq' b c, two_mul_le_sq_add_sq' c d, two_mul_le_sq_add_sq' d a]

theorem abs_sub_le_max_of_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |a - b| ≤ max a b := by
  rw [abs_le]
  constructor <;> linarith [le_max_left a b, le_max_right a b]

theorem exp_mul_add_one_sub_le (a b : ℝ) : Real.exp a * (b - a + 1) ≤ Real.exp b := by
  calc Real.exp a * (b - a + 1) ≤ Real.exp a * Real.exp (b - a) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (b - a)]) (Real.exp_pos a).le
    _ = Real.exp b := by rw [← Real.exp_add]; ring_nf

theorem exp_one_mul_le_exp (x : ℝ) : Real.exp 1 * x ≤ Real.exp x := by
  linarith [exp_mul_add_one_sub_le 1 x]

theorem log_succ_le_sum_inv (n : ℕ) : Real.log ((n : ℝ) + 1) ≤ ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have := Real.log_le_sub_one_of_pos (x := ((k:ℝ)+1+1)/((k:ℝ)+1)) (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at this
    have e : ((k:ℝ)+1+1)/((k:ℝ)+1) - 1 = 1/((k:ℝ)+1) := by
      first
        | (field_simp; ring)
        | field_simp
    push_cast
    linarith

theorem factorial_mul_choose_le_pow (n k : ℕ) : k.factorial * n.choose k ≤ n ^ k := Nat.descFactorial_eq_factorial_mul_choose n k ▸ Nat.descFactorial_le_pow n k

theorem cube_sum_le_nine_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b + c) ^ 3 ≤ 9 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (a-c)]

theorem two_mul_sum_le_sum_sq_add_three (a b c : ℝ) : 2 * (a + b + c) ≤ a ^ 2 + b ^ 2 + c ^ 2 + 3 := by
  nlinarith [two_mul_le_sq_add_sq' a 1, two_mul_le_sq_add_sq' b 1, two_mul_le_sq_add_sq' c 1]

theorem sum_mul_le_sum_sq_three (x y z : ℝ) : x * y + y * z + z * x ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]

theorem prod_mul_sum_le_sum_pow_four (x y z : ℝ) : x * y * z * (x + y + z) ≤ x ^ 4 + y ^ 4 + z ^ 4 := by
  nlinarith [sum_mul_le_sum_sq_three (x*y) (y*z) (z*x), sum_mul_le_sum_sq_three (x^2) (y^2) (z^2)]

theorem log_add_log_le_two_log_avg (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : Real.log a + Real.log b ≤ 2 * Real.log ((a + b) / 2) := by
  rw [← Real.log_mul ha.ne' hb.ne', ← Real.log_rpow (by positivity : (0:ℝ) < (a+b)/2), Real.rpow_two]
  exact Real.log_le_log (by positivity) (by nlinarith [L a b])

theorem abs_sin_add_cos_le_sqrt_two (x : ℝ) : |Real.sin x + Real.cos x| ≤ Real.sqrt 2 := by
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (Real.sin x - Real.cos x), Real.sin_sq_add_cos_sq x]

theorem sq_div_two_le_sum_range_succ (n : ℕ) : (n : ℝ) ^ 2 / 2 ≤ ∑ i ∈ Finset.range n, ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [ih]

theorem fib_lt_two_pow (n : ℕ) : Nat.fib n < 2 ^ n := by
  refine Nat.twoStepInduction (by simp) (by simp) (fun n h1 h2 => ?_) n
  rw [Nat.fib_add_two, pow_succ, pow_succ]
  rw [pow_succ] at h2
  omega

theorem max_le_abs_add_abs (a b : ℝ) : max a b ≤ |a| + |b| := by apply max_le <;> linarith [le_abs_self a, abs_nonneg b, le_abs_self b, abs_nonneg a]

theorem min_le_sqrt_mul_le_max (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : min a b ≤ Real.sqrt (a * b) ∧ Real.sqrt (a * b) ≤ max a b := ⟨(Real.sqrt_mul_self (le_min ha hb)).symm.le.trans (Real.sqrt_le_sqrt (mul_le_mul (min_le_left a b) (min_le_right a b) (le_min ha hb) ha)), (Real.sqrt_le_sqrt (mul_le_mul (le_max_left a b) (le_max_right a b) hb (ha.trans (le_max_left a b)))).trans (Real.sqrt_mul_self (ha.trans (le_max_left a b))).le⟩

theorem div_lt_add_div_add_of_lt (a b c : ℝ) (ha : 0 ≤ a) (hab : a < b) (hc : 0 < c) : a / b < (a + c) / (b + c) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_lt_mul_of_pos_right hab hc]

theorem nine_div_sum_le_sum_inv (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 9 / (a + b + c) ≤ 1 / a + 1 / b + 1 / c := by
  rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [wsum_sq_nonneg a b c ha.le hb.le hc.le]

theorem floor_add_bounds (x y : ℝ) : ⌊x⌋ + ⌊y⌋ ≤ ⌊x + y⌋ ∧ ⌊x + y⌋ ≤ ⌊x⌋ + ⌊y⌋ + 1 := ⟨Int.le_floor_add x y, by have := Int.le_floor_add_floor x y; omega⟩

theorem four_pow_le_mul_central_binom (n : ℕ) : 4 ^ n ≤ (2 * n + 1) * Nat.choose (2 * n) n := Nat.four_pow_le_two_mul_add_one_mul_central_binom n

theorem sq_le_factorial_of_four_le (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ]
    nlinarith [Nat.mul_le_mul_left (n+1) (le_trans (by nlinarith : n + 1 ≤ n^2) ih)]

theorem sum_inv_succ_le_card (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ≤ (n : ℝ) := by
  simpa using Finset.sum_le_card_nsmul (Finset.range n) (fun i : ℕ => (1:ℝ)/((i:ℝ)+1)) 1 fun i _ => by
    rw [div_le_one (by positivity)]; simp

theorem convex_comb_sq_le (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t * a + (1 - t) * b) ^ 2 ≤ t * a ^ 2 + (1 - t) * b ^ 2 := by nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (a - b))]

theorem cauchy_schwarz_three_dim (a b c d e f : ℝ) : (a * d + b * e + c * f) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) * (d ^ 2 + e ^ 2 + f ^ 2) := by
  nlinarith [sq_nonneg (a * e - b * d), sq_nonneg (a * f - c * d), sq_nonneg (b * f - c * e)]

theorem sum_sq_mul_sq_le_sum_pow_four (a b c : ℝ) : a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2 ≤ a ^ 4 + b ^ 4 + c ^ 4 := by
  nlinarith [sum_mul_le_sum_sq_three (a^2) (b^2) (c^2)]

theorem sq_div_one_add_pow_four_le_half (x : ℝ) : x ^ 2 / (1 + x ^ 4) ≤ 1 / 2 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [two_mul_le_sq_add_sq' (x ^ 2) 1]

theorem cube_mul_one_sub_le (x : ℝ) : x ^ 3 * (1 - x) ≤ 27 / 256 := by nlinarith [sq_nonneg ((x-3/4)*(x+1/4)), sq_nonneg (x-3/4)]

theorem two_pow_le_central_binom (n : ℕ) : 2 ^ n ≤ Nat.choose (2 * n) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [← Nat.centralBinom_eq_two_mul_choose] at *
    have h := Nat.succ_mul_centralBinom_succ n
    rw [pow_succ]
    nlinarith [Nat.zero_le n, ih]

theorem one_add_pow_le_one_add_mul_two_pow_sub_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : (1 + x) ^ n ≤ 1 + ((2 : ℝ) ^ n - 1) * x := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h2 : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
    rw [pow_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : (0:ℝ) ≤ 1+x), mul_nonneg (mul_nonneg (sub_nonneg.2 h2) h0) (sub_nonneg.2 h1)]

theorem fourth_power_mean_le (a b : ℝ) : ((a + b) / 2) ^ 4 ≤ (a ^ 4 + b ^ 4) / 2 := by
  nlinarith [two_mul_le_sq_add_sq' (a ^ 2) (b ^ 2), two_mul_le_sq_add_sq' ((a - b) ^ 2) 0]

theorem abs_add_abs_le_abs_add_add_abs_sub (a b : ℝ) : |a| + |b| ≤ |a + b| + |a - b| := by
  rcases abs_cases a with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
  rcases abs_cases b with ⟨h2, -⟩ | ⟨h2, -⟩ <;>
  linarith [le_abs_self (a+b), neg_abs_le (a+b), le_abs_self (a-b), neg_abs_le (a-b)]

theorem sqrt_sq_add_sq_le_abs_add_abs (a b : ℝ) : Real.sqrt (a ^ 2 + b ^ 2) ≤ |a| + |b| := by
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [sq_abs a, sq_abs b, mul_nonneg (abs_nonneg a) (abs_nonneg b)]⟩

theorem inv_two_mul_sqrt_succ_le (x : ℝ) (hx : 0 ≤ x) : 1 / (2 * Real.sqrt (x + 1)) ≤ Real.sqrt (x + 1) - Real.sqrt x := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt (x + 1) - Real.sqrt x), Real.sq_sqrt hx, Real.sq_sqrt (by linarith : (0:ℝ) ≤ x + 1)]

theorem exp_avg_le_avg_exp (a b : ℝ) : Real.exp ((a + b) / 2) ≤ (Real.exp a + Real.exp b) / 2 := by
  nlinarith [exp_mul_add_one_sub_le ((a + b) / 2) a, exp_mul_add_one_sub_le ((a + b) / 2) b]

theorem quarter_le_sin_pow_six_add_cos_pow_six (x : ℝ) : 1 / 4 ≤ Real.sin x ^ 6 + Real.cos x ^ 6 := by
  rw [show Real.cos x ^ 6 = (1 - Real.sin x ^ 2) ^ 3 by rw [← Real.sin_sq_add_cos_sq x]; ring]
  nlinarith [sq_nonneg (Real.sin x ^ 2 - 1 / 2)]

theorem nat_two_mul_div_two_bounds (n : ℕ) : 2 * (n / 2) ≤ n ∧ n ≤ 2 * (n / 2) + 1 := by omega

theorem sq_add_le_two_mul_sq_add_sq_nat (a b : ℕ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [G a b]

theorem min_le_harmonic_le_max (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : min a b ≤ 2 * a * b / (a + b) ∧ 2 * a * b / (a + b) ≤ max a b := by
  have hab : 0 < a + b := by linarith
  have := wsum_sq_nonneg a b b ha.le hb.le hb.le
  rcases le_total a b with h | h <;> simp only [min_eq_left, max_eq_right, min_eq_right, max_eq_left, h, le_div_iff₀ hab, div_le_iff₀ hab] <;> constructor <;> nlinarith

theorem pairwise_sum_le_third_of_sum_one (a b c : ℝ) (h : a + b + c = 1) : a * b + b * c + c * a ≤ 1 / 3 := by nlinarith [sum_mul_le_sum_sq_three a b c]

theorem two_le_abs_add_inv (x : ℝ) (hx : x ≠ 0) : 2 ≤ |x + 1 / x| := by
  rw [show x + 1/x = (x^2+1)/x by field_simp <;> ring, abs_div, le_div_iff₀ (abs_pos.2 hx), abs_of_pos (by positivity : (0:ℝ) < x^2+1)]
  nlinarith [sq_abs x, sq_nonneg (|x| - 1)]

theorem prod_sub_le_mul_of_nonneg (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b - c) * (b + c - a) * (c + a - b) ≤ a * b * c := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;> rcases le_total a c with h3 | h3 <;>
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3),
    mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3),
    sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (a-c)]

theorem mul_le_quarter_of_add_eq_one (x y : ℝ) (h : x + y = 1) : x * y ≤ 1 / 4 := by nlinarith [two_mul_le_sq_add_sq' x y]

theorem two_le_add_of_mul_eq_one (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (h : x * y = 1) : 2 ≤ x + y := by
  nlinarith [L x y]

theorem log_one_add_inv_le_inv (n : ℕ) (hn : 0 < n) : Real.log (1 + 1 / (n : ℝ)) ≤ 1 / (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1 + 1 / (n : ℝ))]

theorem inv_succ_le_log_one_add_inv (n : ℕ) (hn : 0 < n) : 1 / ((n : ℝ) + 1) ≤ Real.log (1 + 1 / (n : ℝ)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h := Real.one_sub_inv_le_log_of_pos (x := 1 + 1/(n:ℝ)) (by positivity)
  have : 1 - (1 + 1/(n:ℝ))⁻¹ = 1/((n:ℝ)+1) := by
    have := hn'.ne'
    have : (n:ℝ) + 1 ≠ 0 := by positivity
    field_simp <;> ring
  linarith

theorem abs_sqrt_sub_sqrt_le_sqrt_abs_sub (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  apply Real.abs_le_sqrt
  have := Real.sq_sqrt ha
  have := Real.sq_sqrt hb
  rcases le_total (Real.sqrt a) (Real.sqrt b) with h | h <;>
    nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, le_abs_self (a - b), neg_abs_le (a - b)]

theorem floor_mul_floor_le_floor_mul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : ⌊x⌋ * ⌊y⌋ ≤ ⌊x * y⌋ := Int.le_floor.2 (by push_cast; exact mul_le_mul (Int.floor_le x) (Int.floor_le y) (Int.cast_nonneg (Int.floor_nonneg.2 hy)) hx)

theorem nat_add_div_le_add_div_add_one (a b c : ℕ) : (a + b) / c ≤ a / c + b / c + 1 := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  rw [Nat.add_div hc]
  split_ifs <;> omega

theorem sum_range_succ_le_sq_nat (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) ≤ n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith

theorem pow_three_halves_le_fib (n : ℕ) : (3 / 2 : ℝ) ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  have h : ∀ n : ℕ, (3/2:ℝ)^n ≤ Nat.fib (n+2) ∧ (3/2:ℝ)^(n+1) ≤ Nat.fib (n+3) := by
    intro n
    induction n with
    | zero => norm_num [show Nat.fib 2 = 1 by decide, show Nat.fib 3 = 2 by decide]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show Nat.fib (k+1+3) = _ from Nat.fib_add_two (n := k+2)]
      push_cast
      have := ih.1
      have := ih.2
      have := pow_nonneg (by norm_num : (0:ℝ) ≤ 3/2) k
      simp only [pow_succ] at *
      linarith
  exact (h n).1

theorem lcm_le_mul_nat (a b : ℕ) : Nat.lcm a b ≤ a * b := Nat.div_le_self _ _

theorem two_mul_factorial_le_factorial_succ (n : ℕ) (hn : 1 ≤ n) : 2 * n.factorial ≤ (n + 1).factorial := Nat.mul_le_mul_right _ (by omega)

theorem succ_sq_le_two_mul_sq (n : ℕ) (hn : 3 ≤ n) : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith

theorem one_sub_two_mul_le_inv_one_add_sq (x : ℝ) (hx : 0 ≤ x) : 1 - 2 * x ≤ 1 / (1 + x) ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hx (sq_nonneg x)]

theorem half_lt_log_two_lt_one : 1 / 2 < Real.log 2 ∧ Real.log 2 < 1 := ⟨lt_trans (by norm_num) Real.log_two_gt_d9, Real.log_two_lt_d9.trans (by norm_num)⟩

theorem two_lt_exp_one_lt_three : 2 < Real.exp 1 ∧ Real.exp 1 < 3 := by constructor <;> linarith [Real.exp_one_gt_d9, Real.exp_one_lt_d9]

theorem sin_pow_four_add_cos_pow_four_le_one (x : ℝ) : Real.sin x ^ 4 + Real.cos x ^ 4 ≤ 1 := by
  nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x * Real.cos x)]

theorem pow_two_mul_pow_three_add_le_pow_five (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b ^ 3 + a ^ 3 * b ^ 2 ≤ a ^ 5 + b ^ 5 := by
  nlinarith [show 0 ≤ (a-b)^2*(a+b)*(a^2+a*b+b^2) by positivity]

theorem eight_le_prod_one_add_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 8 ≤ (1 + a / b) * (1 + b / c) * (1 + c / a) := by
  rw [show (1 + a / b) * (1 + b / c) * (1 + c / a) = (b+a)*(c+b)*(a+c)/(a*b*c) by field_simp <;> ring, le_div_iff₀ (by positivity)]
  nlinarith [wsum_sq_nonneg a b c ha.le hb.le hc.le]

theorem four_div_sq_le_inv_mul (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 / (a + b) ^ 2 ≤ 1 / (a * b) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [L a b]

theorem abs_mul_sub_mul_le_gen {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (x y a b : R) :
    |x * y - a * b| ≤ |x| * |y - b| + |b| * |x - a| := by
  rw [← abs_mul, ← abs_mul, show x * y - a * b = x * (y - b) + b * (x - a) by ring]
  exact abs_add_le ..

theorem abs_pow_sub_pow_le_mul_abs_sub (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (n : ℕ) : |x ^ n - y ^ n| ≤ (n : ℝ) * |x - y| := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : |x| * |x^k-y^k| ≤ 1 * ((k:ℝ) * |x-y|) :=
      mul_le_mul hx ih (abs_nonneg _) zero_le_one
    have h3 : |y|^k * |x-y| ≤ 1 * |x-y| :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) hy) (abs_nonneg _)
    have h := abs_mul_sub_mul_le_gen x (x^k) y (y^k)
    simp [← pow_succ'] at h
    push_cast
    linarith

theorem abs_mul_sub_mul_le (x y a b : ℝ) : |x * y - a * b| ≤ |x| * |y - b| + |b| * |x - a| := abs_mul_sub_mul_le_gen x y a b

theorem abs_lt_sqrt_sq_add_one (x : ℝ) : |x| < Real.sqrt (x ^ 2 + 1) := Real.lt_sqrt_of_sq_lt (by simp)

theorem mediant_between_min_max (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) : min (a / b) (c / d) ≤ (a + c) / (b + d) ∧ (a + c) / (b + d) ≤ max (a / b) (c / d) := by
  have hbd := add_pos hb hd
  constructor
  · rw [le_div_iff₀ hbd]
    nlinarith [(le_div_iff₀ hb).mp (min_le_left (a/b) (c/d)), (le_div_iff₀ hd).mp (min_le_right (a/b) (c/d))]
  · rw [div_le_iff₀ hbd]
    nlinarith [(div_le_iff₀ hb).mp (le_max_left (a/b) (c/d)), (div_le_iff₀ hd).mp (le_max_right (a/b) (c/d))]

theorem exp_neg_le_inv_one_add (x : ℝ) (hx : -1 < x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith [exp_mul_add_one_sub_le (-x) 0, Real.exp_zero]

theorem mul_div_sq_add_sq_le_half (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a * b / (a ^ 2 + b ^ 2) ≤ 1 / 2 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [two_mul_le_sq_add_sq' a b]

theorem sum_range_pow_le_pow_succ_nat (n k : ℕ) : ∑ i ∈ Finset.range n, i ^ k ≤ n ^ (k + 1) := (Finset.sum_le_card_nsmul _ _ _ fun i hi => Nat.pow_le_pow_left (Finset.mem_range.mp hi).le k).trans_eq (by rw [Finset.card_range, smul_eq_mul, pow_succ, mul_comm])

theorem mul_exp_neg_le_exp_neg_one (x : ℝ) : x * Real.exp (-x) ≤ Real.exp (-1) := by
  linarith [exp_mul_add_one_sub_le (-x) (-1)]

theorem sqrt_six_bounds : 12 / 5 < Real.sqrt 6 ∧ Real.sqrt 6 < 5 / 2 := by
  constructor <;> nlinarith [Real.sqrt_nonneg 6, Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)]

theorem exp_mul_one_sub_le_one (x : ℝ) : Real.exp x * (1 - x) ≤ 1 := by
  rw [mul_comm, ← le_div_iff₀ (Real.exp_pos x)]
  linarith [one_sub_inv_le_of_exp_eq x _ rfl]

theorem log_one_sub_le_neg (x : ℝ) (hx : x < 1) : Real.log (1 - x) ≤ -x := by linarith [Real.log_le_sub_one_of_pos (sub_pos.2 hx)]

theorem sub_one_le_mul_log (x : ℝ) (hx : 0 < x) : x - 1 ≤ x * Real.log x := by
  have h := exp_mul_add_one_sub_le (Real.log x) 0
  rw [Real.exp_log hx, Real.exp_zero] at h
  linarith

theorem sq_div_two_le_exp (x : ℝ) (hx : 0 ≤ x) : x ^ 2 / 2 ≤ Real.exp x := by linarith [Real.quadratic_le_exp_of_nonneg hx]

theorem one_lt_log_three : 1 < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).2 (Real.exp_one_lt_d9.trans (by norm_num))

end Inequalities
