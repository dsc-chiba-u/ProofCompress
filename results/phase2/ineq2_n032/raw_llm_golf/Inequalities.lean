import Mathlib

namespace Inequalities

theorem nesbitt_inequality (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 / 2 ≤ a / (b + c) + b / (a + c) + c / (a + b) := by
  rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (add_pos ha hb).le (sq_nonneg (a - b)), mul_nonneg (add_pos hb hc).le (sq_nonneg (b - c)), mul_nonneg (add_pos ha hc).le (sq_nonneg (a - c))]

theorem cube_add_ge_mixed (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b + a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by
  nlinarith [sq_nonneg (a - b)]

theorem exp_tangent_le (a x : ℝ) : Real.exp a * (x - a + 1) ≤ Real.exp x := by
  have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x - a)) (Real.exp_pos a).le
  rwa [← Real.exp_add, add_sub_cancel] at this

theorem exp_le_inv_one_sub (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith [exp_tangent_le x 0, Real.exp_zero]

theorem abs_sin_add_cos_le_sqrt_two (x : ℝ) : |Real.sin x + Real.cos x| ≤ Real.sqrt 2 := by
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (Real.sin x - Real.cos x), Real.sin_sq_add_cos_sq x]

theorem sqrt_le_tangent_general (a s : ℝ) (ha : 0 ≤ a) (hs : 0 < s) :
    Real.sqrt a ≤ s / 2 + a / (2 * s) := by
  nlinarith [sq_nonneg (√a - s), Real.sq_sqrt ha, div_mul_cancel₀ a (by positivity : 2*s ≠ 0), hs]

theorem sqrt_le_half_add_one (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ≤ (x + 1) / 2 := by
  have := sqrt_le_tangent_general x 1 hx one_pos
  norm_num at this ⊢
  linarith

theorem min_le_midpoint_le_max (a b : ℝ) : min a b ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ max a b := by constructor <;> linarith [min_le_left a b, min_le_right a b, le_max_left a b, le_max_right a b]

theorem le_of_sub_eq_mul_nonneg {x y p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : y - x = p * q) : x ≤ y := by nlinarith

theorem titu_two_terms (a b x y : ℝ) (hx : 0 < x) (hy : 0 < y) : (a + b) ^ 2 / (x + y) ≤ a ^ 2 / x + b ^ 2 / y := by
  rw [div_add_div _ _ hx.ne' hy.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (a * y - b * x)]

theorem two_mul_abs_le_abs_add_add_abs_sub (a b : ℝ) : 2 * |a| ≤ |a + b| + |a - b| := by
  have h := abs_add_le (a + b) (a - b)
  rwa [add_add_sub_cancel, ← two_mul, abs_mul, abs_two] at h

theorem sqrt_succ_sub_sqrt_le (x : ℝ) (hx : 0 < x) : Real.sqrt (x + 1) - Real.sqrt x ≤ 1 / (2 * Real.sqrt x) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt (x + 1) - Real.sqrt x), Real.sq_sqrt hx.le, Real.sq_sqrt (by linarith : (0:ℝ) ≤ x + 1)]

theorem two_le_exp_add_exp_neg (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]

theorem nat_two_mul_fib_le_fib_add_two (n : ℕ) : 2 * Nat.fib n ≤ Nat.fib (n + 2) := by
  rw [Nat.fib_add_two]
  have := Nat.fib_mono (n.le_add_right 1)
  omega

theorem sum_geom_half_le_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i ≤ 2 := sum_geometric_two_le n

theorem sqrt_le_half_sqrt_add_div (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) : Real.sqrt a ≤ Real.sqrt b / 2 + a / (2 * Real.sqrt b) := sqrt_le_tangent_general _ _ ha (by positivity)

theorem nat_choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2 ^ n := Nat.choose_le_two_pow n k

theorem rearrangement_two_terms (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : a * d + b * c ≤ a * c + b * d := by nlinarith

theorem two_mul_sum_le_sum_sq_add_three (a b c : ℝ) : 2 * (a + b + c) ≤ a ^ 2 + b ^ 2 + c ^ 2 + 3 := by
  nlinarith [sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg (c - 1)]

theorem abs_sin_sub_sin_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  have key : ∀ t : ℝ, 0 ≤ t → |Real.sin t| ≤ t := fun t ht =>
    abs_le.mpr ⟨by
      by_cases h : t ≤ 1
      · linarith [Real.sin_nonneg_of_nonneg_of_le_pi ht (by linarith [Real.pi_gt_three])]
      · linarith [Real.neg_one_le_sin t], Real.sin_le ht⟩
  have hs : ∀ t : ℝ, |Real.sin t| ≤ |t| := fun t => by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]; exact key t h
    · have := key (-t) (by linarith)
      rw [Real.sin_neg, abs_neg] at this
      rw [abs_of_nonpos h]
      exact this
  have h1 := hs ((x - y) / 2)
  have h2 := Real.abs_cos_le_one ((x + y) / 2)
  have h3 : |(x - y) / 2| = |x - y| / 2 := by
    rw [abs_div]; norm_num
  rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_two]
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) (abs_nonneg (Real.sin ((x - y) / 2))), abs_nonneg (Real.sin ((x - y) / 2)), abs_nonneg (Real.cos ((x + y) / 2))]

theorem nine_le_one_add_inv_mul_of_add_eq_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + b = 1) : 9 ≤ (1 + 1 / a) * (1 + 1 / b) := by
  rw [one_add_div ha.ne', one_add_div hb.ne', div_mul_div_comm, le_div_iff₀ (mul_pos ha hb)]
  nlinarith [sq_nonneg (a - b)]

theorem abs_div_one_add_sq_le_half (x : ℝ) : |x / (1 + x ^ 2)| ≤ 1 / 2 := by
  rw [abs_div, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x, le_abs_self (1 + x ^ 2)]

theorem exp_one_mul_le_exp (x : ℝ) : Real.exp 1 * x ≤ Real.exp x := by simpa using exp_tangent_le 1 x

theorem le_exp_of_le_taylor3 (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6) : y ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem sq_le_exp_of_nonneg (x : ℝ) (hx : 0 ≤ x) : x ^ 2 ≤ Real.exp x := le_exp_of_le_taylor3 x _ hx (by nlinarith [sq_nonneg (x - 3/2)])

theorem nat_sum_pow_le_pow_succ (n k : ℕ) : ∑ i ∈ Finset.range n, i ^ k ≤ n ^ (k + 1) := (Finset.sum_le_card_nsmul _ _ (n ^ k) fun i hi => Nat.pow_le_pow_left (Finset.mem_range.mp hi).le k).trans (by simp [pow_succ'])

theorem nat_mul_add_le_mul_add_sq (k x y : ℕ) (hx : k ≤ x) (hy : k ≤ y) :
    k * (x + y) ≤ x * y + k * k := by nlinarith

theorem nat_two_pow_add_two_pow_le (a b : ℕ) : 2 ^ a + 2 ^ b ≤ 2 ^ (a + b) + 1 := by
  simpa [pow_add] using nat_mul_add_le_mul_add_sq 1 _ _ Nat.one_le_two_pow Nat.one_le_two_pow

theorem add_inv_le_div_sq_add_div_sq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 1 / a + 1 / b ≤ a / b ^ 2 + b / a ^ 2 := le_of_sub_eq_mul_nonneg (add_pos ha hb).le (by positivity : 0 ≤ (a - b) ^ 2 / (a ^ 2 * b ^ 2)) (by field_simp; ring)

theorem quarter_le_sum_sq_four_of_sum_eq_one (a b c d : ℝ) (h : a + b + c + d = 1) : 1 / 4 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  nlinarith [sq_nonneg (a+b-c-d), sq_nonneg (a-b+c-d), sq_nonneg (a-b-c+d)]

theorem nat_sum_succ_le_sq (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) ≤ n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith

theorem cube_convex_combination (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t * a + (1 - t) * b) ^ 3 ≤ t * a ^ 3 + (1 - t) * b ^ 3 := by
  have P := mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (a - b))
  nlinarith [mul_nonneg P ha, mul_nonneg P hb, mul_nonneg (mul_nonneg P ha) h0, mul_nonneg (mul_nonneg P hb) (sub_nonneg.2 h1)]

theorem abs_sub_le_one_sub_mul_of_abs_le_one (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a - b| ≤ 1 - a * b := by
  rw [abs_le] at *
  obtain ⟨_, _⟩ := ha
  obtain ⟨_, _⟩ := hb
  constructor <;> nlinarith

theorem one_add_add_sq_add_cube_le_exp (x : ℝ) (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := le_exp_of_le_taylor3 x _ hx le_rfl

theorem one_add_inv_pow_lt_three (n : ℕ) (hn : 1 ≤ n) : (1 + 1 / (n : ℝ)) ^ n < 3 := by
  calc (1 + 1/(n:ℝ))^n ≤ (Real.exp (1/(n:ℝ)))^n :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1/(n:ℝ))]) n
    _ = Real.exp 1 := by
      rw [← Real.exp_nat_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega))]
    _ < 3 := by linarith [Real.exp_one_lt_d9]

theorem nat_add_le_mul_add_one (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ a * b + 1 := by nlinarith

theorem nat_sum_succ_le_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have := @Nat.lt_two_pow_self k
    omega

end Inequalities
