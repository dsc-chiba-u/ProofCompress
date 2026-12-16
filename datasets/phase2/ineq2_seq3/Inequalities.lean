import Mathlib

namespace Inequalities

theorem exp_le_inv_one_sub (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (by linarith)]
  have h1 := Real.add_one_le_exp (-x)
  have h2 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
  nlinarith [h3, h2]

theorem nat_choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases h : k ≤ n
  · have h1 : n.choose k ≤ ∑ i ∈ Finset.range (n+1), n.choose i :=
      Finset.single_le_sum (f := fun i => n.choose i) (s := Finset.range (n+1))
        (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    have h2 : ∑ i ∈ Finset.range (n+1), n.choose i = 2 ^ n := Nat.sum_range_choose n
    rw [h2] at h1
    exact h1
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

theorem min_le_midpoint_le_max (a b : ℝ) : min a b ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ max a b := by
  constructor
  · have h1 := min_le_left a b
    have h2 := min_le_right a b
    linarith
  · have h1 := le_max_left a b
    have h2 := le_max_right a b
    linarith

theorem sq_le_exp_of_nonneg (x : ℝ) (hx : 0 ≤ x) : x ^ 2 ≤ Real.exp x := by
  have h : x / 4 + 1 ≤ Real.exp (x / 4) := by
    have := Real.add_one_le_exp (x / 4)
    linarith
  have he : Real.exp x = Real.exp (x / 4) ^ 4 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h1 : (x / 4 + 1) ^ 4 ≤ Real.exp (x / 4) ^ 4 :=
    pow_le_pow_left₀ (by positivity) h 4
  have h2 : x ≤ (x / 4 + 1) ^ 2 := by
    nlinarith [sq_nonneg (x / 4 - 1)]
  have h3 : x ^ 2 ≤ ((x / 4 + 1) ^ 2) ^ 2 := pow_le_pow_left₀ hx h2 2
  have h4 : ((x / 4 + 1) ^ 2) ^ 2 = (x / 4 + 1) ^ 4 := by ring
  rw [he]
  linarith

theorem quarter_le_sum_sq_four_of_sum_eq_one (a b c d : ℝ) (h : a + b + c + d = 1) : 1 / 4 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  nlinarith [sq_nonneg (a - 1/4), sq_nonneg (b - 1/4), sq_nonneg (c - 1/4), sq_nonneg (d - 1/4)]

theorem abs_sin_add_cos_le_sqrt_two (x : ℝ) : |Real.sin x + Real.cos x| ≤ Real.sqrt 2 := by
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (Real.sin x - Real.cos x), Real.sin_sq_add_cos_sq x]

theorem sqrt_succ_sub_sqrt_le (x : ℝ) (hx : 0 < x) : Real.sqrt (x + 1) - Real.sqrt x ≤ 1 / (2 * Real.sqrt x) := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hs2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have ht2 : Real.sqrt (x + 1) ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt (x + 1) - Real.sqrt x)]

theorem two_le_exp_add_exp_neg (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by
  have h1 := Real.add_one_le_exp x
  have h2 := Real.add_one_le_exp (-x)
  linarith

theorem nat_add_le_mul_add_one (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ a * b + 1 := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  nlinarith [Nat.zero_le (a' * b')]

theorem one_add_add_sq_add_cube_le_exp (x : ℝ) (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem abs_sub_le_one_sub_mul_of_abs_le_one (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a - b| ≤ 1 - a * b := by
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 + a) (by linarith : (0:ℝ) ≤ 1 - b)]
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - a) (by linarith : (0:ℝ) ≤ 1 + b)]

theorem sqrt_le_half_add_one (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ≤ (x + 1) / 2 := by
  have hs2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  nlinarith [sq_nonneg (Real.sqrt x - 1)]

theorem two_mul_abs_le_abs_add_add_abs_sub (a b : ℝ) : 2 * |a| ≤ |a + b| + |a - b| := by
  have h := abs_add_le (a + b) (a - b)
  have e : (a + b) + (a - b) = 2 * a := by ring
  rw [e, abs_mul, abs_two] at h
  exact h

theorem two_mul_sum_le_sum_sq_add_three (a b c : ℝ) : 2 * (a + b + c) ≤ a ^ 2 + b ^ 2 + c ^ 2 + 3 := by
  nlinarith [sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg (c - 1)]

theorem nat_two_pow_add_two_pow_le (a b : ℕ) : 2 ^ a + 2 ^ b ≤ 2 ^ (a + b) + 1 := by
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h2 : 1 ≤ 2 ^ b := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have := nat_add_le_mul_add_one (2 ^ a) (2 ^ b) h1 h2
  rw [pow_add]
  exact this

theorem add_inv_le_div_sq_add_div_sq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 1 / a + 1 / b ≤ a / b ^ 2 + b / a ^ 2 := by
  have key : a / b ^ 2 + b / a ^ 2 - (1 / a + 1 / b) = (a + b) * (a - b) ^ 2 / (a ^ 2 * b ^ 2) := by
    field_simp
    ring
  have h : 0 ≤ (a + b) * (a - b) ^ 2 / (a ^ 2 * b ^ 2) := by positivity
  linarith

theorem abs_div_one_add_sq_le_half (x : ℝ) : |x / (1 + x ^ 2)| ≤ 1 / 2 := by
  have hpos : 0 < 1 + x ^ 2 := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

lemma nat_succ_le_two_pow_aux (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

theorem nat_sum_succ_le_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have := nat_succ_le_two_pow_aux k
    omega

theorem nine_le_one_add_inv_mul_of_add_eq_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + b = 1) : 9 ≤ (1 + 1 / a) * (1 + 1 / b) := by
  have hb' : b = 1 - a := by linarith
  subst hb'
  have hne : (1 - a) ≠ 0 := hb.ne'
  have hane : a ≠ 0 := ha.ne'
  have hab : 0 < a * (1 - a) := mul_pos ha hb
  have key : (1 + 1 / a) * (1 + 1 / (1 - a)) = (a * (1 - a) + 2) / (a * (1 - a)) := by
    field_simp
    ring
  rw [key, le_div_iff₀ hab]
  nlinarith [sq_nonneg (a - 1/2)]

lemma abs_sin_le_abs_aux (t : ℝ) : |Real.sin t| ≤ |t| := by
  have aux : ∀ s : ℝ, 0 ≤ s → |Real.sin s| ≤ s := by
    intro s hs
    rw [abs_le]
    constructor
    · by_cases h1 : s ≤ 1
      · have : 0 ≤ Real.sin s :=
          Real.sin_nonneg_of_nonneg_of_le_pi hs (by linarith [Real.pi_gt_three])
        linarith
      · have := Real.neg_one_le_sin s
        linarith
    · exact Real.sin_le hs
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact aux t ht
  · have := aux (-t) (by linarith)
    rw [Real.sin_neg, abs_neg] at this
    rw [abs_of_nonpos ht]
    exact this

theorem abs_sin_sub_sin_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_two]
  have h1 := abs_sin_le_abs_aux ((x - y) / 2)
  have h2 := Real.abs_cos_le_one ((x + y) / 2)
  have h3 : |(x - y) / 2| = |x - y| / 2 := by rw [abs_div, abs_two]
  have h4 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (Real.sin ((x - y) / 2)))
  rw [h3] at h1
  linarith

theorem nesbitt_inequality (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 / 2 ≤ a / (b + c) + b / (a + c) + c / (a + b) := by
  have h1 : 0 < b + c := by linarith
  have h2 : 0 < a + c := by linarith
  have h3 : 0 < a + b := by linarith
  rw [div_add_div _ _ h1.ne' h2.ne', div_add_div _ _ (mul_pos h1 h2).ne' h3.ne',
    div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [mul_nonneg h3.le (sq_nonneg (a - b)), mul_nonneg h1.le (sq_nonneg (b - c)),
    mul_nonneg h2.le (sq_nonneg (a - c))]

theorem sqrt_le_half_sqrt_add_div (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) : Real.sqrt a ≤ Real.sqrt b / 2 + a / (2 * Real.sqrt b) := by
  have hs : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hs2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  have ht2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  rw [div_add_div _ _ (two_ne_zero) (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt b - Real.sqrt a), mul_pos hs hs]

lemma sum_geom_half_eq_aux (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem sum_geom_half_le_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i ≤ 2 := by
  rw [sum_geom_half_eq_aux]
  have : 0 < (1 / 2 : ℝ) ^ n := by positivity
  linarith

theorem rearrangement_two_terms (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : a * d + b * c ≤ a * c + b * d := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)]

theorem cube_add_ge_mixed (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b + a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

theorem nat_sum_succ_le_sq (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) ≤ n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih, Nat.zero_le k]

theorem nat_sum_pow_le_pow_succ (n k : ℕ) : ∑ i ∈ Finset.range n, i ^ k ≤ n ^ (k + 1) := by
  calc ∑ i ∈ Finset.range n, i ^ k ≤ ∑ i ∈ Finset.range n, n ^ k :=
        Finset.sum_le_sum (fun i hi => Nat.pow_le_pow_left (Finset.mem_range.mp hi).le k)
    _ = n * n ^ k := by simp
    _ = n ^ (k + 1) := by ring

theorem exp_one_mul_le_exp (x : ℝ) : Real.exp 1 * x ≤ Real.exp x := by
  have h' : x ≤ Real.exp (x - 1) := by
    have := Real.add_one_le_exp (x - 1)
    linarith
  have e : Real.exp x = Real.exp 1 * Real.exp (x - 1) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h' (Real.exp_pos 1).le

theorem titu_two_terms (a b x y : ℝ) (hx : 0 < x) (hy : 0 < y) : (a + b) ^ 2 / (x + y) ≤ a ^ 2 / x + b ^ 2 / y := by
  rw [div_add_div _ _ hx.ne' hy.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (a*y - b*x)]

theorem nat_two_mul_fib_le_fib_add_two (n : ℕ) : 2 * Nat.fib n ≤ Nat.fib (n + 2) := by
  rw [Nat.fib_add_two]
  have h : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_mono (by omega)
  omega

theorem cube_convex_combination (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t * a + (1 - t) * b) ^ 3 ≤ t * a ^ 3 + (1 - t) * b ^ 3 := by
  have hs : 0 ≤ 1 - t := by linarith
  have key : t * a ^ 3 + (1 - t) * b ^ 3 - (t * a + (1 - t) * b) ^ 3
      = t ^ 2 * (1 - t) * (a - b) ^ 2 * (2 * a + b) + t * (1 - t) ^ 2 * (a - b) ^ 2 * (a + 2 * b) := by
    ring
  have h1 : 0 ≤ t ^ 2 * (1 - t) * (a - b) ^ 2 * (2 * a + b) := by
    have h : 0 ≤ 2 * a + b := by linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg t) hs) (sq_nonneg (a - b))) h
  have h2 : 0 ≤ t * (1 - t) ^ 2 * (a - b) ^ 2 * (a + 2 * b) := by
    have h : 0 ≤ a + 2 * b := by linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg h0 (sq_nonneg (1 - t))) (sq_nonneg (a - b))) h
  linarith

theorem one_add_inv_pow_lt_three (n : ℕ) (hn : 1 ≤ n) : (1 + 1 / (n : ℝ)) ^ n < 3 := by
  have hn' : (0:ℝ) < (n:ℝ) := Nat.cast_pos.mpr hn
  have h1 : 1 + 1 / (n:ℝ) ≤ Real.exp (1 / (n:ℝ)) := by
    have := Real.add_one_le_exp (1 / (n:ℝ))
    linarith
  have h2 : (1 + 1 / (n:ℝ)) ^ n ≤ Real.exp (1 / (n:ℝ)) ^ n :=
    pow_le_pow_left₀ (by positivity) h1 n
  have h3 : Real.exp (1 / (n:ℝ)) ^ n = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  have h4 := Real.exp_one_lt_d9
  rw [h3] at h2
  have h5 : (2.7182818286 : ℝ) < 3 := by norm_num
  linarith

end Inequalities
