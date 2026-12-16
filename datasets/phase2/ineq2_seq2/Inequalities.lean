import Mathlib

namespace Inequalities

theorem exp_one_mul_le_exp (x : ℝ) : Real.exp 1 * x ≤ Real.exp x := by
  have h := Real.add_one_le_exp (x - 1)
  have h1 : x - 1 + 1 = x := by ring
  rw [h1] at h
  have h2 : Real.exp x = Real.exp 1 * Real.exp (x - 1) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h2]
  exact mul_le_mul_of_nonneg_left h (Real.exp_pos 1).le

theorem sqrt_le_half_add_one (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ≤ (x + 1) / 2 := by
  have h := Real.sq_sqrt hx
  nlinarith [sq_nonneg (Real.sqrt x - 1)]

theorem titu_two_terms (a b x y : ℝ) (hx : 0 < x) (hy : 0 < y) : (a + b) ^ 2 / (x + y) ≤ a ^ 2 / x + b ^ 2 / y := by
  rw [div_add_div _ _ hx.ne' hy.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (a * y - b * x)]

theorem nat_add_le_mul_add_one (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ a * b + 1 := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hb
  nlinarith [Nat.zero_le (c * d)]

theorem two_mul_sum_le_sum_sq_add_three (a b c : ℝ) : 2 * (a + b + c) ≤ a ^ 2 + b ^ 2 + c ^ 2 + 3 := by
  nlinarith [sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg (c - 1)]

theorem nine_le_one_add_inv_mul_of_add_eq_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + b = 1) : 9 ≤ (1 + 1 / a) * (1 + 1 / b) := by
  have hab : 0 < a * b := mul_pos ha hb
  have e : (1 + 1 / a) * (1 + 1 / b) = (a + 1) * (b + 1) / (a * b) := by
    field_simp
  rw [e, le_div_iff₀ hab]
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [sq_nonneg (a - (1 - a))]

theorem nat_sum_pow_le_pow_succ (n k : ℕ) : ∑ i ∈ Finset.range n, i ^ k ≤ n ^ (k + 1) := by
  calc ∑ i ∈ Finset.range n, i ^ k ≤ ∑ i ∈ Finset.range n, n ^ k :=
        Finset.sum_le_sum (fun i hi => Nat.pow_le_pow_left (le_of_lt (Finset.mem_range.mp hi)) k)
    _ = n ^ (k + 1) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul, pow_succ']

theorem two_le_exp_add_exp_neg (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by
  have hp := Real.exp_pos x
  have hq := Real.exp_pos (-x)
  have hpq : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]; simp
  by_contra h
  push_neg at h
  nlinarith [sq_nonneg (Real.exp x - Real.exp (-x)), mul_pos hp hq]

theorem one_add_add_sq_add_cube_le_exp (x : ℝ) (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  simp [Finset.sum_range_succ, Nat.factorial] at h
  norm_num at h
  linarith

theorem exp_le_inv_one_sub (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  rw [le_div_iff₀ hpos]
  have h := Real.add_one_le_exp (-x)
  have h2 := mul_le_mul_of_nonneg_left h (Real.exp_pos x).le
  have hpq : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith

theorem rearrangement_two_terms (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : a * d + b * c ≤ a * c + b * d := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)]

theorem sqrt_le_half_sqrt_add_div (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) : Real.sqrt a ≤ Real.sqrt b / 2 + a / (2 * Real.sqrt b) := by
  have hs : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have ht : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have hs2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  have e : Real.sqrt b / 2 + a / (2 * Real.sqrt b) = (Real.sqrt b * Real.sqrt b + a) / (2 * Real.sqrt b) := by
    field_simp <;> ring
  rw [e, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt b - Real.sqrt a), ht]

theorem nat_two_mul_fib_le_fib_add_two (n : ℕ) : 2 * Nat.fib n ≤ Nat.fib (n + 2) := by
  have h : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_mono (Nat.le_succ n)
  rw [Nat.fib_add_two]
  omega

theorem abs_div_one_add_sq_le_half (x : ℝ) : |x / (1 + x ^ 2)| ≤ 1 / 2 := by
  have hpos : 0 < 1 + x ^ 2 := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

theorem two_mul_abs_le_abs_add_add_abs_sub (a b : ℝ) : 2 * |a| ≤ |a + b| + |a - b| := by
  have h := abs_add_le (a + b) (a - b)
  have e : (a + b) + (a - b) = 2 * a := by ring
  rw [e, abs_mul, abs_two] at h
  exact h

theorem sqrt_succ_sub_sqrt_le (x : ℝ) (hx : 0 < x) : Real.sqrt (x + 1) - Real.sqrt x ≤ 1 / (2 * Real.sqrt x) := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have ht : Real.sqrt (x + 1) ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
  have hs2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt (x + 1) - Real.sqrt x)]

theorem cube_add_ge_mixed (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b + a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

theorem quarter_le_sum_sq_four_of_sum_eq_one (a b c d : ℝ) (h : a + b + c + d = 1) : 1 / 4 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  nlinarith [sq_nonneg (a - 1/4), sq_nonneg (b - 1/4), sq_nonneg (c - 1/4), sq_nonneg (d - 1/4)]

theorem nesbitt_inequality (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 / 2 ≤ a / (b + c) + b / (a + c) + c / (a + b) := by
  have h1 : 0 < b + c := by linarith
  have h2 : 0 < a + c := by linarith
  have h3 : 0 < a + b := by linarith
  rw [div_add_div _ _ h1.ne' h2.ne', div_add_div _ _ (mul_pos h1 h2).ne' h3.ne', le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg h3.le (sq_nonneg (a - b)), mul_nonneg h1.le (sq_nonneg (b - c)), mul_nonneg h2.le (sq_nonneg (a - c))]

theorem add_inv_le_div_sq_add_div_sq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 1 / a + 1 / b ≤ a / b ^ 2 + b / a ^ 2 := by
  have h := cube_add_ge_mixed a b ha.le hb.le
  rw [div_add_div _ _ ha.ne' hb.ne', div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (mul_pos ha hb).le (sub_nonneg.mpr h)]

theorem abs_sin_add_cos_le_sqrt_two (x : ℝ) : |Real.sin x + Real.cos x| ≤ Real.sqrt 2 := by
  apply Real.abs_le_sqrt
  nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x - Real.cos x)]

theorem nat_sum_succ_le_sq (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) ≤ n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [Nat.zero_le k]

theorem abs_sub_le_one_sub_mul_of_abs_le_one (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a - b| ≤ 1 - a * b := by
  rw [abs_le] at ha hb
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 + a) (by linarith : (0:ℝ) ≤ 1 - b)]
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - a) (by linarith : (0:ℝ) ≤ 1 + b)]

theorem nat_two_pow_add_two_pow_le (a b : ℕ) : 2 ^ a + 2 ^ b ≤ 2 ^ (a + b) + 1 := by
  rw [pow_add]
  exact nat_add_le_mul_add_one _ _ Nat.one_le_two_pow Nat.one_le_two_pow

theorem one_add_inv_pow_lt_three (n : ℕ) (hn : 1 ≤ n) : (1 + 1 / (n : ℝ)) ^ n < 3 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h0 : 0 ≤ 1 + 1 / (n : ℝ) := by positivity
  have h1 : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
    have := Real.add_one_le_exp (1 / (n : ℝ))
    linarith
  have h2 : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp
  calc (1 + 1 / (n : ℝ)) ^ n ≤ (Real.exp (1 / (n : ℝ))) ^ n := pow_le_pow_left₀ h0 h1 n
    _ = Real.exp 1 := by
      rw [← Real.exp_nat_mul, h2]
    _ < 3 := by
      have := Real.exp_one_lt_d9
      norm_num at this ⊢
      linarith

theorem sq_le_exp_of_nonneg (x : ℝ) (hx : 0 ≤ x) : x ^ 2 ≤ Real.exp x := by
  have h := one_add_add_sq_add_cube_le_exp x hx
  nlinarith [mul_nonneg hx (sq_nonneg (x - 3/2)), hx]

theorem cube_convex_combination (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t * a + (1 - t) * b) ^ 3 ≤ t * a ^ 3 + (1 - t) * b ^ 3 := by
  have hs : 0 ≤ 1 - t := by linarith
  have key : t * a ^ 3 + (1 - t) * b ^ 3 - (t * a + (1 - t) * b) ^ 3
      = t * (1 - t) * ((a - b) ^ 2 * (a + b + (t * a + (1 - t) * b))) := by ring
  have hm : 0 ≤ t * a + (1 - t) * b := by positivity
  have hnn : 0 ≤ t * (1 - t) * ((a - b) ^ 2 * (a + b + (t * a + (1 - t) * b))) := by
    apply mul_nonneg (mul_nonneg h0 hs)
    apply mul_nonneg (sq_nonneg _)
    linarith
  linarith

lemma abs_sin_le_self_aux (z : ℝ) (hz : 0 ≤ z) : |Real.sin z| ≤ z := by
  rw [abs_le]
  constructor
  · by_cases h : 1 ≤ z
    · linarith [Real.neg_one_le_sin z]
    · push_neg at h
      have := Real.sin_nonneg_of_nonneg_of_le_pi hz (by linarith [Real.pi_gt_three])
      linarith
  · exact Real.sin_le hz

lemma abs_sin_le_abs_aux (z : ℝ) : |Real.sin z| ≤ |z| := by
  rcases le_total 0 z with h | h
  · rw [abs_of_nonneg h]
    exact abs_sin_le_self_aux z h
  · have := abs_sin_le_self_aux (-z) (by linarith)
    rw [Real.sin_neg, abs_neg] at this
    rw [abs_of_nonpos h]
    exact this

theorem abs_sin_sub_sin_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_two]
  have hw : |(x - y) / 2| = |x - y| / 2 := by rw [abs_div, abs_two]
  have h1 := abs_sin_le_abs_aux ((x - y) / 2)
  rw [hw] at h1
  have h2 := Real.abs_cos_le_one ((x + y) / 2)
  have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (Real.sin ((x - y) / 2)))
  nlinarith [abs_nonneg (Real.sin ((x - y) / 2)), abs_nonneg (Real.cos ((x + y) / 2))]

theorem nat_choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases h : k ≤ n
  · have hk : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have h1 : n.choose k ≤ ∑ i ∈ Finset.range (n + 1), n.choose i :=
      Finset.single_le_sum (f := fun i => n.choose i) (fun i _ => Nat.zero_le _) hk
    have h2 := Nat.sum_range_choose n
    omega
  · have h' : n < k := not_le.mp h
    rw [Nat.choose_eq_zero_of_lt h']
    exact Nat.zero_le _

theorem nat_sum_succ_le_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) ≤ 2 ^ n := by
  have key : ∀ m : ℕ, m + 1 ≤ 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [pow_succ]; omega
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have := key k
    omega

theorem min_le_midpoint_le_max (a b : ℝ) : min a b ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ max a b := by
  constructor
  · have h1 := min_le_left a b
    have h2 := min_le_right a b
    linarith
  · have h1 := le_max_left a b
    have h2 := le_max_right a b
    linarith

theorem sum_geom_half_le_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i ≤ 2 := by
  have key : ∀ m : ℕ, ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [key n]
  have : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  linarith

end Inequalities
