import Mathlib

namespace Inequalities

theorem sqrt_succ_sub_sqrt_le (x : ℝ) (hx : 0 < x) : Real.sqrt (x + 1) - Real.sqrt x ≤ 1 / (2 * Real.sqrt x) := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hs2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have ht2 : Real.sqrt (x+1) * Real.sqrt (x+1) = x + 1 := Real.mul_self_sqrt (by linarith)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt (x+1) - Real.sqrt x)]

theorem nine_le_one_add_inv_mul_of_add_eq_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + b = 1) : 9 ≤ (1 + 1 / a) * (1 + 1 / b) := by
  have key : (1 + 1/a) * (1 + 1/b) = (a+1)*(b+1)/(a*b) := by
    field_simp
  rw [key, le_div_iff₀ (by positivity)]
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [sq_nonneg (a - (1 - a))]

theorem cube_convex_combination (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t * a + (1 - t) * b) ^ 3 ≤ t * a ^ 3 + (1 - t) * b ^ 3 := by
  have hs : 0 ≤ 1 - t := by linarith
  have hX : 0 ≤ (1 + t) * a + (2 - t) * b := by
    have h1' : 0 ≤ 1 + t := by linarith
    have h2' : 0 ≤ 2 - t := by linarith
    exact add_nonneg (mul_nonneg h1' ha) (mul_nonneg h2' hb)
  have key : 0 ≤ t * (1 - t) * (a - b) ^ 2 * ((1 + t) * a + (2 - t) * b) :=
    mul_nonneg (mul_nonneg (mul_nonneg h0 hs) (sq_nonneg _)) hX
  nlinarith [key]

theorem one_add_inv_pow_lt_three (n : ℕ) (hn : 1 ≤ n) : (1 + 1 / (n : ℝ)) ^ n < 3 := by
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpos : (0:ℝ) < 1 / (n:ℝ) := one_div_pos.mpr hn0
  have h1 : 1 / (n:ℝ) + 1 < Real.exp (1 / (n:ℝ)) := Real.add_one_lt_exp hpos.ne'
  calc (1 + 1 / (n:ℝ)) ^ n < (Real.exp (1 / (n:ℝ))) ^ n :=
        pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)
    _ = Real.exp ((n:ℝ) * (1 / (n:ℝ))) := (Real.exp_nat_mul _ _).symm
    _ = Real.exp 1 := by
        congr 1
        field_simp
    _ < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)

theorem two_le_exp_add_exp_neg (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by
  have h1 := Real.add_one_le_exp x
  have h2 := Real.add_one_le_exp (-x)
  linarith

theorem nat_sum_pow_le_pow_succ (n k : ℕ) : ∑ i ∈ Finset.range n, i ^ k ≤ n ^ (k + 1) := by
  have h : ∑ i ∈ Finset.range n, i ^ k ≤ (Finset.range n).card • (n ^ k) := by
    apply Finset.sum_le_card_nsmul
    intro i hi
    exact Nat.pow_le_pow_left (le_of_lt (Finset.mem_range.mp hi)) k
  rw [Finset.card_range, smul_eq_mul] at h
  calc ∑ i ∈ Finset.range n, i ^ k ≤ n * n ^ k := h
    _ = n ^ (k + 1) := by rw [pow_succ, mul_comm]

theorem nesbitt_inequality (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 / 2 ≤ a / (b + c) + b / (a + c) + c / (a + b) := by
  rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (add_pos ha hb).le (sq_nonneg (a-b)), mul_nonneg (add_pos hb hc).le (sq_nonneg (b-c)), mul_nonneg (add_pos ha hc).le (sq_nonneg (a-c))]

theorem one_add_add_sq_add_cube_le_exp (x : ℝ) (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma sum_geom_half_eq_aux (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem sum_geom_half_le_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i ≤ 2 := by
  rw [sum_geom_half_eq_aux]
  have : (0:ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
  linarith

theorem rearrangement_two_terms (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : a * d + b * c ≤ a * c + b * d := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)]

theorem nat_add_le_mul_add_one (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ a * b + 1 := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hb
  nlinarith [Nat.zero_le (x * y)]

theorem titu_two_terms (a b x y : ℝ) (hx : 0 < x) (hy : 0 < y) : (a + b) ^ 2 / (x + y) ≤ a ^ 2 / x + b ^ 2 / y := by
  rw [div_add_div _ _ hx.ne' hy.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (a*y - b*x)]

theorem add_inv_le_div_sq_add_div_sq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 1 / a + 1 / b ≤ a / b ^ 2 + b / a ^ 2 := by
  rw [div_add_div _ _ ha.ne' hb.ne', div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (mul_pos ha hb).le (mul_nonneg (add_pos ha hb).le (sq_nonneg (a-b)))]

theorem abs_div_one_add_sq_le_half (x : ℝ) : |x / (1 + x ^ 2)| ≤ 1 / 2 := by
  have hp : 0 < 1 + x ^ 2 := by positivity
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

theorem abs_sub_le_one_sub_mul_of_abs_le_one (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a - b| ≤ 1 - a * b := by
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 + a) (by linarith : (0:ℝ) ≤ 1 - b)]
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - a) (by linarith : (0:ℝ) ≤ 1 + b)]

theorem nat_two_pow_add_two_pow_le (a b : ℕ) : 2 ^ a + 2 ^ b ≤ 2 ^ (a + b) + 1 := by
  have h := nat_add_le_mul_add_one (2 ^ a) (2 ^ b) Nat.one_le_two_pow Nat.one_le_two_pow
  rw [pow_add]
  exact h

theorem exp_le_inv_one_sub (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have hp : 0 < 1 - x := by linarith
  rw [le_div_iff₀ hp]
  have h := Real.add_one_le_exp (-x)
  have h1 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos x, mul_le_mul_of_nonneg_left h (Real.exp_pos x).le]

theorem sqrt_le_half_add_one (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ≤ (x + 1) / 2 := by
  have hs2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx
  rw [le_div_iff₀ (by norm_num)]
  nlinarith [sq_nonneg (Real.sqrt x - 1)]

theorem min_le_midpoint_le_max (a b : ℝ) : min a b ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ max a b := by
  constructor
  · have h1 := min_le_left a b
    have h2 := min_le_right a b
    linarith
  · have h1 := le_max_left a b
    have h2 := le_max_right a b
    linarith

theorem sqrt_le_half_sqrt_add_div (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) : Real.sqrt a ≤ Real.sqrt b / 2 + a / (2 * Real.sqrt b) := by
  have ht : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hs2 : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha
  rw [div_add_div _ _ (two_ne_zero) (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]

theorem abs_sin_add_cos_le_sqrt_two (x : ℝ) : |Real.sin x + Real.cos x| ≤ Real.sqrt 2 := by
  apply Real.abs_le_sqrt
  nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x - Real.cos x)]

theorem cube_add_ge_mixed (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b + a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

theorem two_mul_abs_le_abs_add_add_abs_sub (a b : ℝ) : 2 * |a| ≤ |a + b| + |a - b| := by
  have h := abs_add_le (a + b) (a - b)
  have e : (a + b) + (a - b) = 2 * a := by ring
  rw [e, abs_mul, abs_two] at h
  exact h

theorem nat_sum_succ_le_sq (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) ≤ n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [Nat.zero_le k]

lemma abs_sin_le_aux_nonneg (d : ℝ) (hd : 0 ≤ d) : |Real.sin d| ≤ d := by
  by_cases h : d ≤ 1
  · have h0 : 0 ≤ Real.sin d :=
      Real.sin_nonneg_of_nonneg_of_le_pi hd (by linarith [Real.pi_gt_three])
    rw [abs_of_nonneg h0]
    exact Real.sin_le hd
  · push_neg at h
    calc |Real.sin d| ≤ 1 := Real.abs_sin_le_one d
      _ ≤ d := h.le

lemma abs_sin_le_abs_aux (d : ℝ) : |Real.sin d| ≤ |d| := by
  rcases le_total 0 d with h | h
  · rw [abs_of_nonneg h]
    exact abs_sin_le_aux_nonneg d h
  · have := abs_sin_le_aux_nonneg (-d) (neg_nonneg.mpr h)
    rw [Real.sin_neg, abs_neg] at this
    rw [abs_of_nonpos h]
    exact this

theorem abs_sin_sub_sin_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_two]
  have h1 := abs_sin_le_abs_aux ((x - y) / 2)
  have h2 := Real.abs_cos_le_one ((x + y) / 2)
  have h3 : |(x - y) / 2| = |x - y| / 2 := by
    rw [abs_div, abs_two]
  rw [h3] at h1
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 2 * |Real.sin ((x - y) / 2)|)
  nlinarith [h4, h1]

theorem nat_choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases hk : k ≤ n
  · have h := Nat.sum_range_choose n
    rw [← h]
    exact Finset.single_le_sum (f := fun i => n.choose i) (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

theorem exp_one_mul_le_exp (x : ℝ) : Real.exp 1 * x ≤ Real.exp x := by
  have h := Real.add_one_le_exp (x - 1)
  have e : Real.exp x = Real.exp 1 * Real.exp (x - 1) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  have hp := (Real.exp_pos 1).le
  have : x ≤ Real.exp (x - 1) := by linarith
  exact mul_le_mul_of_nonneg_left this hp

lemma nat_succ_le_two_pow_aux (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    omega

theorem nat_sum_succ_le_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have := nat_succ_le_two_pow_aux k
    omega

theorem two_mul_sum_le_sum_sq_add_three (a b c : ℝ) : 2 * (a + b + c) ≤ a ^ 2 + b ^ 2 + c ^ 2 + 3 := by
  nlinarith [sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg (c - 1)]

theorem quarter_le_sum_sq_four_of_sum_eq_one (a b c d : ℝ) (h : a + b + c + d = 1) : 1 / 4 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  nlinarith [sq_nonneg (a - 1/4), sq_nonneg (b - 1/4), sq_nonneg (c - 1/4), sq_nonneg (d - 1/4)]

theorem nat_two_mul_fib_le_fib_add_two (n : ℕ) : 2 * Nat.fib n ≤ Nat.fib (n + 2) := by
  have h := Nat.fib_le_fib_succ (n := n)
  rw [Nat.fib_add_two]
  omega

theorem sq_le_exp_of_nonneg (x : ℝ) (hx : 0 ≤ x) : x ^ 2 ≤ Real.exp x := by
  have h := one_add_add_sq_add_cube_le_exp x hx
  nlinarith [mul_nonneg hx (sq_nonneg (x - 3/2)), hx]

end Inequalities
