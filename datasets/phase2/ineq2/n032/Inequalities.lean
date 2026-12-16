import Mathlib

namespace Inequalities

theorem nesbitt_inequality (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 / 2 ≤ a / (b + c) + b / (a + c) + c / (a + b) := by
  have h1 : 0 < b + c := by linarith
  have h2 : 0 < a + c := by linarith
  have h3 : 0 < a + b := by linarith
  have key : a / (b + c) + b / (a + c) + c / (a + b) - 3 / 2
      = (2 * (a * (a + c) * (a + b) + b * (b + c) * (a + b) + c * (b + c) * (a + c)) - 3 * ((b + c) * (a + c) * (a + b))) / (2 * ((b + c) * (a + c) * (a + b))) := by
    field_simp
  have hP : 0 ≤ (2 * (a * (a + c) * (a + b) + b * (b + c) * (a + b) + c * (b + c) * (a + c)) - 3 * ((b + c) * (a + c) * (a + b))) := by
    nlinarith [mul_nonneg (add_pos ha hb).le (sq_nonneg (a - b)), mul_nonneg (add_pos hb hc).le (sq_nonneg (b - c)), mul_nonneg (add_pos ha hc).le (sq_nonneg (a - c))]
  have hD : 0 ≤ (2 * (a * (a + c) * (a + b) + b * (b + c) * (a + b) + c * (b + c) * (a + c)) - 3 * ((b + c) * (a + c) * (a + b))) / (2 * ((b + c) * (a + c) * (a + b))) := by
    apply div_nonneg hP
    positivity
  linarith

theorem cube_add_ge_mixed (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b + a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

theorem exp_le_inv_one_sub (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  have h : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  rw [le_div_iff₀ hpos]
  have h2 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]; simp
  calc Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos x).le
    _ = 1 := h2

theorem abs_sin_add_cos_le_sqrt_two (x : ℝ) : |Real.sin x + Real.cos x| ≤ Real.sqrt 2 := by
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (Real.sin x - Real.cos x), Real.sin_sq_add_cos_sq x]

theorem sqrt_le_half_add_one (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ≤ (x + 1) / 2 := by
  have h := Real.sq_sqrt hx
  nlinarith [sq_nonneg (Real.sqrt x - 1), h]

theorem min_le_midpoint_le_max (a b : ℝ) : min a b ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ max a b := by
  constructor
  · have h1 : min a b ≤ a := min_le_left a b
    have h2 : min a b ≤ b := min_le_right a b
    linarith
  · have h1 : a ≤ max a b := le_max_left a b
    have h2 : b ≤ max a b := le_max_right a b
    linarith

theorem titu_two_terms (a b x y : ℝ) (hx : 0 < x) (hy : 0 < y) : (a + b) ^ 2 / (x + y) ≤ a ^ 2 / x + b ^ 2 / y := by
  have h : a^2/x + b^2/y - (a+b)^2/(x+y) = (a*y - b*x)^2/(x*y*(x+y)) := by
    field_simp
    ring
  have h2 : 0 ≤ (a*y - b*x)^2/(x*y*(x+y)) := by positivity
  linarith

theorem two_mul_abs_le_abs_add_add_abs_sub (a b : ℝ) : 2 * |a| ≤ |a + b| + |a - b| := by
  have h := abs_add_le (a + b) (a - b)
  have e : (a + b) + (a - b) = 2 * a := by ring
  rw [e, abs_mul, abs_two] at h
  exact h

theorem sqrt_succ_sub_sqrt_le (x : ℝ) (hx : 0 < x) : Real.sqrt (x + 1) - Real.sqrt x ≤ 1 / (2 * Real.sqrt x) := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have h2 : Real.sqrt (x + 1) ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt (x + 1) - Real.sqrt x)]

theorem two_le_exp_add_exp_neg (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by
  have h1 := Real.add_one_le_exp x
  have h2 := Real.add_one_le_exp (-x)
  linarith

theorem nat_two_mul_fib_le_fib_add_two (n : ℕ) : 2 * Nat.fib n ≤ Nat.fib (n + 2) := by
  have h : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_mono (Nat.le_succ n)
  rw [Nat.fib_add_two]
  omega

theorem sum_geom_half_le_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i ≤ 2 := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1/2:ℝ)^i = 2 - 2 * (1/2)^n := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h n]
  have : (0:ℝ) ≤ (1/2)^n := by positivity
  linarith

theorem sqrt_le_half_sqrt_add_div (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) : Real.sqrt a ≤ Real.sqrt b / 2 + a / (2 * Real.sqrt b) := by
  obtain ⟨t, ht0, rfl⟩ : ∃ t, 0 ≤ t ∧ a = t^2 :=
    ⟨Real.sqrt a, Real.sqrt_nonneg _, (Real.sq_sqrt ha).symm⟩
  have hs : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  rw [Real.sqrt_sq ht0]
  generalize Real.sqrt b = s at hs ⊢
  have h : s/2 + t^2/(2*s) - t = (s-t)^2/(2*s) := by
    field_simp
    ring
  have h2 : 0 ≤ (s-t)^2/(2*s) := by positivity
  linarith

theorem nat_choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases h : k ≤ n
  · have h1 := Nat.sum_range_choose n
    rw [← h1]
    exact Finset.single_le_sum (f := fun i => n.choose i) (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  · push_neg at h
    rw [Nat.choose_eq_zero_of_lt h]
    exact Nat.zero_le _

theorem rearrangement_two_terms (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : a * d + b * c ≤ a * c + b * d := by
  nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hcd)]

theorem two_mul_sum_le_sum_sq_add_three (a b c : ℝ) : 2 * (a + b + c) ≤ a ^ 2 + b ^ 2 + c ^ 2 + 3 := by
  nlinarith [sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg (c - 1)]

theorem abs_sin_sub_sin_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  have key : ∀ t : ℝ, 0 ≤ t → |Real.sin t| ≤ t := by
    intro t ht
    rw [abs_le]
    constructor
    · by_cases h : t ≤ 1
      · have := Real.sin_nonneg_of_nonneg_of_le_pi ht (by linarith [Real.pi_gt_three])
        linarith
      · have := Real.neg_one_le_sin t
        linarith
    · exact Real.sin_le ht
  have hs : ∀ t : ℝ, |Real.sin t| ≤ |t| := by
    intro t
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
      exact key t h
    · have := key (-t) (by linarith)
      rw [Real.sin_neg, abs_neg] at this
      rw [abs_of_nonpos h]
      exact this
  have h1 := hs ((x - y) / 2)
  have h2 := Real.abs_cos_le_one ((x + y) / 2)
  have h3 : |(x - y) / 2| = |x - y| / 2 := by
    rw [abs_div]; norm_num
  rw [Real.sin_sub_sin, abs_mul, abs_mul]
  have h4 : |(2:ℝ)| = 2 := abs_of_pos two_pos
  rw [h4]
  have h5 := mul_nonneg (sub_nonneg.mpr h2) (abs_nonneg (Real.sin ((x - y) / 2)))
  nlinarith [abs_nonneg (Real.sin ((x - y) / 2)), abs_nonneg (Real.cos ((x + y) / 2))]

theorem nine_le_one_add_inv_mul_of_add_eq_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + b = 1) : 9 ≤ (1 + 1 / a) * (1 + 1 / b) := by
  have hab : 0 < a * b := mul_pos ha hb
  have h4 : a * b ≤ 1 / 4 := by nlinarith [sq_nonneg (a - b)]
  have e : (1 + 1 / a) * (1 + 1 / b) = 1 + 2 / (a * b) := by
    have hb' : b = 1 - a := by linarith
    have ha' : a ≠ 0 := ha.ne'
    have hb'' : b ≠ 0 := hb.ne'
    field_simp
    rw [hb']
    ring
  have h8 : 8 ≤ 2 / (a * b) := by
    rw [le_div_iff₀ hab]
    nlinarith
  rw [e]
  linarith

theorem abs_div_one_add_sq_le_half (x : ℝ) : |x / (1 + x ^ 2)| ≤ 1 / 2 := by
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 1 + x^2), div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

theorem exp_one_mul_le_exp (x : ℝ) : Real.exp 1 * x ≤ Real.exp x := by
  have h := Real.add_one_le_exp (x - 1)
  have h2 : Real.exp 1 * (x - 1 + 1) ≤ Real.exp 1 * Real.exp (x - 1) :=
    mul_le_mul_of_nonneg_left h (Real.exp_pos 1).le
  have h3 : Real.exp 1 * Real.exp (x - 1) = Real.exp x := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h3, sub_add_cancel] at h2
  exact h2

theorem sq_le_exp_of_nonneg (x : ℝ) (hx : 0 ≤ x) : x ^ 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  nlinarith [mul_nonneg hx (sq_nonneg (x - 3/2)), sq_nonneg x, h, hx]

theorem nat_sum_pow_le_pow_succ (n k : ℕ) : ∑ i ∈ Finset.range n, i ^ k ≤ n ^ (k + 1) := by
  have h := Finset.sum_le_card_nsmul (Finset.range n) (fun i => i ^ k) (n ^ k) (by
    intro i hi
    exact Nat.pow_le_pow_left (Finset.mem_range.mp hi).le k)
  simp only [Finset.card_range, smul_eq_mul] at h
  calc _ ≤ n * n ^ k := h
    _ = n ^ (k+1) := by rw [pow_succ, mul_comm]

theorem nat_two_pow_add_two_pow_le (a b : ℕ) : 2 ^ a + 2 ^ b ≤ 2 ^ (a + b) + 1 := by
  have hx : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hy : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  rw [pow_add]
  generalize 2 ^ a = x at *
  generalize 2 ^ b = y at *
  nlinarith [hx, hy]

theorem add_inv_le_div_sq_add_div_sq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 1 / a + 1 / b ≤ a / b ^ 2 + b / a ^ 2 := by
  have h : a / b ^ 2 + b / a ^ 2 - (1 / a + 1 / b) = (a + b) * (a - b) ^ 2 / (a ^ 2 * b ^ 2) := by
    field_simp
    ring
  have h2 : 0 ≤ (a + b) * (a - b) ^ 2 / (a ^ 2 * b ^ 2) := by positivity
  linarith

theorem quarter_le_sum_sq_four_of_sum_eq_one (a b c d : ℝ) (h : a + b + c + d = 1) : 1 / 4 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  nlinarith [sq_nonneg (a - 1/4), sq_nonneg (b - 1/4), sq_nonneg (c - 1/4), sq_nonneg (d - 1/4)]

theorem nat_sum_succ_le_sq (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) ≤ n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem cube_convex_combination (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t * a + (1 - t) * b) ^ 3 ≤ t * a ^ 3 + (1 - t) * b ^ 3 := by
  have key : t * a ^ 3 + (1 - t) * b ^ 3 - (t * a + (1 - t) * b) ^ 3
      = t * (1 - t) * (a - b) ^ 2 * (t * (2 * a + b) + (1 - t) * (a + 2 * b)) := by ring
  have hs : 0 ≤ 1 - t := by linarith
  have h2 : 0 ≤ t * (1 - t) * (a - b) ^ 2 * (t * (2 * a + b) + (1 - t) * (a + 2 * b)) := by
    apply mul_nonneg
    · apply mul_nonneg
      · exact mul_nonneg h0 hs
      · exact sq_nonneg _
    · have e1 : 0 ≤ t * (2 * a + b) := mul_nonneg h0 (by linarith)
      have e2 : 0 ≤ (1 - t) * (a + 2 * b) := mul_nonneg hs (by linarith)
      linarith
  linarith

theorem abs_sub_le_one_sub_mul_of_abs_le_one (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a - b| ≤ 1 - a * b := by
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 + a) (by linarith : (0:ℝ) ≤ 1 - b)]
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - a) (by linarith : (0:ℝ) ≤ 1 + b)]

theorem one_add_add_sq_add_cube_le_exp (x : ℝ) (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  have e : ∑ i ∈ Finset.range 4, x ^ i / (i.factorial : ℝ) = 1 + x + x^2/2 + x^3/6 := by
    simp [Finset.sum_range_succ, Nat.factorial] <;> ring
  linarith [h, e]

theorem one_add_inv_pow_lt_three (n : ℕ) (hn : 1 ≤ n) : (1 + 1 / (n : ℝ)) ^ n < 3 := by
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : 1 + 1/(n:ℝ) ≤ Real.exp (1/(n:ℝ)) := by
    linarith [Real.add_one_le_exp (1/(n:ℝ))]
  have h0 : 0 ≤ 1 + 1/(n:ℝ) := by positivity
  calc (1 + 1/(n:ℝ))^n ≤ (Real.exp (1/(n:ℝ)))^n := pow_le_pow_left₀ h0 h1 n
    _ = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
    _ < 3 := by
      have := Real.exp_one_lt_d9
      linarith

theorem nat_add_le_mul_add_one (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ a * b + 1 := by
  obtain ⟨x, rfl⟩ : ∃ x, a = x + 1 := ⟨a - 1, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = y + 1 := ⟨b - 1, by omega⟩
  nlinarith [Nat.zero_le (x*y)]

theorem nat_sum_succ_le_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h : k < 2 ^ k := by
      first
        | exact Nat.lt_two_pow_self
        | exact Nat.lt_two_pow_self k
        | exact Nat.lt_two_pow k
    omega

end Inequalities
