import Mathlib

namespace Inequalities

theorem two_mul_sub_le_sq_div (a b : ℝ) (hb : 0 < b) : 2 * a - b ≤ a ^ 2 / b := by
  rw [le_div_iff₀ hb]
  nlinarith [sq_nonneg (a - b)]

theorem sum_inv_succ_le_card (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ≤ (n : ℝ) := by
  calc ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1)
      ≤ ∑ i ∈ Finset.range n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have h0 : (0:ℝ) ≤ (i:ℝ) := Nat.cast_nonneg i
        rw [div_le_one (by positivity)]
        linarith
    _ = (n : ℝ) := by simp

theorem mul_div_sq_add_sq_le_half (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a * b / (a ^ 2 + b ^ 2) ≤ 1 / 2 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (a - b)]

theorem sqrt_six_bounds : 12 / 5 < Real.sqrt 6 ∧ Real.sqrt 6 < 5 / 2 := by
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
  constructor
  · by_contra h
    push_neg at h
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h)]
  · by_contra h
    push_neg at h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg h0 (by norm_num : (0:ℝ) ≤ 5/2))]

theorem two_mul_factorial_le_factorial_succ (n : ℕ) (hn : 1 ≤ n) : 2 * n.factorial ≤ (n + 1).factorial := by
  rw [Nat.factorial_succ]
  exact Nat.mul_le_mul_right _ (by omega)

theorem sq_lt_two_pow_of_five_le (n : ℕ) (hn : 5 ≤ n) : n ^ 2 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    have h := Nat.mul_le_mul_right n hn
    nlinarith [h, ih]

theorem sum_range_pow_le_pow_succ_nat (n k : ℕ) : ∑ i ∈ Finset.range n, i ^ k ≤ n ^ (k + 1) := by
  have h : ∑ i ∈ Finset.range n, i ^ k ≤ (Finset.range n).card • (n ^ k) := by
    apply Finset.sum_le_card_nsmul
    intro i hi
    exact Nat.pow_le_pow_left (le_of_lt (Finset.mem_range.mp hi)) k
  calc ∑ i ∈ Finset.range n, i ^ k ≤ (Finset.range n).card • (n ^ k) := h
    _ = n ^ (k + 1) := by
      rw [Finset.card_range, smul_eq_mul]
      ring

theorem succ_sq_le_two_mul_sq (n : ℕ) (hn : 3 ≤ n) : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by
  nlinarith [Nat.mul_le_mul_right n hn]

theorem mul_sin_add_mul_cos_le_sqrt (a b x : ℝ) : a * Real.sin x + b * Real.cos x ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  have hs : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  have h : a^2+b^2 - (a * Real.sin x + b * Real.cos x)^2 = (a * Real.cos x - b * Real.sin x)^2 + (a^2+b^2) * (1 - (Real.sin x ^ 2 + Real.cos x ^ 2)) := by ring
  rw [hs] at h
  nlinarith [sq_nonneg (a * Real.cos x - b * Real.sin x)]

theorem add_div_one_add_le_sum_div (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) / (1 + a + b) ≤ a / (1 + a) + b / (1 + b) := by
  have h1 : (0:ℝ) < 1 + a := by linarith
  have h2 : (0:ℝ) < 1 + b := by linarith
  have h3 : (0:ℝ) < 1 + a + b := by linarith
  rw [div_add_div _ _ h1.ne' h2.ne', div_le_div_iff₀ h3 (mul_pos h1 h2)]
  nlinarith [mul_nonneg (mul_nonneg ha hb) ha, mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg ha hb]

theorem min_le_avg_and_avg_le_max (a b : ℝ) : min a b ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ max a b := by
  constructor
  · rcases le_total a b with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  · rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith

theorem sum_range_sq_le_cube_nat (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by
  exact sum_range_pow_le_pow_succ_nat n 2

theorem two_mul_sum_le_sum_sq_add_three (a b c : ℝ) : 2 * (a + b + c) ≤ a ^ 2 + b ^ 2 + c ^ 2 + 3 := by
  nlinarith [sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg (c - 1)]

theorem abs_sqrt_sub_sqrt_le_sqrt_abs_sub (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  have hs := Real.sq_sqrt ha
  have ht := Real.sq_sqrt hb
  have hs0 := Real.sqrt_nonneg a
  have ht0 := Real.sqrt_nonneg b
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (by linarith)]
    have hst : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt h
    nlinarith [mul_nonneg (sub_nonneg.2 hst) hs0, hs, ht]
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    have hts : Real.sqrt b ≤ Real.sqrt a := Real.sqrt_le_sqrt h
    nlinarith [mul_nonneg (sub_nonneg.2 hts) ht0, hs, ht]

theorem abs_mul_sub_mul_le (x y a b : ℝ) : |x * y - a * b| ≤ |x| * |y - b| + |b| * |x - a| := by
  have h : x * y - a * b = x * (y - b) + b * (x - a) := by ring
  rw [h]
  calc |x * (y - b) + b * (x - a)| ≤ |x * (y - b)| + |b * (x - a)| := abs_add_le _ _
    _ = |x| * |y - b| + |b| * |x - a| := by rw [abs_mul, abs_mul]

theorem choose_le_two_pow_self (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases h : k < n + 1
  · have h1 := Nat.sum_range_choose n
    have h2 : n.choose k ≤ ∑ i ∈ Finset.range (n + 1), n.choose i :=
      Finset.single_le_sum (f := fun i => n.choose i) (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr h)
    rw [h1] at h2
    exact h2
  · have h3 : n.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h3]
    exact Nat.zero_le _

theorem eight_le_prod_one_add_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 8 ≤ (1 + a / b) * (1 + b / c) * (1 + c / a) := by
  have h : (1 + a / b) * (1 + b / c) * (1 + c / a) = (a+b)*(b+c)*(c+a)/(a*b*c) := by
    field_simp <;> ring
  rw [h, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg ha.le (sq_nonneg (b-c)), mul_nonneg hb.le (sq_nonneg (c-a)), mul_nonneg hc.le (sq_nonneg (a-b))]

theorem two_pow_pred_le_factorial (n : ℕ) (hn : 1 ≤ n) : 2 ^ (n - 1) ≤ n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have e : 2 ^ n = 2 * 2 ^ (n - 1) := by
      have := pow_succ' 2 (n-1)
      rwa [Nat.sub_add_cancel hn] at this
    rw [Nat.add_sub_cancel, e]
    calc 2 * 2 ^ (n - 1) ≤ 2 * n.factorial := Nat.mul_le_mul_left 2 ih
      _ ≤ (n + 1).factorial := two_mul_factorial_le_factorial_succ n hn

theorem mul_exp_neg_le_exp_neg_one (x : ℝ) : x * Real.exp (-x) ≤ Real.exp (-1) := by
  have h := Real.add_one_le_exp (x - 1)
  have e : Real.exp (-1) = Real.exp (x - 1) * Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc x * Real.exp (-x) ≤ Real.exp (x - 1) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = Real.exp (-1) := e.symm

theorem exp_neg_le_inv_one_add (x : ℝ) (hx : -1 < x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  have h := Real.add_one_le_exp x
  have hp : 0 < 1 + x := by linarith
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hp (by linarith)

theorem abs_chebyshev_three_le_one (x : ℝ) (hx : |x| ≤ 1) : |4 * x ^ 3 - 3 * x| ≤ 1 := by
  have h := abs_le.mp hx
  obtain ⟨h1, h2⟩ := h
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ x + 1) (sq_nonneg (2 * x - 1))]
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - x) (sq_nonneg (2 * x + 1))]

theorem two_pow_le_central_binom (n : ℕ) : 2 ^ n ≤ Nat.choose (2 * n) n := by
  have key : ∀ n : ℕ, 2 ^ n ≤ Nat.centralBinom n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := Nat.succ_mul_centralBinom_succ n
      have hpos : 0 < n + 1 := Nat.succ_pos n
      by_contra hlt
      push_neg at hlt
      have h1 : (n + 1) * Nat.centralBinom (n + 1) < (n + 1) * 2 ^ (n + 1) :=
        (Nat.mul_lt_mul_left hpos).mpr hlt
      have h2 := Nat.mul_le_mul_left (2 * (2 * n + 1)) ih
      rw [pow_succ] at h1
      nlinarith [Nat.zero_le (n * 2 ^ n)]
  have := key n
  rwa [Nat.centralBinom_eq_two_mul_choose] at this

theorem quarter_le_sin_pow_six_add_cos_pow_six (x : ℝ) : 1 / 4 ≤ Real.sin x ^ 6 + Real.cos x ^ 6 := by
  have hs := Real.sin_sq_add_cos_sq x
  have h : Real.sin x ^ 6 + Real.cos x ^ 6 = (Real.sin x ^ 2) ^ 3 + (Real.cos x ^ 2) ^ 3 := by ring
  have hb : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith
  rw [h, hb]
  nlinarith [sq_nonneg (2 * Real.sin x ^ 2 - 1)]

theorem add_mul_inv_add_inv_ge_four (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 ≤ (a + b) * (1 / a + 1 / b) := by
  have h : (a + b) * (1 / a + 1 / b) = (a + b) ^ 2 / (a * b) := by
    field_simp <;> ring
  rw [h, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a - b)]

theorem abs_sub_le_max_of_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |a - b| ≤ max a b := by
  rw [abs_le]
  constructor
  · have h1 : b ≤ max a b := le_max_right a b
    linarith
  · have h1 : a ≤ max a b := le_max_left a b
    linarith

theorem three_mul_pairwise_le_sq_sum (a b c : ℝ) : 3 * (a * b + b * c + c * a) ≤ (a + b + c) ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem fib_lt_two_pow (n : ℕ) : Nat.fib n < 2 ^ n := by
  have key : ∀ n : ℕ, Nat.fib n < 2 ^ n ∧ Nat.fib (n + 1) < 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero => norm_num [Nat.fib_one]
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨h2, ?_⟩
      have e : Nat.fib (n + 1 + 1) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
      have p1 : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
      have p2 : 2 ^ (n + 1 + 1) = 2 ^ (n + 1) * 2 := pow_succ 2 (n + 1)
      omega
  exact (key n).1

theorem two_mul_sum_range_le_sq_nat (n : ℕ) : 2 * ∑ i ∈ Finset.range n, i ≤ n ^ 2 := by
  rw [mul_comm, Finset.sum_range_id_mul_two, sq]
  exact Nat.mul_le_mul_left n (Nat.sub_le n 1)

theorem sq_div_two_le_sum_range_succ (n : ℕ) : (n : ℝ) ^ 2 / 2 ≤ ∑ i ∈ Finset.range n, ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [ih]

theorem pairwise_sum_le_third_of_sum_one (a b c : ℝ) (h : a + b + c = 1) : a * b + b * c + c * a ≤ 1 / 3 := by
  have := three_mul_pairwise_le_sq_sum a b c
  rw [h] at this
  linarith

theorem exp_one_mul_le_exp (x : ℝ) : Real.exp 1 * x ≤ Real.exp x := by
  have h := Real.add_one_le_exp (x - 1)
  have e : Real.exp x = Real.exp 1 * Real.exp (x - 1) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 1).le

theorem sum_range_succ_le_sq_nat (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) ≤ n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih, Nat.zero_le n]

end Inequalities
