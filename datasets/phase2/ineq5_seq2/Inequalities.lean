import Mathlib

namespace Inequalities

lemma cyc_aux_tangent (a b : ℝ) (hb : 0 < b) : 2 * a - b ≤ a ^ 2 / b := by
  rw [le_div_iff₀ hb]
  nlinarith [sq_nonneg (a - b)]

theorem sum_le_cyclic_sq_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a + b + c ≤ a ^ 2 / b + b ^ 2 / c + c ^ 2 / a := by
  have h1 := cyc_aux_tangent a b hb
  have h2 := cyc_aux_tangent b c hc
  have h3 := cyc_aux_tangent c a ha
  linarith

theorem two_mul_sub_one_le_sq (x : ℝ) : 2 * x - 1 ≤ x ^ 2 := by
  nlinarith [sq_nonneg (x - 1)]

theorem div_one_add_le_log_one_add (x : ℝ) (hx : -1 < x) : x / (1 + x) ≤ Real.log (1 + x) := by
  have h : 0 < 1 + x := by linarith
  have hne : 1 + x ≠ 0 := h.ne'
  have h1 := Real.one_sub_inv_le_log_of_pos h
  have e : x / (1 + x) = 1 - (1 + x)⁻¹ := by
    first
      | (field_simp; ring)
      | field_simp
  rw [e]
  exact h1

theorem div_sq_add_add_one_le_third (x : ℝ) : x / (x ^ 2 + x + 1) ≤ 1 / 3 := by
  have h : 0 < x ^ 2 + x + 1 := by nlinarith [sq_nonneg (x + 1/2)]
  rw [div_le_iff₀ h]
  nlinarith [sq_nonneg (x - 1)]

theorem cyclic_div_add_lt_two (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a / (a + b) + b / (b + c) + c / (c + a) < 2 := by
  have hab : 0 < a + b := by linarith
  have hbc : 0 < b + c := by linarith
  have hca : 0 < c + a := by linarith
  rw [div_add_div _ _ hab.ne' hbc.ne', div_add_div _ _ (mul_pos hab hbc).ne' hca.ne', div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos (mul_pos ha hb) hc, mul_pos (mul_pos ha ha) hc, mul_pos (mul_pos ha hb) hb, mul_pos (mul_pos hb hc) hc]

theorem fib_succ_mul_fib_succ_le_fib_add_succ (m n : ℕ) : Nat.fib (m + 1) * Nat.fib (n + 1) ≤ Nat.fib (m + n + 1) := by
  rw [Nat.fib_add]
  exact Nat.le_add_left _ _

theorem nine_mul_prod_le_sum_mul_sum_sq (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 9 * (a * b * c) ≤ (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [mul_nonneg hb (sq_nonneg (a-c)), mul_nonneg hc (sq_nonneg (a-b)), mul_nonneg ha (sq_nonneg (b-c)), mul_nonneg ha (sq_nonneg (a-b)), mul_nonneg ha (sq_nonneg (a-c)), mul_nonneg hb (sq_nonneg (a-b)), mul_nonneg hb (sq_nonneg (b-c)), mul_nonneg hc (sq_nonneg (a-c)), mul_nonneg hc (sq_nonneg (b-c))]

theorem sq_add_sq_le_sq_add_of_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by
  nlinarith [mul_nonneg ha hb]

theorem pow_five_add_pow_five_ge (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b ^ 3 + a ^ 3 * b ^ 2 ≤ a ^ 5 + b ^ 5 := by
  have key : 0 ≤ (a ^ 2 - b ^ 2) * (a ^ 3 - b ^ 3) := by
    rcases le_total a b with h | h
    · apply mul_nonneg_of_nonpos_of_nonpos
      · have := pow_le_pow_left₀ ha h 2
        linarith
      · have := pow_le_pow_left₀ ha h 3
        linarith
    · apply mul_nonneg
      · have := pow_le_pow_left₀ hb h 2
        linarith
      · have := pow_le_pow_left₀ hb h 3
        linarith
  nlinarith [key]

theorem exp_le_inv_one_sub (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (by linarith)]
  have h1 := Real.add_one_le_exp (-x)
  have h2 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
  nlinarith [h3, h2]

theorem two_le_exp_add_exp_neg (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by
  have h1 := Real.add_one_le_exp x
  have h2 := Real.add_one_le_exp (-x)
  linarith

theorem choose_mul_factorial_le_pow (n k : ℕ) : Nat.choose n k * Nat.factorial k ≤ n ^ k := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow n k

theorem mediant_between_div (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) (h : a / b ≤ c / d) : a / b ≤ (a + c) / (b + d) ∧ (a + c) / (b + d) ≤ c / d := by
  have h' : a * d ≤ c * b := by
    rw [div_le_div_iff₀ hb hd] at h
    exact h
  have hbd : 0 < b + d := by linarith
  constructor
  · rw [div_le_div_iff₀ hb hbd]
    nlinarith [h']
  · rw [div_le_div_iff₀ hbd hd]
    nlinarith [h']

lemma abs_sin_le_abs_aux_nonneg (x : ℝ) (h : 0 ≤ x) : |Real.sin x| ≤ |x| := by
  rw [abs_of_nonneg h]
  apply abs_le.mpr
  constructor
  · by_cases h1 : x ≤ 1
    · have := Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [Real.pi_gt_three])
      linarith
    · linarith [Real.neg_one_le_sin x]
  · exact Real.sin_le h

theorem abs_sin_le_abs (x : ℝ) : |Real.sin x| ≤ |x| := by
  rcases le_total 0 x with h | h
  · exact abs_sin_le_abs_aux_nonneg x h
  · have := abs_sin_le_abs_aux_nonneg (-x) (by linarith)
    rwa [Real.sin_neg, abs_neg, abs_neg] at this

theorem four_mul_sum_cubes_le_pow_four (n : ℕ) : 4 * ∑ i ∈ Finset.range n, i ^ 3 ≤ n ^ 4 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h : (k+1)^4 = k^4 + 4*k^3 + 6*k^2 + 4*k + 1 := by ring
    rw [h]
    nlinarith [ih, Nat.zero_le (k^2), Nat.zero_le k]

theorem pow_three_le_sq_le_self (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ^ 3 ≤ x ^ 2 ∧ x ^ 2 ≤ x := by
  constructor
  · nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.mpr h1)]
  · nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]

theorem nat_sq_le_two_pow (n : ℕ) (h : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h3 : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
    rw [h3]
    have h2 : 4 * n ≤ n * n := Nat.mul_le_mul_right n hn
    nlinarith [ih, h2, hn]

theorem exists_two_pow_gt (x : ℝ) : ∃ n : ℕ, x < (2 : ℝ) ^ n := by
  exact pow_unbounded_of_one_lt x (by norm_num)

theorem convex_comb_sq_le (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t * a + (1 - t) * b) ^ 2 ≤ t * a ^ 2 + (1 - t) * b ^ 2 := by
  nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg (a - b))]

theorem fib_succ_le_two_pow (n : ℕ) : Nat.fib (n + 1) ≤ 2 ^ n := by
  have key : ∀ n : ℕ, Nat.fib (n + 1) ≤ 2 ^ n ∧ Nat.fib (n + 2) ≤ 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨h2, ?_⟩
      have e : Nat.fib (k + 1 + 2) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      have e1 : (2:ℕ) ^ (k + 1 + 1) = 2 ^ k * 4 := by ring
      have e2 : (2:ℕ) ^ (k + 1) = 2 ^ k * 2 := by ring
      rw [e, e1]
      rw [e2] at h2
      omega
  exact (key n).1

theorem two_pow_le_choose_two_mul (n : ℕ) : 2 ^ n ≤ Nat.choose (2 * n) n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [← Nat.centralBinom_eq_two_mul_choose] at ih
    rw [← Nat.centralBinom_eq_two_mul_choose]
    have h : (k+1) * Nat.centralBinom (k+1) = 2*(2*k+1)*Nat.centralBinom k :=
      Nat.succ_mul_centralBinom_succ k
    have key : (k+1) * 2^(k+1) ≤ (k+1) * Nat.centralBinom (k+1) := by
      rw [h]
      calc (k+1) * 2^(k+1) = (k+1)*2*2^k := by ring
        _ ≤ 2*(2*k+1)*2^k := by
          apply Nat.mul_le_mul_right
          omega
        _ ≤ 2*(2*k+1)*Nat.centralBinom k := Nat.mul_le_mul_left _ ih
    exact Nat.le_of_mul_le_mul_left key (Nat.succ_pos k)

theorem max_add_le_max_add_max (a b c d : ℝ) : max (a + c) (b + d) ≤ max a b + max c d := by
  apply max_le
  · exact add_le_add (le_max_left _ _) (le_max_left _ _)
  · exact add_le_add (le_max_right _ _) (le_max_right _ _)

lemma cheb_aux_pow_succ (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (m : ℕ) :
    x * y ^ m + y * x ^ m ≤ x ^ (m + 1) + y ^ (m + 1) := by
  have key : 0 ≤ (x - y) * (x ^ m - y ^ m) := by
    rcases le_total x y with h | h
    · apply mul_nonneg_of_nonpos_of_nonpos
      · linarith
      · have := pow_le_pow_left₀ hx h m
        linarith
    · apply mul_nonneg
      · linarith
      · have := pow_le_pow_left₀ hy h m
        linarith
  rw [pow_succ, pow_succ]
  nlinarith [key]

theorem add_pow_succ_le_two_pow_mul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) : (x + y) ^ (n + 1) ≤ 2 ^ n * (x ^ (n + 1) + y ^ (n + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have c := cheb_aux_pow_succ x y hx hy (k + 1)
    have h2 : 0 ≤ (2:ℝ) ^ k := by positivity
    have hxy : 0 ≤ x + y := by linarith
    have e1 : x ^ (k + 1 + 1) = x ^ (k + 1) * x := pow_succ _ _
    have e2 : y ^ (k + 1 + 1) = y ^ (k + 1) * y := pow_succ _ _
    have this : (x ^ (k + 1) + y ^ (k + 1)) * (x + y) ≤ 2 * (x ^ (k + 1 + 1) + y ^ (k + 1 + 1)) := by
      rw [e1, e2]
      rw [e1, e2] at c
      nlinarith [c]
    calc (x + y) ^ (k + 1 + 1) = (x + y) ^ (k + 1) * (x + y) := pow_succ _ _
      _ ≤ 2 ^ k * (x ^ (k + 1) + y ^ (k + 1)) * (x + y) :=
          mul_le_mul_of_nonneg_right ih hxy
      _ = 2 ^ k * ((x ^ (k + 1) + y ^ (k + 1)) * (x + y)) := by ring
      _ ≤ 2 ^ k * (2 * (x ^ (k + 1 + 1) + y ^ (k + 1 + 1))) :=
          mul_le_mul_of_nonneg_left this h2
      _ = 2 ^ (k + 1) * (x ^ (k + 1 + 1) + y ^ (k + 1 + 1)) := by ring

theorem mean_log_le_log_arith_mean (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : (Real.log a + Real.log b) / 2 ≤ Real.log ((a + b) / 2) := by
  have hm : 0 < (a + b) / 2 := by linarith
  have h1 : a * b ≤ ((a + b) / 2) ^ 2 := by
    nlinarith [sq_nonneg (a - b)]
  have h2 := Real.log_le_log (mul_pos ha hb) h1
  rw [Real.log_mul ha.ne' hb.ne', Real.log_pow] at h2
  push_cast at h2
  linarith

theorem sqrt_one_add_sq_le (x : ℝ) : Real.sqrt (1 + x ^ 2) ≤ 1 + |x| := by
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith [sq_abs x, abs_nonneg x]

theorem six_le_sum_div_add (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 6 ≤ (a + b) / c + (b + c) / a + (c + a) / b := by
  rw [div_add_div _ _ hc.ne' ha.ne', div_add_div _ _ (mul_pos hc ha).ne' hb.ne', le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (a - c)), mul_nonneg hc.le (sq_nonneg (a - b))]

theorem sq_le_abs_of_abs_le_one (x : ℝ) (h : |x| ≤ 1) : x ^ 2 ≤ |x| := by
  have h0 := abs_nonneg x
  rw [← sq_abs x]
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h)]

theorem two_mul_cross_le_sum_sq (x y z : ℝ) : 2 * (x * y + y * z - z * x) ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
  nlinarith [sq_nonneg (x - y + z)]

theorem sum_sq_le_sq_sum_of_nonneg (n : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) : ∑ i ∈ Finset.range n, (x i) ^ 2 ≤ (∑ i ∈ Finset.range n, x i) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hS : 0 ≤ ∑ i ∈ Finset.range k, x i := Finset.sum_nonneg (fun i _ => hx i)
    nlinarith [mul_nonneg hS (hx k), ih]

theorem three_halves_pow_le_fib (n : ℕ) : ((3 : ℝ) / 2) ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  have key : ∀ n : ℕ, ((3 : ℝ) / 2) ^ n ≤ (Nat.fib (n + 2) : ℝ) ∧ ((3 : ℝ) / 2) ^ (n + 1) ≤ (Nat.fib (n + 3) : ℝ) := by
    intro n
    induction n with
    | zero =>
      have e2 : Nat.fib 2 = 1 := by decide
      have e3 : Nat.fib 3 = 2 := by decide
      simp only [zero_add, pow_zero, pow_one]
      rw [e2, e3]
      norm_num
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨h2, ?_⟩
      have e : Nat.fib (k + 1 + 3) = Nat.fib (k + 2) + Nat.fib (k + 2 + 1) := by
        rw [show k + 1 + 3 = (k + 2) + 2 by ring]
        exact Nat.fib_add_two
      rw [e]
      push_cast
      have h2' : ((3 : ℝ) / 2) ^ (k + 1) ≤ (Nat.fib (k + 2 + 1) : ℝ) := h2
      have p1 : ((3 : ℝ) / 2) ^ (k + 1) = ((3 : ℝ) / 2) ^ k * (3 / 2) := pow_succ _ _
      have p2 : ((3 : ℝ) / 2) ^ (k + 1 + 1) = ((3 : ℝ) / 2) ^ k * (3 / 2) * (3 / 2) := by
        rw [pow_succ, pow_succ]
      have h0 : 0 ≤ ((3 : ℝ) / 2) ^ k := by positivity
      rw [p2]
      rw [p1] at h2'
      nlinarith [h0, h1, h2']
  exact (key n).1

theorem abs_mul_le_half_sq_add_sq (a b : ℝ) : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]

theorem one_sub_sum_le_prod_one_sub (n : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) : 1 - ∑ i ∈ Finset.range n, x i ≤ ∏ i ∈ Finset.range n, (1 - x i) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hS : 0 ≤ ∑ i ∈ Finset.range k, x i := Finset.sum_nonneg (fun i _ => (hx i).1)
    have h1 : 0 ≤ 1 - x k := sub_nonneg.mpr (hx k).2
    have h2 := mul_le_mul_of_nonneg_right ih h1
    have h3 := mul_nonneg hS (hx k).1
    nlinarith [h2, h3]

end Inequalities
