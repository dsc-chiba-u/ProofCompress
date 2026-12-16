import Mathlib

namespace Inequalities

theorem sqrt_mul_le_arith_mean (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a * b) ≤ (a + b) / 2 := by
  rw [Real.sqrt_mul ha b]
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]

theorem two_le_add_inv (x : ℝ) (hx : 0 < x) : 2 ≤ x + 1 / x := by
  rw [← sub_nonneg]
  have h : x + 1 / x - 2 = (x - 1) ^ 2 / x := by
    field_simp
    ring
  rw [h]
  positivity

theorem div_one_add_sq_le_half (x : ℝ) : x / (1 + x ^ 2) ≤ 1 / 2 := by
  have h : 0 < 1 + x ^ 2 := by positivity
  rw [div_le_iff₀ h]
  nlinarith [sq_nonneg (x - 1)]

theorem sqrt_add_le_sqrt_add_sqrt (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  have h3 := Real.sqrt_nonneg a
  have h4 := Real.sqrt_nonneg b
  nlinarith [mul_nonneg h3 h4]

theorem factorial_le_pow_self (n : ℕ) : n.factorial ≤ n ^ n := by
  first
  | exact Nat.factorial_le_pow n
  | induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.factorial_succ, pow_succ, mul_comm ((n+1)^n)]
      exact Nat.mul_le_mul_left _ (le_trans ih (Nat.pow_le_pow_left (Nat.le_succ n) n))

theorem sum_inv_mul_succ_lt_one (n : ℕ) : ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) < 1 := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = 1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
      have h3 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp
      ring
  rw [h n]
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

theorem cube_le_sq_of_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ^ 3 ≤ x ^ 2 := by
  nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h1)]

theorem sqrt_le_half_add_one (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ≤ (x + 1) / 2 := by
  have h := Real.sq_sqrt hx
  nlinarith [sq_nonneg (Real.sqrt x - 1), Real.sqrt_nonneg x]

theorem rearrangement_two_terms (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : a * d + b * c ≤ a * c + b * d := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)]

theorem four_div_add_le_inv_add_inv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 / (a + b) ≤ 1 / a + 1 / b := by
  have h : 1 / a + 1 / b - 4 / (a + b) = (a - b) ^ 2 / (a * b * (a + b)) := by
    field_simp
    ring
  have h2 : 0 ≤ (a - b) ^ 2 / (a * b * (a + b)) := by positivity
  linarith

theorem two_le_div_add_div (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 ≤ a / b + b / a := by
  rw [div_add_div _ _ hb.ne' ha.ne', le_div_iff₀ (mul_pos hb ha)]
  nlinarith [sq_nonneg (a - b)]

theorem pairwise_sum_le_third_of_add_eq_one (a b c : ℝ) (h : a + b + c = 1) : a * b + b * c + c * a ≤ 1 / 3 := by
  have hc : c = 1 - a - b := by linarith
  subst hc
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - (1 - a - b)), sq_nonneg ((1 - a - b) - a)]

theorem sqrt_sq_add_sq_le_abs_add_abs (x y : ℝ) : Real.sqrt (x ^ 2 + y ^ 2) ≤ |x| + |y| := by
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith [sq_abs x, sq_abs y, abs_nonneg x, abs_nonneg y, mul_nonneg (abs_nonneg x) (abs_nonneg y)]

theorem two_mul_choose_two_le_sq (n : ℕ) : 2 * n.choose 2 ≤ n ^ 2 := by
  rw [Nat.choose_two_right]
  have h2 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h1 : ∀ x : ℕ, 2 * (x / 2) ≤ x := by
    intro x
    omega
  have := h1 (n * (n - 1))
  rw [sq]
  omega

theorem abs_add_three_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  have h1 := abs_add_le (a + b) c
  have h2 := abs_add_le a b
  linarith

theorem one_sub_le_inv_one_add (x : ℝ) (hx : 0 ≤ x) : 1 - x ≤ 1 / (1 + x) := by
  have h : 0 < 1 + x := by linarith
  rw [le_div_iff₀ h]
  nlinarith [sq_nonneg x]

theorem sqrt_one_add_le_one_add_half (x : ℝ) (hx : -1 ≤ x) : Real.sqrt (1 + x) ≤ 1 + x / 2 := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · linarith
  · nlinarith [sq_nonneg x]

theorem nat_add_le_mul_add_one (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ a * b + 1 := by
  obtain ⟨x, rfl⟩ : ∃ x, a = x + 1 := ⟨a - 1, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = y + 1 := ⟨b - 1, by omega⟩
  nlinarith [Nat.zero_le (x*y)]

theorem three_mul_sub_two_le_cube (x : ℝ) (hx : 0 ≤ x) : 3 * x - 2 ≤ x ^ 3 := by
  have h : 0 ≤ (x - 1) ^ 2 * (x + 2) := mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith [h]

theorem exp_le_inv_one_sub (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (by linarith)]
  have h := Real.add_one_le_exp (-x)
  have h2 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 := mul_le_mul_of_nonneg_left h (Real.exp_pos x).le
  nlinarith [h3, h2]

theorem div_one_add_le_log_one_add (x : ℝ) (hx : 0 ≤ x) : x / (1 + x) ≤ Real.log (1 + x) := by
  have hpos : (0:ℝ) < 1 + x := by linarith
  have hne : (1 + x) ≠ 0 := ne_of_gt hpos
  have h := Real.one_sub_inv_le_log_of_pos hpos
  have e : 1 - (1 + x)⁻¹ = x / (1 + x) := by
    field_simp <;> ring
  rw [e] at h
  exact h

theorem add_cube_le_four_mul_sum_cubes (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

theorem mul_le_avg_cube_three (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : a * b * c ≤ ((a + b + c) / 3) ^ 3 := by
  nlinarith [mul_nonneg ha (sq_nonneg (a - b)), mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg ha (sq_nonneg (a - c)),
    mul_nonneg hb (sq_nonneg (a - b)), mul_nonneg hb (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (a - c)),
    mul_nonneg hc (sq_nonneg (a - b)), mul_nonneg hc (sq_nonneg (b - c)), mul_nonneg hc (sq_nonneg (a - c))]

theorem mixed_fifth_pow_le_sum_fifth_pow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 ≤ a ^ 5 + b ^ 5 := by
  have key : 0 ≤ (a ^ 3 - b ^ 3) * (a ^ 2 - b ^ 2) := by
    rcases le_total a b with h | h
    · have h3 : a ^ 3 ≤ b ^ 3 := by
        first
          | exact pow_le_pow_left₀ ha h 3
          | exact pow_le_pow_left ha h 3
      have h2 : a ^ 2 ≤ b ^ 2 := by
        first
          | exact pow_le_pow_left₀ ha h 2
          | exact pow_le_pow_left ha h 2
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have h3 : b ^ 3 ≤ a ^ 3 := by
        first
          | exact pow_le_pow_left₀ hb h 3
          | exact pow_le_pow_left hb h 3
      have h2 : b ^ 2 ≤ a ^ 2 := by
        first
          | exact pow_le_pow_left₀ hb h 2
          | exact pow_le_pow_left hb h 2
      exact mul_nonneg (by linarith) (by linarith)
  nlinarith [key]

theorem exp_neg_le_inv_one_add (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  have h1 : 1 + x ≤ Real.exp x := by
    have := Real.add_one_le_exp x
    linarith
  have hpos : 0 < 1 + x := by linarith
  have h2 : 1 / Real.exp x ≤ 1 / (1 + x) := one_div_le_one_div_of_le hpos h1
  have h3 : Real.exp (-x) = 1 / Real.exp x := by
    rw [Real.exp_neg, one_div]
  rw [h3]
  exact h2

theorem prod_one_add_le_exp_sum (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) : ∏ i ∈ Finset.range n, (1 + f i) ≤ Real.exp (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
    apply mul_le_mul ih
    · have := Real.add_one_le_exp (f n)
      linarith
    · have := hf n
      linarith
    · exact (Real.exp_pos _).le

theorem three_pow_le_factorial_of_seven_le (n : ℕ) (h : 7 ≤ n) : 3 ^ n ≤ n.factorial := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ, Nat.factorial_succ]
    calc 3 ^ n * 3 ≤ n.factorial * 3 := Nat.mul_le_mul_right 3 ih
      _ ≤ n.factorial * (n + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (n + 1) * n.factorial := Nat.mul_comm _ _

theorem pow_four_le_two_pow_of_sixteen_le (n : ℕ) (h : 16 ≤ n) : n ^ 4 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h2 : 16*n^3 ≤ n^4 := by
      have : n^4 = n*n^3 := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ hn
    have h3 : 16*n^2 ≤ n^3 := by
      have : n^3 = n*n^2 := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ hn
    have h4 : 16*n ≤ n^2 := by
      have : n^2 = n*n := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ hn
    have h1 : (n+1)^4 ≤ 2 * n^4 := by
      nlinarith [h2, h3, h4, hn]
    calc (n+1)^4 ≤ 2*n^4 := h1
      _ ≤ 2*2^n := by omega
      _ = 2^(n+1) := by ring

theorem self_le_exp_sub_one (x : ℝ) : x ≤ Real.exp (x - 1) := by
  have h := Real.add_one_le_exp (x - 1)
  rwa [sub_add_cancel] at h

theorem cube_sum_le_nine_mul_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b + c) ^ 3 ≤ 9 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  have h1 := mul_nonneg (add_nonneg ha hb) (sq_nonneg (a-b))
  have h2 := mul_nonneg (add_nonneg hb hc) (sq_nonneg (b-c))
  have h3 := mul_nonneg (add_nonneg ha hc) (sq_nonneg (a-c))
  have habc : 0 ≤ a + b + c := by linarith
  have h4 := mul_nonneg habc (sq_nonneg (a-b))
  have h5 := mul_nonneg habc (sq_nonneg (b-c))
  have h6 := mul_nonneg habc (sq_nonneg (a-c))
  nlinarith [h1, h2, h3, h4, h5, h6]

theorem two_mul_sub_le_sq_div (a b : ℝ) (hb : 0 < b) : 2 * a - b ≤ a ^ 2 / b := by
  rw [le_div_iff₀ hb]
  nlinarith [sq_nonneg (a - b)]

theorem three_quarter_sq_add_le_sq_add_mul_add_sq (a b : ℝ) : 3 / 4 * (a + b) ^ 2 ≤ a ^ 2 + a * b + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem mul_exp_neg_le_exp_neg_one (x : ℝ) : x * Real.exp (-x) ≤ Real.exp (-1) := by
  have h : x ≤ Real.exp (x-1) := by
    have := Real.add_one_le_exp (x-1)
    linarith
  have h2 : Real.exp (-1) = Real.exp (x-1) * Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

theorem one_add_pow_le_inv_one_sub_mul_nat (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (h : (n : ℝ) * x < 1) : (1 + x) ^ n ≤ 1 / (1 - (n : ℝ) * x) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  · have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    have hxn : x ≤ (n:ℝ) * x := by nlinarith
    have hx1 : x < 1 := by linarith
    have hpos : 0 < 1 - (n:ℝ) * x := by linarith
    rw [le_div_iff₀ hpos]
    have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ -x by linarith) n
    have h1 : (1 + x) ^ n * (1 + -x) ^ n ≤ 1 := by
      rw [← mul_pow]
      apply pow_le_one₀
      · nlinarith
      · nlinarith
    calc (1 + x) ^ n * (1 - (n:ℝ) * x) ≤ (1 + x) ^ n * (1 + -x) ^ n := by
          apply mul_le_mul_of_nonneg_left
          · linarith
          · positivity
      _ ≤ 1 := h1

theorem one_sub_sum_le_prod_one_sub (f : ℕ → ℝ) (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) (n : ℕ) : 1 - ∑ i ∈ Finset.range n, f i ≤ ∏ i ∈ Finset.range n, (1 - f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hS : 0 ≤ ∑ i ∈ Finset.range n, f i := Finset.sum_nonneg (fun i _ => h0 i)
    have hn : 0 ≤ 1 - f n := sub_nonneg.mpr (h1 n)
    have h2 := mul_le_mul_of_nonneg_right ih hn
    have h3 : 0 ≤ (∑ i ∈ Finset.range n, f i) * f n := mul_nonneg hS (h0 n)
    nlinarith

theorem two_sub_le_inv (x : ℝ) (hx : 0 < x) : 2 - x ≤ 1 / x := by
  rw [le_div_iff₀ hx]
  nlinarith [sq_nonneg (x - 1)]

theorem nat_add_div_le_div_add_div_add_one (a b c : ℕ) (hc : 0 < c) : (a + b) / c ≤ a / c + b / c + 1 := by
  have h : (a + b) / c < a / c + b / c + 2 := by
    rw [Nat.div_lt_iff_lt_mul hc]
    have h1 := Nat.div_add_mod a c
    have h2 := Nat.div_add_mod b c
    have h3 := Nat.mod_lt a hc
    have h4 := Nat.mod_lt b hc
    have e : (a / c + b / c + 2) * c = c * (a / c) + c * (b / c) + 2 * c := by ring
    rw [e]
    linarith
  omega

theorem cube_le_cube_of_le (a b : ℝ) (h : a ≤ b) : a ^ 3 ≤ b ^ 3 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg (add_nonneg (sq_nonneg (a+b)) (sq_nonneg a)) (sq_nonneg b))]

theorem mul_add_add_le_sq_add_sq_add_one (x y : ℝ) : x * y + x + y ≤ x ^ 2 + y ^ 2 + 1 := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x - 1), sq_nonneg (y - 1)]

theorem five_mul_le_two_pow_of_five_le (n : ℕ) (h : 5 ≤ n) : 5 * n ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    omega

theorem sum_range_factorial_le_factorial (n : ℕ) : ∑ i ∈ Finset.range n, i.factorial ≤ n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases n with _ | n
    · simp
    · have h := Nat.factorial_succ (n+1)
      have hp := Nat.factorial_pos (n+1)
      nlinarith [h, hp, ih, Nat.zero_le (n * (n+1).factorial)]

theorem fib_add_three_le_three_mul_fib_succ (n : ℕ) : Nat.fib (n + 3) ≤ 3 * Nat.fib (n + 1) := by
  have h1 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two (n := n + 1)
  have h2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two (n := n)
  have h3 : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_mono (Nat.le_succ n)
  omega

theorem six_mul_choose_three_le_cube (n : ℕ) : 6 * n.choose 3 ≤ n ^ 3 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  have h2 := Nat.descFactorial_le_pow n 3
  have h3 : Nat.factorial 3 = 6 := rfl
  rw [h3] at h
  rw [← h]
  exact h2

theorem abs_pow_succ_le_abs_of_abs_le_one (x : ℝ) (h : |x| ≤ 1) (n : ℕ) : |x| ^ (n + 1) ≤ |x| := by
  rw [pow_succ]
  exact mul_le_of_le_one_left (abs_nonneg x) (pow_le_one₀ (abs_nonneg x) h)

theorem one_add_inv_pow_lt_three (n : ℕ) (h : 1 ≤ n) : (1 + 1 / (n : ℝ)) ^ n < 3 := by
  have hn : (0:ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one h)
  have h1 : 1/(n:ℝ) + 1 < Real.exp (1/(n:ℝ)) := Real.add_one_lt_exp (by positivity)
  have h2 : (1 + 1/(n:ℝ))^n < (Real.exp (1/(n:ℝ)))^n := by
    apply pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)
  have h3 : (Real.exp (1/(n:ℝ)))^n = Real.exp 1 := by
    rw [← Real.exp_nat_mul, mul_one_div_cancel hn.ne']
  have h4 := Real.exp_one_lt_d9
  rw [h3] at h2
  norm_num at h4
  linarith

theorem abs_mul_add_mul_le_sqrt_prod (a b c d : ℝ) : |a * c + b * d| ≤ Real.sqrt ((a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2)) := by
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (a*d - b*c)]

theorem sq_add_le_mul_sq_add_inv_mul_sq (a b ε : ℝ) (hε : 0 < ε) : (a + b) ^ 2 ≤ (1 + ε) * a ^ 2 + (1 + 1 / ε) * b ^ 2 := by
  have h : (1 + ε) * a^2 + (1 + 1/ε) * b^2 - (a+b)^2 = (ε*a - b)^2 / ε := by
    field_simp
    ring
  have h2 : 0 ≤ (ε*a - b)^2 / ε := by positivity
  linarith

theorem three_quarters_le_sq_add_self_add_one (x : ℝ) : 3 / 4 ≤ x ^ 2 + x + 1 := by
  nlinarith [sq_nonneg (x + 1/2)]

theorem sqrt_sq_add_one_le_abs_add_one (x : ℝ) : Real.sqrt (x ^ 2 + 1) ≤ |x| + 1 := by
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith [sq_abs x, abs_nonneg x]

theorem mixed_pow_five_le_sum_pow_five (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 4 * b + a * b ^ 4 ≤ a ^ 5 + b ^ 5 := by
  have h : 0 ≤ (a-b)^2 * ((a+b)*(a^2+b^2)) := by positivity
  nlinarith [h]

theorem sq_add_le_mul_sq_add_one (x y : ℝ) : (x + y) ^ 2 ≤ (x ^ 2 + 1) * (y ^ 2 + 1) := by
  nlinarith [sq_nonneg (x*y-1)]

theorem neg_half_le_div_one_add_sq (x : ℝ) : -(1 / 2) ≤ x / (1 + x ^ 2) := by
  have h : (0:ℝ) < 1 + x ^ 2 := by positivity
  rw [le_div_iff₀ h]
  nlinarith [sq_nonneg (x + 1)]

theorem cube_mul_one_sub_le_27_div_256 (x : ℝ) : x ^ 3 * (1 - x) ≤ 27 / 256 := by
  have h : 0 ≤ x^2 + x/2 + 3/16 := by nlinarith [sq_nonneg (x + 1/4)]
  nlinarith [mul_nonneg (sq_nonneg (x - 3/4)) h]

theorem sq_mul_one_sub_sq_le_sixteenth (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : (x * (1 - x)) ^ 2 ≤ 1 / 16 := by
  have ht0 : 0 ≤ x * (1 - x) := mul_nonneg h0 (by linarith)
  have ht1 : x * (1 - x) ≤ 1/4 := by nlinarith [sq_nonneg (x - 1/2)]
  nlinarith [ht0, ht1, mul_nonneg ht0 (sub_nonneg.mpr ht1)]

theorem half_le_sq_add_sq_of_add_eq_one (a b : ℝ) (h : a + b = 1) : 1 / 2 ≤ a ^ 2 + b ^ 2 := by
  have hb : b = 1 - a := by linarith
  subst hb
  nlinarith [sq_nonneg (a - 1/2)]

theorem inv_two_mul_sqrt_succ_le_sqrt_succ_sub_sqrt (x : ℝ) (hx : 0 ≤ x) : 1 / (2 * Real.sqrt (x + 1)) ≤ Real.sqrt (x + 1) - Real.sqrt x := by
  have ha : 0 < Real.sqrt (x+1) := Real.sqrt_pos.mpr (by linarith)
  have ha2 : Real.sqrt (x+1) ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
  have hb2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt (x+1) - Real.sqrt x)]

theorem one_add_add_sq_div_two_le_exp (x : ℝ) (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  first
  | exact Real.quadratic_le_exp_of_nonneg hx
  | (have h := Real.sum_le_exp_of_nonneg hx 3
     simp [Finset.sum_range_succ, Nat.factorial] at h
     linarith)

theorem ceil_add_ceil_le_ceil_add_add_one (x y : ℝ) : ⌈x⌉ + ⌈y⌉ ≤ ⌈x + y⌉ + 1 := by
  have h1 := Int.ceil_lt_add_one x
  have h2 := Int.ceil_lt_add_one y
  have h3 := Int.le_ceil (x + y)
  have h : ((⌈x⌉ + ⌈y⌉ : ℤ) : ℝ) < ((⌈x + y⌉ + 2 : ℤ) : ℝ) := by
    push_cast
    linarith
  have h' : ⌈x⌉ + ⌈y⌉ < ⌈x + y⌉ + 2 := by exact_mod_cast h
  omega

theorem cube_le_three_pow (n : ℕ) : n ^ 3 ≤ 3 ^ n := by
  by_cases h : n < 3
  · interval_cases n <;> norm_num
  · push_neg at h
    induction n, h using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have a1 : 3 * k ^ 2 ≤ k * k ^ 2 := Nat.mul_le_mul_right (k ^ 2) hk
      have a2 : 3 * k ≤ k * k := Nat.mul_le_mul_right k hk
      have h1 : (k+1)^3 ≤ 3 * k^3 := by nlinarith [a1, a2]
      calc (k+1)^3 ≤ 3*k^3 := h1
        _ ≤ 3*3^k := by linarith
        _ = 3^(k+1) := by ring

theorem sum_inv_succ_le_card (n : ℕ) : ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ≤ (n : ℝ) := by
  calc ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ≤ ∑ i ∈ Finset.range n, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have h : (0:ℝ) < (i:ℝ) + 1 := by positivity
        rw [div_le_one h]
        have : (0:ℝ) ≤ (i:ℝ) := Nat.cast_nonneg i
        linarith
    _ = (n:ℝ) := by simp

theorem half_pow_le_inv_succ (n : ℕ) : (1 / 2 : ℝ) ^ n ≤ 1 / ((n : ℝ) + 1) := by
  have h : ∀ n : ℕ, (n : ℝ) + 1 ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [pow_succ]
      have : (0:ℝ) ≤ k := Nat.cast_nonneg k
      linarith
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) (h n)

theorem two_pow_pred_le_factorial (n : ℕ) : 2 ^ (n - 1) ≤ n.factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [Nat.factorial_succ (m+1), pow_succ]
      nlinarith [ih, Nat.factorial_pos (m+1)]

theorem three_mul_sub_two_mul_le_cube_div_sq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) : 3 * a - 2 * b ≤ a ^ 3 / b ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg (a-b)) (by positivity : (0:ℝ) ≤ a+2*b)]

end Inequalities
