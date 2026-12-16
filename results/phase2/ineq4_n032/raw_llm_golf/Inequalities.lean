import Mathlib

namespace Inequalities

theorem factorial_le_pow_self (n : ℕ) : n.factorial ≤ n ^ n := Nat.factorial_le_pow n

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
  rw [h]
  linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]

theorem cube_le_sq_of_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ^ 3 ≤ x ^ 2 := pow_le_pow_of_le_one h0 h1 (by norm_num)

theorem rearrangement_two_terms (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : a * d + b * c ≤ a * c + b * d := by nlinarith

theorem four_div_add_le_inv_add_inv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 / (a + b) ≤ 1 / a + 1 / b := by
  rw [div_add_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (a - b)]

theorem two_le_div_add_div (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 ≤ a / b + b / a := by
  rw [div_add_div _ _ hb.ne' ha.ne', le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a - b)]

theorem pairwise_sum_le_third_of_add_eq_one (a b c : ℝ) (h : a + b + c = 1) : a * b + b * c + c * a ≤ 1 / 3 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem sqrt_sq_add_sq_le_abs_add_abs (x y : ℝ) : Real.sqrt (x ^ 2 + y ^ 2) ≤ |x| + |y| := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_abs x, sq_abs y, mul_nonneg (abs_nonneg x) (abs_nonneg y)]⟩

theorem sqrt_one_add_le_one_add_half (x : ℝ) (hx : -1 ≤ x) : Real.sqrt (1 + x) ≤ 1 + x / 2 := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · linarith
  · nlinarith [sq_nonneg x]

theorem add_cube_le_four_mul_sum_cubes (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  nlinarith [sq_nonneg (a - b)]

theorem mul_exp_le_exp_sub_one_add (x y : ℝ) : x * Real.exp y ≤ Real.exp (x - 1 + y) := by
  rw [Real.exp_add]
  gcongr
  linarith [Real.add_one_le_exp (x - 1)]

theorem exp_neg_le_inv_one_add (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp x])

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

theorem self_le_exp_sub_one (x : ℝ) : x ≤ Real.exp (x - 1) := by
  simpa using mul_exp_le_exp_sub_one_add x 0

theorem two_mul_sub_le_sq_div (a b : ℝ) (hb : 0 < b) : 2 * a - b ≤ a ^ 2 / b := by
  rw [le_div_iff₀ hb]
  nlinarith [sq_nonneg (a - b)]

theorem mul_exp_neg_le_exp_neg_one (x : ℝ) : x * Real.exp (-x) ≤ Real.exp (-1) := by
  convert mul_exp_le_exp_sub_one_add x (-x) using 2
  ring

theorem one_add_pow_le_inv_one_sub_mul_nat (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (h : (n : ℝ) * x < 1) : (1 + x) ^ n ≤ 1 / (1 - (n : ℝ) * x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx1 : x < 1 := by nlinarith
  rw [le_div_iff₀ (by linarith)]
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ -x by linarith) n
  calc (1 + x) ^ n * (1 - (n:ℝ) * x) ≤ (1 + x) ^ n * (1 + -x) ^ n := by
        gcongr
        linarith
    _ ≤ 1 := by
        rw [← mul_pow]
        exact pow_le_one₀ (by nlinarith) (by nlinarith)

theorem two_sub_le_inv (x : ℝ) (hx : 0 < x) : 2 - x ≤ 1 / x := by
  rw [le_div_iff₀ hx]
  nlinarith [sq_nonneg (x - 1)]

theorem nat_add_div_le_div_add_div_add_one (a b c : ℕ) (hc : 0 < c) : (a + b) / c ≤ a / c + b / c + 1 := by rw [Nat.add_div hc]; split_ifs <;> omega

theorem mul_add_add_le_sq_add_sq_add_one (x y : ℝ) : x * y + x + y ≤ x ^ 2 + y ^ 2 + 1 := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x + y - 2)]

theorem five_mul_le_two_pow_of_five_le (n : ℕ) (h : 5 ≤ n) : 5 * n ≤ 2 ^ n := by
  induction n, h using Nat.le_induction
  · decide
  · rw [pow_succ]; omega

theorem sum_range_factorial_le_factorial (n : ℕ) : ∑ i ∈ Finset.range n, i.factorial ≤ n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ]
    rcases n with _ | n
    · simp
    · nlinarith [Nat.zero_le (n * (n+1).factorial)]

theorem fib_add_three_le_three_mul_fib_succ (n : ℕ) : Nat.fib (n + 3) ≤ 3 * Nat.fib (n + 1) := by
  have : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two (n := n + 1)
  have := @Nat.fib_add_two n
  have : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_mono (Nat.le_succ n)
  omega

theorem one_add_inv_pow_lt_three (n : ℕ) (h : 1 ≤ n) : (1 + 1 / (n : ℝ)) ^ n < 3 := by
  have hn : (0:ℝ) < n := Nat.cast_pos.2 h
  have h4 := Real.exp_one_lt_d9
  norm_num at h4
  calc (1 + 1/(n:ℝ))^n < (Real.exp (1/(n:ℝ)))^n :=
        pow_lt_pow_left₀ (by linarith [Real.add_one_lt_exp (by positivity : 1/(n:ℝ) ≠ 0)]) (by positivity) (by omega)
    _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_one_div_cancel hn.ne']
    _ < 3 := by linarith

theorem sqrt_sq_add_one_le_abs_add_one (x : ℝ) : Real.sqrt (x ^ 2 + 1) ≤ |x| + 1 := by
  rw [Real.sqrt_le_iff]; constructor <;> nlinarith [sq_abs x, abs_nonneg x]

theorem cube_mul_one_sub_le_27_div_256 (x : ℝ) : x ^ 3 * (1 - x) ≤ 27 / 256 := by nlinarith [sq_nonneg ((x-3/4)*(x+1/4)), sq_nonneg (x-3/4)]

theorem sq_mul_one_sub_sq_le_sixteenth (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : (x * (1 - x)) ^ 2 ≤ 1 / 16 := by nlinarith [mul_nonneg (sq_nonneg (x - 1/2)) (mul_nonneg h0 (sub_nonneg.mpr h1)), sq_nonneg (x - 1/2)]

theorem inv_two_mul_sqrt_succ_le_sqrt_succ_sub_sqrt (x : ℝ) (hx : 0 ≤ x) : 1 / (2 * Real.sqrt (x + 1)) ≤ Real.sqrt (x + 1) - Real.sqrt x := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt (x+1) - Real.sqrt x), Real.sq_sqrt hx, Real.sq_sqrt (by linarith : (0:ℝ) ≤ x+1)]

theorem one_add_add_sq_div_two_le_exp (x : ℝ) (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 ≤ Real.exp x := Real.quadratic_le_exp_of_nonneg hx

theorem ceil_add_ceil_le_ceil_add_add_one (x y : ℝ) : ⌈x⌉ + ⌈y⌉ ≤ ⌈x + y⌉ + 1 := Int.ceil_add_ceil_le x y

theorem sum_inv_succ_le_card (n : ℕ) : ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ≤ (n : ℝ) := by
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  exact div_le_one_of_le₀ (by simp) (by positivity)

theorem half_pow_le_inv_succ (n : ℕ) : (1 / 2 : ℝ) ^ n ≤ 1 / ((n : ℝ) + 1) := by
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.lt_two_pow_self)

theorem three_mul_sub_two_mul_le_cube_div_sq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) : 3 * a - 2 * b ≤ a ^ 3 / b ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg (a-b)) (by positivity : 0 ≤ a+2*b)]

end Inequalities
