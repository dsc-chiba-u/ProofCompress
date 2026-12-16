import Mathlib

namespace Inequalities

theorem five_mul_le_two_pow_of_five_le (n : ℕ) (h : 5 ≤ n) : 5 * n ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h2 : 5 ≤ 2 ^ n := by omega
    rw [pow_succ]
    omega

theorem four_div_add_le_inv_add_inv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 / (a + b) ≤ 1 / a + 1 / b := by
  rw [div_add_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (a - b)]

theorem pairwise_sum_le_third_of_add_eq_one (a b c : ℝ) (h : a + b + c = 1) : a * b + b * c + c * a ≤ 1 / 3 := by
  have hc : c = 1 - a - b := by linarith
  subst hc
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - (1 - a - b)), sq_nonneg ((1 - a - b) - a)]

theorem half_pow_le_inv_succ (n : ℕ) : (1 / 2 : ℝ) ^ n ≤ 1 / ((n : ℝ) + 1) := by
  have h : ∀ m : ℕ, (m:ℝ) + 1 ≤ 2 ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ k ih =>
      push_cast
      rw [pow_succ]
      have : (0:ℝ) ≤ k := Nat.cast_nonneg k
      linarith
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) (h n)

theorem one_add_pow_le_inv_one_sub_mul_nat (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (h : (n : ℝ) * x < 1) : (1 + x) ^ n ≤ 1 / (1 - (n : ℝ) * x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hx1 : x < 1 := by nlinarith
    have hpos : 0 < 1 - (n:ℝ) * x := by linarith
    rw [le_div_iff₀ hpos]
    have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ -x by linarith) n
    have h1 : (1+x)^n * (1 - (n:ℝ)*x) ≤ (1+x)^n * (1 + -x)^n := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    have h2 : (1+x)^n*(1+-x)^n = (1 - x^2)^n := by
      rw [← mul_pow]; congr 1; ring
    have h3 : (1-x^2)^n ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
    linarith

theorem nat_add_div_le_div_add_div_add_one (a b c : ℕ) (hc : 0 < c) : (a + b) / c ≤ a / c + b / c + 1 := by
  have h1 := Nat.div_add_mod a c
  have h2 := Nat.div_add_mod b c
  have h3 := Nat.mod_lt a hc
  have h4 := Nat.mod_lt b hc
  have : (a + b) / c < a / c + b / c + 1 + 1 := by
    rw [Nat.div_lt_iff_lt_mul hc]
    nlinarith
  omega

theorem fib_add_three_le_three_mul_fib_succ (n : ℕ) : Nat.fib (n + 3) ≤ 3 * Nat.fib (n + 1) := by
  have h1 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two (n := n + 1)
  have h2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have h3 : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_mono (Nat.le_succ n)
  omega

theorem add_cube_le_four_mul_sum_cubes (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  have h := mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))
  nlinarith [h]

theorem ceil_add_ceil_le_ceil_add_add_one (x y : ℝ) : ⌈x⌉ + ⌈y⌉ ≤ ⌈x + y⌉ + 1 := by
  have h1 := Int.ceil_lt_add_one x
  have h2 := Int.ceil_lt_add_one y
  have h3 := Int.le_ceil (x + y)
  have h4 : (((⌈x⌉ + ⌈y⌉ : ℤ)) : ℝ) < (((⌈x + y⌉ + 2 : ℤ)) : ℝ) := by
    push_cast
    linarith
  have h5 : ⌈x⌉ + ⌈y⌉ < ⌈x + y⌉ + 2 := by exact_mod_cast h4
  omega

theorem cube_le_sq_of_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ^ 3 ≤ x ^ 2 := by
  have h : x ^ 2 * (1 - x) ≥ 0 := mul_nonneg (sq_nonneg x) (by linarith)
  nlinarith [h]

theorem mul_exp_neg_le_exp_neg_one (x : ℝ) : x * Real.exp (-x) ≤ Real.exp (-1) := by
  have h := Real.add_one_le_exp (x - 1)
  have h2 : 0 < Real.exp (-x) := Real.exp_pos _
  calc x * Real.exp (-x) ≤ Real.exp (x - 1) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right (by linarith) h2.le
    _ = Real.exp (-1) := by
        rw [← Real.exp_add]; congr 1; ring

theorem self_le_exp_sub_one (x : ℝ) : x ≤ Real.exp (x - 1) := by
  have h := Real.add_one_le_exp (x - 1)
  linarith

theorem exp_neg_le_inv_one_add (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  have h := Real.add_one_le_exp x
  have hp : 0 < Real.exp (-x) := Real.exp_pos _
  rw [le_div_iff₀ (by linarith)]
  calc Real.exp (-x) * (1 + x) ≤ Real.exp (-x) * Real.exp x :=
        mul_le_mul_of_nonneg_left (by linarith) hp.le
    _ = 1 := by rw [← Real.exp_add]; simp

theorem mul_add_add_le_sq_add_sq_add_one (x y : ℝ) : x * y + x + y ≤ x ^ 2 + y ^ 2 + 1 := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x - 1), sq_nonneg (y - 1)]

theorem sqrt_sq_add_sq_le_abs_add_abs (x y : ℝ) : Real.sqrt (x ^ 2 + y ^ 2) ≤ |x| + |y| := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [sq_abs x, sq_abs y, abs_nonneg x, abs_nonneg y, mul_nonneg (abs_nonneg x) (abs_nonneg y)]

theorem sqrt_one_add_le_one_add_half (x : ℝ) (hx : -1 ≤ x) : Real.sqrt (1 + x) ≤ 1 + x / 2 := by
  rw [Real.sqrt_le_iff]
  refine ⟨by linarith, ?_⟩
  nlinarith [sq_nonneg x]

lemma sum_inv_mul_succ_closed_aux (n : ℕ) : ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : (k:ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k:ℝ) + 2 ≠ 0 := by positivity
    have h3 : (k:ℝ) + 1 + 1 = k + 2 := by ring
    rw [h3]
    field_simp
    ring

theorem sum_inv_mul_succ_lt_one (n : ℕ) : ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) < 1 := by
  rw [sum_inv_mul_succ_closed_aux]
  have hk : (0:ℝ) ≤ n := Nat.cast_nonneg n
  rw [div_lt_one (by positivity)]
  linarith

theorem cube_mul_one_sub_le_27_div_256 (x : ℝ) : x ^ 3 * (1 - x) ≤ 27 / 256 := by
  have h : 0 ≤ x ^ 2 + x / 2 + 3 / 16 := by nlinarith [sq_nonneg (x + 1/4)]
  nlinarith [mul_nonneg (sq_nonneg (x - 3/4)) h]

theorem factorial_le_pow_self (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ, mul_comm ((n+1) ^ n) (n+1)]
    apply Nat.mul_le_mul_left
    exact le_trans ih (Nat.pow_le_pow_left (Nat.le_succ n) n)

theorem sqrt_sq_add_one_le_abs_add_one (x : ℝ) : Real.sqrt (x ^ 2 + 1) ≤ |x| + 1 := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [sq_abs x, abs_nonneg x]

theorem rearrangement_two_terms (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : a * d + b * c ≤ a * c + b * d := by
  nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hcd)]

theorem sq_mul_one_sub_sq_le_sixteenth (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : (x * (1 - x)) ^ 2 ≤ 1 / 16 := by
  have ht0 : 0 ≤ x * (1 - x) := mul_nonneg h0 (by linarith)
  have ht1 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1/2)]
  nlinarith [mul_nonneg (sub_nonneg.2 ht1) ht0]

theorem one_add_add_sq_div_two_le_exp (x : ℝ) (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  exact Real.quadratic_le_exp_of_nonneg hx

theorem one_add_inv_pow_lt_three (n : ℕ) (h : 1 ≤ n) : (1 + 1 / (n : ℝ)) ^ n < 3 := by
  have hn : (0:ℝ) < n := Nat.cast_pos.2 h
  have h1 : 1 + 1 / (n:ℝ) ≤ Real.exp (1 / (n:ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (n:ℝ))]
  have h2 : (1 + 1 / (n:ℝ)) ^ n ≤ (Real.exp (1 / (n:ℝ))) ^ n :=
    pow_le_pow_left₀ (by positivity) h1 n
  have h3 : (Real.exp (1 / (n:ℝ))) ^ n = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  have h4 := Real.exp_one_lt_d9
  rw [h3] at h2
  have : (2.7182818286 : ℝ) < 3 := by norm_num
  linarith

theorem sum_inv_succ_le_card (n : ℕ) : ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ≤ (n : ℝ) := by
  calc ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ≤ ∑ i ∈ Finset.range n, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have hi : (0:ℝ) ≤ i := Nat.cast_nonneg i
        rw [div_le_one (by positivity)]
        linarith
    _ = (n : ℝ) := by simp

theorem sum_range_factorial_le_factorial (n : ℕ) : ∑ i ∈ Finset.range n, i.factorial ≤ n.factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    rcases k with _ | k
    · simp
    · have hp := Nat.factorial_pos (k+1)
      have h := Nat.factorial_succ (k+1)
      rw [h]
      nlinarith [ih, hp]

theorem inv_two_mul_sqrt_succ_le_sqrt_succ_sub_sqrt (x : ℝ) (hx : 0 ≤ x) : 1 / (2 * Real.sqrt (x + 1)) ≤ Real.sqrt (x + 1) - Real.sqrt x := by
  have hs2 : Real.sqrt (x + 1) ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
  have ht2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have hs : 0 < Real.sqrt (x + 1) := Real.sqrt_pos.2 (by linarith)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt (x + 1) - Real.sqrt x)]

theorem two_sub_le_inv (x : ℝ) (hx : 0 < x) : 2 - x ≤ 1 / x := by
  rw [le_div_iff₀ hx]
  nlinarith [sq_nonneg (x - 1)]

theorem two_mul_sub_le_sq_div (a b : ℝ) (hb : 0 < b) : 2 * a - b ≤ a ^ 2 / b := by
  rw [le_div_iff₀ hb]
  nlinarith [sq_nonneg (a - b)]

theorem three_mul_sub_two_mul_le_cube_div_sq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) : 3 * a - 2 * b ≤ a ^ 3 / b ^ 2 := by
  rw [le_div_iff₀ (pow_pos hb 2)]
  nlinarith [mul_nonneg (sq_nonneg (a - b)) (by linarith : 0 ≤ a + 2 * b)]

theorem two_le_div_add_div (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 ≤ a / b + b / a := by
  rw [div_add_div _ _ hb.ne' ha.ne', le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a - b)]

theorem prod_one_add_le_exp_sum (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) : ∏ i ∈ Finset.range n, (1 + f i) ≤ Real.exp (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
    have h1 : 1 + f k ≤ Real.exp (f k) := by
      linarith [Real.add_one_le_exp (f k)]
    have h2 : 0 ≤ 1 + f k := by linarith [hf k]
    exact mul_le_mul ih h1 h2 (Real.exp_pos _).le

end Inequalities
