import Mathlib

namespace Inequalities

theorem sqrt_mul_le_arith_mean (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a * b) ≤ (a + b) / 2 := by
  nlinarith [Real.sq_sqrt (mul_nonneg ha hb), Real.sqrt_nonneg (a * b), sq_nonneg (a - b)]

theorem cauchy_schwarz_two_dim (a b c d : ℝ) : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a * d - b * c)]

theorem sq_le_two_pow_of_four_le (n : ℕ) (h : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith [Nat.mul_le_mul_right n hn]

theorem sum_le_telescope (f g : ℕ → ℝ) (h : ∀ i, f i ≤ g i - g (i+1)) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i ≤ g 0 - g n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ]; linarith [h n]

theorem sum_inv_sq_le_two_sub_two_div (n : ℕ) :
    ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) ^ 2) ≤ 2 - 2 / ((n : ℝ) + 1) := by
  refine (sum_le_telescope _ (fun i => 2 / ((i:ℝ) + 1)) (fun i => ?_) n).trans (by norm_num)
  have hk : (0:ℝ) ≤ (i:ℝ) := Nat.cast_nonneg i
  push_cast
  rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hk hk]

theorem sum_inv_sq_le_two_sub_inv (n : ℕ) (h : 1 ≤ n) : ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) ^ 2) ≤ 2 - 1 / (n : ℝ) := by
  have h1 := sum_inv_sq_le_two_sub_two_div n
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h
  have h2 : 1 / (n:ℝ) ≤ 2 / ((n:ℝ) + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  linarith

theorem nesbitt_inequality (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 / 2 ≤ a / (b + c) + b / (c + a) + c / (a + b) := by
  rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]

theorem mul_add_le_sum_sq_three (a b c : ℝ) : a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem two_le_add_inv (x : ℝ) (hx : 0 < x) : 2 ≤ x + 1 / x := by
  rw [← sub_nonneg, show x + 1 / x - 2 = (x - 1) ^ 2 / x by field_simp; ring]
  positivity

theorem div_one_add_sq_le_half (x : ℝ) : x / (1 + x ^ 2) ≤ 1 / 2 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x - 1)]

theorem mpg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m n : ℕ) :
    a ^ m * b ^ n + a ^ n * b ^ m ≤ a ^ (m + n) + b ^ (m + n) := by
  rw [pow_add, pow_add]
  rcases le_total a b with h | h <;>
  nlinarith [mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ ‹_› h m)) (sub_nonneg.2 (pow_le_pow_left₀ ‹_› h n))]

theorem cube_sum_ge_mixed (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b + a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by simpa using mpg ha hb 2 1

theorem sqrt_add_le_sqrt_add_sqrt (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]⟩

theorem factorial_le_pow_self (n : ℕ) : n.factorial ≤ n ^ n := Nat.factorial_le_pow n

theorem arith_mean_le_sqrt_mean_sq (a b : ℝ) : (a + b) / 2 ≤ Real.sqrt ((a ^ 2 + b ^ 2) / 2) := (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (a - b)]))

theorem harmonic_mean_le_geometric_mean (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 * a * b / (a + b) ≤ Real.sqrt (a * b) := by
  have hab : 0 < a + b := by linarith
  rw [div_le_iff₀ hab]
  have hs := Real.mul_self_sqrt (mul_pos ha hb).le
  have hs0 := Real.sqrt_nonneg (a * b)
  have h2 : 2 * Real.sqrt (a * b) ≤ a + b := by
    nlinarith [sq_nonneg (a - b)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) hs0]

theorem sum_inv_mul_succ_lt_one (n : ℕ) : ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) < 1 := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = 1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  rw [h]
  linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]

theorem two_mul_sum_range_le_sq (n : ℕ) : 2 * ∑ i ∈ Finset.range n, i ≤ n ^ 2 := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> nlinarith

theorem cube_le_sq_of_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ^ 3 ≤ x ^ 2 := pow_le_pow_of_le_one h0 h1 (by norm_num)

theorem cube_mul_add_mul_cube_le_fourth_sum (a b : ℝ) : a ^ 3 * b + a * b ^ 3 ≤ a ^ 4 + b ^ 4 := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a+b)]

theorem four_le_inv_add_inv_of_add_eq_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + b = 1) : 4 ≤ 1 / a + 1 / b := by
  obtain rfl : b = 1 - a := by linarith
  rw [div_add_div _ _ ha.ne' hb.ne', le_div_iff₀ (mul_pos ha hb)]
  nlinarith [sq_nonneg (2*a-1)]

theorem four_le_add_mul_inv_add_inv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 ≤ (a + b) * (1 / a + 1 / b) := by
  rw [div_add_div _ _ ha.ne' hb.ne', mul_div_assoc', le_div_iff₀ (mul_pos ha hb)]
  nlinarith [sq_nonneg (a-b)]

theorem two_le_exp_add_exp_neg (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]

theorem sqrt_le_half_add_one (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ≤ (x + 1) / 2 := by nlinarith [sq_nonneg (Real.sqrt x - 1), Real.sq_sqrt hx]

theorem rearrangement_two_terms (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : a * d + b * c ≤ a * c + b * d := by nlinarith

theorem four_div_add_le_inv_add_inv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 / (a + b) ≤ 1 / a + 1 / b := by
  rw [div_add_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (a - b)]

theorem two_le_div_add_div (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 ≤ a / b + b / a := by
  rw [div_add_div _ _ hb.ne' ha.ne', le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a - b)]

theorem third_le_sum_sq_of_add_eq_one (a b c : ℝ) (h : a + b + c = 1) : 1 / 3 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b - 2 * c)]

theorem pairwise_sum_le_third_of_add_eq_one (a b c : ℝ) (h : a + b + c = 1) : a * b + b * c + c * a ≤ 1 / 3 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem sqrt_sq_add_sq_le_abs_add_abs (x y : ℝ) : Real.sqrt (x ^ 2 + y ^ 2) ≤ |x| + |y| := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_abs x, sq_abs y, mul_nonneg (abs_nonneg x) (abs_nonneg y)]⟩

theorem factorial_mul_factorial_le_factorial_add (n m : ℕ) : n.factorial * m.factorial ≤ (n + m).factorial := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add n m)

theorem g (n k : ℕ) : k.factorial * n.choose k ≤ n ^ k :=
  n.descFactorial_eq_factorial_mul_choose k ▸ n.descFactorial_le_pow k

theorem two_mul_choose_two_le_sq (n : ℕ) : 2 * n.choose 2 ≤ n ^ 2 := g n 2

theorem abs_add_three_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := abs_add_three a b c

theorem one_sub_le_inv_one_add (x : ℝ) (hx : 0 ≤ x) : 1 - x ≤ 1 / (1 + x) := by rw [le_div_iff₀ (by linarith)]; nlinarith

theorem sqrt_one_add_le_one_add_half (x : ℝ) (hx : -1 ≤ x) : Real.sqrt (1 + x) ≤ 1 + x / 2 := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · linarith
  · nlinarith [sq_nonneg x]

theorem two_le_one_add_inv_pow (n : ℕ) (h : 1 ≤ n) : 2 ≤ (1 + 1 / (n : ℝ)) ^ n := by
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have := one_add_mul_le_pow (a := 1/(n:ℝ)) (by linarith [show (0:ℝ) ≤ 1/n by positivity]) n
  rw [mul_one_div_cancel hn] at this
  linarith

theorem nat_add_le_mul_add_one (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ a * b + 1 := by nlinarith

theorem two_pow_le_factorial_of_four_le (n : ℕ) (h : 4 ≤ n) : 2 ^ n ≤ n.factorial := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul (by omega) ih

theorem three_mul_sub_two_le_cube (x : ℝ) (hx : 0 ≤ x) : 3 * x - 2 ≤ x ^ 3 := by
  nlinarith [mul_nonneg (sq_nonneg (x - 1)) hx, sq_nonneg (x - 1)]

theorem two_le_sq_add_inv_sq (x : ℝ) (hx : x ≠ 0) : 2 ≤ x ^ 2 + 1 / x ^ 2 := by
  rw [one_div, ← inv_pow]
  nlinarith [sq_nonneg (x - x⁻¹), mul_inv_cancel₀ hx]

theorem exp_le_inv_one_sub (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le, show Real.exp x * Real.exp (-x) = 1 by rw [← Real.exp_add]; simp]

theorem two_mul_exp_avg_le_exp_add_exp (a b : ℝ) : 2 * Real.exp ((a + b) / 2) ≤ Real.exp a + Real.exp b := by
  have h1 := Real.exp_add (a/2) (b/2)
  have h2 := Real.exp_add (a/2) (a/2)
  have h3 := Real.exp_add (b/2) (b/2)
  rw [add_halves] at h2 h3
  rw [← add_div] at h1
  nlinarith [sq_nonneg (Real.exp (a/2) - Real.exp (b/2))]

theorem sub_one_div_le_log_gen (y : ℝ) (hy : 0 < y) : (y - 1) / y ≤ Real.log y := by
  rw [sub_div, div_self hy.ne']
  simpa [one_div] using Real.one_sub_inv_le_log_of_pos hy

theorem div_one_add_le_log_one_add (x : ℝ) (hx : 0 ≤ x) : x / (1 + x) ≤ Real.log (1 + x) := by
  convert sub_one_div_le_log_gen (1 + x) (by linarith) using 1
  ring

theorem add_cube_le_four_mul_sum_cubes (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  nlinarith [sq_nonneg (a - b)]

theorem sum_range_two_pow_lt (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := by
  induction n <;> simp_all [Finset.sum_range_succ, pow_succ] <;> omega

theorem four_mul_le_sq_add_real (a b : ℝ) : 4 * (a * b) ≤ (a + b) ^ 2 := by linarith [four_mul_le_sq_add a b]

theorem mul_le_avg_cube_three (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : a * b * c ≤ ((a + b + c) / 3) ^ 3 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c), ha, hb, hc]

theorem two_fifty_six_mul_le_pow_four_sum (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) : 256 * (a * b * c * d) ≤ (a + b + c + d) ^ 4 := by
  have h1 : 4*(a*b) ≤ (a+b)^2 := by nlinarith [sq_nonneg (a-b)]
  have h2 : 4*(c*d) ≤ (c+d)^2 := by nlinarith [sq_nonneg (c-d)]
  have h3 : 4*((a+b)*(c+d)) ≤ (a+b+c+d)^2 := by nlinarith [sq_nonneg (a+b-c-d)]
  nlinarith [pow_le_pow_left₀ (by positivity) h3 2, mul_le_mul h1 h2 (by positivity) (by positivity)]

theorem schur_inequality_degree_one (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ a * (a - b) * (a - c) + b * (b - a) * (b - c) + c * (c - a) * (c - b) := by
  have key : ∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x →
      0 ≤ x*(x-y)*(x-z)+y*(y-x)*(y-z)+z*(z-x)*(z-y) := fun x y z hz h h' => by
    nlinarith [mul_nonneg (sq_nonneg (x-y)) (by linarith : (0:ℝ) ≤ x+y-z),
      mul_nonneg hz (mul_nonneg (sub_nonneg.2 (h.trans h')) (sub_nonneg.2 h))]
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3 <;>
  first
  | nlinarith [key a b c hc ‹_› ‹_›]
  | nlinarith [key a c b hb ‹_› ‹_›]
  | nlinarith [key b a c hc ‹_› ‹_›]
  | nlinarith [key b c a ha ‹_› ‹_›]
  | nlinarith [key c a b hb ‹_› ‹_›]
  | nlinarith [key c b a ha ‹_› ‹_›]

theorem triangle_product_le_mul (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b - c) * (b + c - a) * (c + a - b) ≤ a * b * c := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;> rcases le_total a c with h3 | h3 <;>
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
    mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3),
    sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]

theorem two_mul_sum_le_sum_sq_add_three (a b c : ℝ) : 2 * (a + b + c) ≤ a ^ 2 + b ^ 2 + c ^ 2 + 3 := by
  nlinarith [sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg (c - 1)]

theorem mixed_fifth_pow_le_sum_fifth_pow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 ≤ a ^ 5 + b ^ 5 := by simpa using mpg ha hb 3 2

theorem eight_mul_sum_mul_pairwise_le_nine_mul_prod_add (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 8 * ((a + b + c) * (a * b + b * c + c * a)) ≤ 9 * ((a + b) * (b + c) * (c + a)) := by
  nlinarith [sq_nonneg (b - c), sq_nonneg (c - a), sq_nonneg (a - b)]

theorem two_sqrt_mul_sqrt_sub_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * Real.sqrt a * (Real.sqrt b - Real.sqrt a) ≤ b - a := by
  nlinarith [sq_nonneg (Real.sqrt b - Real.sqrt a), Real.sq_sqrt ha, Real.sq_sqrt hb]

theorem sum_inv_sqrt_le_two_sqrt (n : ℕ) : ∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have : 1 / Real.sqrt ((k:ℝ)+1) ≤ 2*Real.sqrt ((k:ℝ)+1) - 2*Real.sqrt (k:ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [two_sqrt_mul_sqrt_sub_le ((k:ℝ)+1) k (by positivity) (by positivity)]
    push_cast
    linarith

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

theorem three_pow_le_factorial_of_seven_le (n : ℕ) (h : 7 ≤ n) : 3 ^ n ≤ n.factorial := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ, Nat.factorial_succ, mul_comm]
    exact Nat.mul_le_mul (by omega) ih

theorem three_halves_pow_le_fib_add_two (n : ℕ) : ((3 : ℝ) / 2) ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  have h : ∀ n : ℕ, (3/2:ℝ)^n ≤ Nat.fib (n+2) ∧ (3/2:ℝ)^(n+1) ≤ Nat.fib (n+3) := by
    intro n
    induction n with
    | zero => norm_num [show Nat.fib 2 = 1 by decide, show Nat.fib 3 = 2 by decide]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show Nat.fib (k+1+3) = Nat.fib (k+2) + Nat.fib (k+3) from Nat.fib_add_two]
      push_cast
      have hp : (0:ℝ) < (3/2)^k := by positivity
      have e1 : (3/2:ℝ)^(k+1) = (3/2)^k * (3/2) := by ring
      have e2 : (3/2:ℝ)^(k+1+1) = (3/2)^k * (9/4) := by ring
      linarith [ih.1, ih.2]
  exact (h n).1

theorem pow_four_le_two_pow_of_sixteen_le (n : ℕ) (h : 16 ≤ n) : n ^ 4 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    nlinarith [pow_succ 2 n, Nat.mul_le_mul_right (n^3) hn, Nat.mul_le_mul_right (n^2) hn, Nat.mul_le_mul_right n hn]

theorem self_le_exp_sub_one (x : ℝ) : x ≤ Real.exp (x - 1) := by simpa using Real.add_one_le_exp (x - 1)

theorem log_add_log_le_two_mul_log_avg (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : Real.log a + Real.log b ≤ 2 * Real.log ((a + b) / 2) := by
  rw [← Real.log_mul ha.ne' hb.ne', show 2 * Real.log ((a+b)/2) = Real.log (((a+b)/2)^2) by rw [Real.log_pow]; norm_num]
  exact Real.log_le_log (mul_pos ha hb) (by nlinarith [sq_nonneg (a-b)])

theorem abs_sub_le_max_of_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |a - b| ≤ max a b := by
  rw [abs_le]
  constructor <;> linarith [le_max_left a b, le_max_right a b]

theorem abs_add_abs_le_sqrt_two_mul_sum_sq (x y : ℝ) : |x| + |y| ≤ Real.sqrt (2 * (x ^ 2 + y ^ 2)) := (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]))

theorem cube_sum_le_nine_mul_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b + c) ^ 3 ≤ 9 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a-b)), mul_nonneg (add_nonneg hb hc) (sq_nonneg (b-c)), mul_nonneg (add_nonneg ha hc) (sq_nonneg (a-c)), mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (a-b)), mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (b-c)), mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (a-c))]

theorem sum_inv_sq_lt_two (n : ℕ) : ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) ^ 2) < 2 := by
  have h1 := sum_inv_sq_le_two_sub_two_div n
  have h2 : 0 < 2 / ((n : ℝ) + 1) := by positivity
  linarith

theorem two_mul_sub_le_sq_div (a b : ℝ) (hb : 0 < b) : 2 * a - b ≤ a ^ 2 / b := by
  rw [le_div_iff₀ hb]
  nlinarith [sq_nonneg (a - b)]

theorem add_inv_le_neg_two (x : ℝ) (hx : x < 0) : x + 1 / x ≤ -2 := by
  nlinarith [mul_one_div_cancel hx.ne, sq_nonneg (x + 1)]

theorem three_quarter_sq_add_le_sq_add_mul_add_sq (a b : ℝ) : 3 / 4 * (a + b) ^ 2 ≤ a ^ 2 + a * b + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem pow_four_le_four_mul_sum_range_succ_cube (n : ℕ) : n ^ 4 ≤ 4 * ∑ i ∈ Finset.range (n + 1), i ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ]; nlinarith [Nat.zero_le (k ^ 2), Nat.zero_le k]

theorem four_pow_le_mul_central_choose (n : ℕ) : 4 ^ n ≤ (2 * n + 1) * Nat.choose (2 * n) n := Nat.four_pow_le_two_mul_add_one_mul_central_binom n

theorem mul_exp_neg_le_exp_neg_one (x : ℝ) : x * Real.exp (-x) ≤ Real.exp (-1) := by
  rw [show (-1:ℝ) = (x-1) + -x by ring, Real.exp_add]
  gcongr
  linarith [Real.add_one_le_exp (x-1)]

theorem sq_div_two_le_exp (x : ℝ) (hx : 0 ≤ x) : x ^ 2 / 2 ≤ Real.exp x := by linarith [Real.quadratic_le_exp_of_nonneg hx]

theorem nat_sq_mul_add_mul_sq_le_cube_add (a b : ℕ) : a ^ 2 * b + a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by
  have h := mpg (Nat.cast_nonneg (α := ℝ) a) (Nat.cast_nonneg b) 2 1
  norm_num at h
  exact_mod_cast h

theorem two_mul_fib_le_fib_add_two (n : ℕ) : 2 * Nat.fib n ≤ Nat.fib (n + 2) := by
  rw [Nat.fib_add_two]
  have := Nat.fib_mono (n.le_add_right 1)
  omega

theorem sum_range_geom_le_inv_one_sub (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) : ∑ i ∈ Finset.range n, r ^ i ≤ 1 / (1 - r) := by
  rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
  linarith [pow_nonneg h0 n]

theorem one_add_pow_le_inv_one_sub_mul_nat (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (h : (n : ℝ) * x < 1) : (1 + x) ^ n ≤ 1 / (1 - (n : ℝ) * x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx1 : x < 1 := by nlinarith
  rw [le_div_iff₀ (by linarith)]
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ -x by linarith) n
  have h1 : ((1 + x) * (1 + -x)) ^ n ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  rw [mul_pow] at h1
  nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ 1 + x) n]

theorem abs_le_sqrt_sq_add_sq (x y : ℝ) : |x| ≤ Real.sqrt (x ^ 2 + y ^ 2) := Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg y))

theorem half_le_sin_pow_four_add_cos_pow_four (x : ℝ) : 1 / 2 ≤ Real.sin x ^ 4 + Real.cos x ^ 4 := by
  nlinarith [sq_nonneg (Real.sin x ^ 2 - Real.cos x ^ 2), Real.sin_sq_add_cos_sq x]

theorem mul_sum_sq_le_three_mul_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) ≤ 3 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (a-c)]

theorem one_sub_sum_le_prod_one_sub (f : ℕ → ℝ) (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) (n : ℕ) : 1 - ∑ i ∈ Finset.range n, f i ≤ ∏ i ∈ Finset.range n, (1 - f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (h1 n)), mul_nonneg (Finset.sum_nonneg (s := Finset.range n) fun i _ => h0 i) (h0 n)]

theorem div_add_one_lt_succ_div (x : ℝ) (hx : 0 ≤ x) : x / (x + 1) < (x + 1) / (x + 2) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem two_sub_le_inv (x : ℝ) (hx : 0 < x) : 2 - x ≤ 1 / x := by
  rw [le_div_iff₀ hx]
  nlinarith [sq_nonneg (x - 1)]

theorem sqrt_le_add_sq_div_two_mul (x a : ℝ) (hx : 0 ≤ x) (ha : 0 < a) : Real.sqrt x ≤ (x + a ^ 2) / (2 * a) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt x - a), Real.sq_sqrt hx]

theorem min_le_harmonic_and_harmonic_le_max (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : min a b ≤ 2 * a * b / (a + b) ∧ 2 * a * b / (a + b) ≤ max a b := by
  have hab : 0 < a + b := by linarith
  exact ⟨(le_div_iff₀ hab).2 (by nlinarith [mul_le_mul_of_nonneg_right (min_le_right a b) ha.le, mul_le_mul_of_nonneg_right (min_le_left a b) hb.le]), (div_le_iff₀ hab).2 (by nlinarith [mul_le_mul_of_nonneg_right (le_max_left a b) hb.le, mul_le_mul_of_nonneg_right (le_max_right a b) ha.le])⟩

theorem nat_sub_le_sub_add_sub (a b c : ℕ) : a - b ≤ (a - c) + (c - b) := tsub_le_tsub_add_tsub

theorem nat_add_div_le_div_add_div_add_one (a b c : ℕ) (hc : 0 < c) : (a + b) / c ≤ a / c + b / c + 1 := by
  rw [Nat.add_div hc]
  split_ifs <;> omega

theorem cube_le_cube_of_le (a b : ℝ) (h : a ≤ b) : a ^ 3 ≤ b ^ 3 := (Odd.strictMono_pow ⟨1, rfl⟩).monotone h

theorem inv_succ_le_log_one_add_inv (n : ℕ) (h : 1 ≤ n) : 1 / ((n : ℝ) + 1) ≤ Real.log (1 + 1 / (n : ℝ)) := by
  have h0 : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h2 : (n:ℝ) + 1 ≠ 0 := by positivity
  convert sub_one_div_le_log_gen (1 + 1/(n:ℝ)) (by positivity) using 1
  field_simp <;> ring

theorem mul_add_add_le_sq_add_sq_add_one (x y : ℝ) : x * y + x + y ≤ x ^ 2 + y ^ 2 + 1 := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x + y - 2)]

theorem succ_sq_le_two_pow_of_six_le (n : ℕ) (h : 6 ≤ n) : (n + 1) ^ 2 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith [ih, hn, Nat.mul_le_mul hn hn]

theorem sq_le_three_pow (n : ℕ) : n ^ 2 ≤ 3 ^ n := by
  have h : ∀ m : ℕ, 2 ≤ m → m ^ 2 ≤ 3 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have e : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
      rw [e]
      nlinarith [ih, hk, sq_nonneg k]
  by_cases hn : 2 ≤ n
  · exact h n hn
  · have hn' : n < 2 := by omega
    interval_cases n <;> norm_num

theorem five_mul_le_two_pow_of_five_le (n : ℕ) (h : 5 ≤ n) : 5 * n ≤ 2 ^ n := by
  induction n, h using Nat.le_induction <;> simp_all [pow_succ] <;> omega

theorem sum_range_factorial_le_factorial (n : ℕ) : ∑ i ∈ Finset.range n, i.factorial ≤ n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ]
    rcases n with _ | n
    · simp
    · nlinarith [Nat.zero_le (n * (n+1).factorial)]

theorem sq_mul_sub_mul_le_prod_sum_sq (a b c d : ℝ) : (a * d - b * c) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a * c + b * d)]

theorem fib_add_three_le_three_mul_fib_succ (n : ℕ) : Nat.fib (n + 3) ≤ 3 * Nat.fib (n + 1) := by
  have : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_mono (n.le_add_right 1)
  omega

theorem six_mul_choose_three_le_cube (n : ℕ) : 6 * n.choose 3 ≤ n ^ 3 := g n 3

theorem four_le_inv_mul_of_add_le_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + b ≤ 1) : 4 ≤ 1 / (a * b) := by
  rw [le_div_iff₀ (mul_pos ha hb)]
  nlinarith [sq_nonneg (a - b), mul_pos ha hb, h, ha, hb]

theorem three_le_sq_add_two_div (x : ℝ) (hx : 0 < x) : 3 ≤ x ^ 2 + 2 / x := by
  nlinarith [div_mul_cancel₀ (2:ℝ) hx.ne', mul_nonneg (sq_nonneg (x-1)) hx.le, sq_nonneg (x-1)]

theorem abs_pow_succ_le_abs_of_abs_le_one (x : ℝ) (h : |x| ≤ 1) (n : ℕ) : |x| ^ (n + 1) ≤ |x| := pow_le_of_le_one (abs_nonneg x) h n.succ_ne_zero

theorem one_add_inv_pow_lt_three (n : ℕ) (h : 1 ≤ n) : (1 + 1 / (n : ℝ)) ^ n < 3 := by
  calc (1 + 1/(n:ℝ))^n ≤ Real.exp (1/n) ^ n := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1/(n:ℝ))]) n
    _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_one_div_cancel (Nat.cast_ne_zero.2 (by omega))]
    _ < 3 := Real.exp_one_lt_d9.trans (by norm_num)

theorem abs_mul_add_mul_le_sqrt_prod (a b c d : ℝ) : |a * c + b * d| ≤ Real.sqrt ((a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2)) := by
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (a*d - b*c)]

theorem three_mul_sq_mul_le_two_cube_add_cube (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 3 * (a ^ 2 * b) ≤ 2 * a ^ 3 + b ^ 3 := by
  nlinarith [mul_nonneg ha (sq_nonneg (a - b)), mul_nonneg hb (sq_nonneg (a - b))]

theorem add_le_sqrt_two_of_sq_add_sq_eq_one (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : x + y ≤ Real.sqrt 2 := (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (x - y)]))

theorem sq_add_le_mul_sq_add_inv_mul_sq (a b ε : ℝ) (hε : 0 < ε) : (a + b) ^ 2 ≤ (1 + ε) * a ^ 2 + (1 + 1 / ε) * b ^ 2 := by
  have : 0 ≤ (ε*a - b)^2 / ε := by positivity
  rw [← sub_nonneg]; convert this using 1; field_simp; ring

theorem nat_div_add_div_le_add_div (a b c : ℕ) (hc : 0 < c) : a / c + b / c ≤ (a + b) / c := Nat.add_div_le_add_div a b c

theorem three_quarters_le_sq_add_self_add_one (x : ℝ) : 3 / 4 ≤ x ^ 2 + x + 1 := by
  nlinarith [sq_nonneg (x + 1/2)]

theorem sqrt_sq_add_one_le_abs_add_one (x : ℝ) : Real.sqrt (x ^ 2 + 1) ≤ |x| + 1 := Real.sqrt_le_iff.2 ⟨by positivity, by simp [add_sq]⟩

theorem mixed_pow_five_le_sum_pow_five (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 4 * b + a * b ^ 4 ≤ a ^ 5 + b ^ 5 := by simpa using mpg ha hb 4 1

theorem sq_add_le_mul_sq_add_one (x y : ℝ) : (x + y) ^ 2 ≤ (x ^ 2 + 1) * (y ^ 2 + 1) := by
  nlinarith [sq_nonneg (x*y-1)]

theorem neg_half_le_div_one_add_sq (x : ℝ) : -(1 / 2) ≤ x / (1 + x ^ 2) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x + 1)]

theorem cube_mul_one_sub_le_27_div_256 (x : ℝ) : x ^ 3 * (1 - x) ≤ 27 / 256 := by nlinarith [sq_nonneg ((x-3/4)*(x+1/4)), sq_nonneg (x-3/4)]

theorem sq_mul_one_sub_sq_le_sixteenth (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : (x * (1 - x)) ^ 2 ≤ 1 / 16 := by
  nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg (x - 1/2)), sq_nonneg (x - 1/2)]

theorem pos_pow_four_add_pow_three_add_sq_add_self_add_one (x : ℝ) : 0 < x ^ 4 + x ^ 3 + x ^ 2 + x + 1 := by
  nlinarith [sq_nonneg (x^2 + x/2), sq_nonneg (x + 2/3)]

theorem half_le_sq_add_sq_of_add_eq_one (a b : ℝ) (h : a + b = 1) : 1 / 2 ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]

theorem two_mul_div_one_add_le_sqrt (x : ℝ) (hx : 0 ≤ x) : 2 * x / (1 + x) ≤ Real.sqrt x := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x, mul_nonneg (Real.sqrt_nonneg x) (sq_nonneg (Real.sqrt x - 1))]

theorem inv_two_mul_sqrt_succ_le_sqrt_succ_sub_sqrt (x : ℝ) (hx : 0 ≤ x) : 1 / (2 * Real.sqrt (x + 1)) ≤ Real.sqrt (x + 1) - Real.sqrt x := by
  have ha : 0 < Real.sqrt (x+1) := Real.sqrt_pos.mpr (by linarith)
  rw [div_le_iff₀ (by linarith)]
  nlinarith [two_sqrt_mul_sqrt_sub_le (x+1) x (by linarith) hx]

theorem two_mul_sqrt_succ_sub_two_le_sum_inv_sqrt (n : ℕ) : 2 * (Real.sqrt ((n : ℝ) + 1) - 1) ≤ ∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have ha : 0 < √((n:ℝ)+1) := by positivity
    have key : 2*(√((n:ℝ)+1+1) - √((n:ℝ)+1)) ≤ 1/√((n:ℝ)+1) := by
      rw [le_div_iff₀ ha]
      nlinarith [two_sqrt_mul_sqrt_sub_le ((n:ℝ)+1) ((n:ℝ)+1+1) (by positivity) (by positivity)]
    push_cast
    linarith

theorem one_add_add_sq_div_two_le_exp (x : ℝ) (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 ≤ Real.exp x := Real.quadratic_le_exp_of_nonneg hx

theorem one_sub_pow_le_exp_neg_mul (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : (1 - x) ^ n ≤ Real.exp (-((n : ℝ) * x)) := by
  rw [← mul_neg, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-x)]) n

theorem one_sub_two_mul_sq_le_cos_two_mul (x : ℝ) : 1 - 2 * x ^ 2 ≤ Real.cos (2 * x) := by nlinarith [sq_le_sq.mpr (Real.abs_sin_le_abs (x := x)), Real.cos_two_mul x, Real.cos_sq' x]

theorem ceil_add_ceil_le_ceil_add_add_one (x y : ℝ) : ⌈x⌉ + ⌈y⌉ ≤ ⌈x + y⌉ + 1 := Int.ceil_add_ceil_le x y

theorem cube_le_three_pow (n : ℕ) : n ^ 3 ≤ 3 ^ n := by
  obtain h | h := lt_or_ge n 3
  · interval_cases n <;> norm_num
  · induction n, h using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ 3 k]
      nlinarith [Nat.mul_le_mul_right (k ^ 2) hk, Nat.mul_le_mul_right k hk]

theorem factorial_add_le_two_pow_mul_factorial_mul_factorial (n m : ℕ) : (n + m).factorial ≤ 2 ^ (n + m) * n.factorial * m.factorial := by
  rw [← Nat.add_choose_mul_factorial_mul_factorial n m]
  gcongr
  exact Nat.choose_le_two_pow _ _

theorem sum_inv_succ_le_card (n : ℕ) : ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ≤ (n : ℝ) := by
  simpa using Finset.sum_le_card_nsmul (Finset.range n) (fun i => 1 / ((i:ℝ)+1)) 1
    fun i _ => div_le_one_of_le₀ (by simp) (by positivity)

theorem half_pow_le_inv_succ (n : ℕ) : (1 / 2 : ℝ) ^ n ≤ 1 / ((n : ℝ) + 1) := by
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.lt_two_pow_self)

theorem two_pow_pred_le_factorial (n : ℕ) : 2 ^ (n - 1) ≤ n.factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [Nat.factorial_succ, pow_succ]
      nlinarith [Nat.factorial_pos (m+1)]

theorem nat_mul_le_sq_max (a b : ℕ) : a * b ≤ (max a b) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)

theorem three_mul_sub_two_mul_le_cube_div_sq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) : 3 * a - 2 * b ≤ a ^ 3 / b ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a-b)]

theorem sum_range_fib_lt_fib_add_two (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib i < Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.fib_add_two]
    omega

end Inequalities
