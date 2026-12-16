import Mathlib

namespace Inequalities

theorem sqrt_mul_le_arith_mean (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a * b) ≤ (a + b) / 2 := by
  rw [Real.sqrt_mul ha b]
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]

theorem mul_le_half_sum_sq (a b : ℝ) : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem sq_add_le_two_mul_sum_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

theorem cauchy_schwarz_two_dim (a b c d : ℝ) : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a * d - b * c)]

theorem nat_four_mul_le_sq_add (a b : ℕ) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  have h : ((4 * (a * b) : ℕ) : ℤ) ≤ (((a + b) ^ 2 : ℕ) : ℤ) := by
    push_cast
    nlinarith [sq_nonneg ((a:ℤ) - (b:ℤ))]
  exact_mod_cast h

theorem sq_le_two_pow_of_four_le (n : ℕ) (h : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h2 : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
    have h3 : 4 * n ≤ n * n := Nat.mul_le_mul_right n hn
    rw [h2]
    nlinarith [ih, hn, h3]

theorem sum_inv_sq_le_two_sub_inv (n : ℕ) (h : 1 ≤ n) : ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) ^ 2) ≤ 2 - 1 / (n : ℝ) := by
  induction n, h using Nat.le_induction with
  | base =>
    norm_num
  | succ n hn ih =>
    rw [Finset.sum_range_succ]
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hcast : ((n+1 : ℕ) : ℝ) = (n:ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have h1 : 1/(n:ℝ) - 1/((n:ℝ)+1) = 1/((n:ℝ)*((n:ℝ)+1)) := by
      field_simp
      ring
    have h2 : 1/(((n:ℝ)+1)^2) ≤ 1/((n:ℝ)*((n:ℝ)+1)) := by
      apply one_div_le_one_div_of_le
      · positivity
      · nlinarith
    have h3 : (((n:ℕ):ℝ) + 1) = (n:ℝ) + 1 := rfl
    linarith

theorem two_pow_le_two_mul_factorial (n : ℕ) : 2 ^ n ≤ 2 * n.factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [pow_succ, Nat.factorial_succ]
      calc 2 ^ k * 2 ≤ (2 * k.factorial) * 2 := Nat.mul_le_mul_right 2 ih
        _ ≤ 2 * ((k + 1) * k.factorial) := by
          nlinarith [Nat.factorial_pos k, Nat.mul_le_mul_right k.factorial hk]

theorem nesbitt_inequality (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 / 2 ≤ a / (b + c) + b / (c + a) + c / (a + b) := by
  have h1 : 0 < b + c := by positivity
  have h2 : 0 < c + a := by positivity
  have h3 : 0 < a + b := by positivity
  rw [div_add_div _ _ h1.ne' h2.ne', div_add_div _ _ (by positivity) h3.ne', le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg h3.le (sq_nonneg (a-b)), mul_nonneg h1.le (sq_nonneg (b-c)), mul_nonneg h2.le (sq_nonneg (c-a))]

theorem mul_add_le_sum_sq_three (a b c : ℝ) : a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem three_mul_pairwise_le_sq_sum (a b c : ℝ) : 3 * (a * b + b * c + c * a) ≤ (a + b + c) ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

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

theorem cube_sum_ge_mixed (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b + a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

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

theorem two_pow_le_factorial_succ (n : ℕ) : 2 ^ n ≤ (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.factorial_succ (n+1)]
    have h := Nat.factorial_pos (n+1)
    calc 2 ^ n * 2 ≤ (n+1).factorial * 2 := Nat.mul_le_mul_right 2 ih
      _ ≤ (n + 1 + 1) * (n+1).factorial := by nlinarith [Nat.zero_le (n * (n+1).factorial)]

theorem two_mul_add_one_lt_two_pow (n : ℕ) (h : 3 ≤ n) : 2 * n + 1 < 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    omega

theorem convex_combination_le_max (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : t * a + (1 - t) * b ≤ max a b := by
  have h2 : 0 ≤ 1 - t := by linarith
  have ha : t * a ≤ t * max a b := mul_le_mul_of_nonneg_left (le_max_left a b) h0
  have hb : (1 - t) * b ≤ (1 - t) * max a b := mul_le_mul_of_nonneg_left (le_max_right a b) h2
  calc t * a + (1 - t) * b ≤ t * max a b + (1 - t) * max a b := add_le_add ha hb
    _ = max a b := by ring

theorem arith_mean_le_sqrt_mean_sq (a b : ℝ) : (a + b) / 2 ≤ Real.sqrt ((a ^ 2 + b ^ 2) / 2) := by
  have h : ((a + b) / 2) ^ 2 ≤ (a ^ 2 + b ^ 2) / 2 := by
    nlinarith [sq_nonneg (a - b)]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt h)

theorem harmonic_mean_le_geometric_mean (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 * a * b / (a + b) ≤ Real.sqrt (a * b) := by
  have hab : 0 < a + b := by linarith
  rw [div_le_iff₀ hab]
  have hs : Real.sqrt (a * b) * Real.sqrt (a * b) = a * b := Real.mul_self_sqrt (by positivity)
  have hs0 : 0 ≤ Real.sqrt (a * b) := Real.sqrt_nonneg _
  set s := Real.sqrt (a * b) with hsdef
  have h2 : 2 * s ≤ a + b := by
    by_contra h
    push_neg at h
    nlinarith [sq_nonneg (a - b), mul_self_lt_mul_self hab.le h]
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) hs0]

theorem twenty_seven_mul_le_cube_sum (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  have hs : 0 ≤ a + b + c := add_nonneg (add_nonneg ha hb) hc
  nlinarith [mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (c - a)), mul_nonneg hc (sq_nonneg (a - b)), mul_nonneg hs (sq_nonneg (a - b)), mul_nonneg hs (sq_nonneg (b - c)), mul_nonneg hs (sq_nonneg (c - a))]

theorem three_mul_prod_le_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 3 * (a * b * c) ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (a-b)),
    mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (b-c)),
    mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (c-a))]

theorem sum_range_sq_le_cube (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i ^ 2 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih, sq_nonneg k, Nat.zero_le k, Nat.zero_le (k * k)]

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

theorem two_mul_sq_le_fourth_pow_add_one (x : ℝ) : 2 * x ^ 2 ≤ x ^ 4 + 1 := by
  nlinarith [sq_nonneg (x ^ 2 - 1)]

theorem four_mul_one_sub_le_one (x : ℝ) : 4 * (x * (1 - x)) ≤ 1 := by
  nlinarith [sq_nonneg (2*x - 1)]

theorem div_one_add_mono (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : a / (1 + a) ≤ b / (1 + b) := by
  have h1 : 0 < 1 + a := by linarith
  have h2 : 0 < 1 + b := by linarith
  have h : b / (1 + b) - a / (1 + a) = (b - a) / ((1 + a) * (1 + b)) := by
    field_simp
    ring
  have h3 : 0 ≤ (b - a) / ((1 + a) * (1 + b)) := by
    apply div_nonneg
    · linarith
    · positivity
  linarith

theorem sin_mul_cos_le_half (x : ℝ) : Real.sin x * Real.cos x ≤ 1 / 2 := by
  nlinarith [sq_nonneg (Real.sin x - Real.cos x), Real.sin_sq_add_cos_sq x]

theorem nat_mul_le_sq_add_div_four (a b : ℕ) : a * b ≤ (a + b) ^ 2 / 4 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  zify
  nlinarith [sq_nonneg ((a:ℤ) - b)]

theorem one_add_mul_add_choose_two_le_pow (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : 1 + (n : ℝ) * x + ((n : ℝ) * ((n : ℝ) - 1) / 2) * x ^ 2 ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : (0:ℝ) ≤ (k:ℝ)*((k:ℝ)-1) := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp
      · have : (1:ℝ) ≤ k := by exact_mod_cast h
        nlinarith
    have h2 : 0 ≤ (k:ℝ)*((k:ℝ)-1)/2 * x^3 :=
      mul_nonneg (div_nonneg h1 (by norm_num)) (pow_nonneg hx 3)
    have key : (1+x)^(k+1) = (1+x)^k * (1+x) := pow_succ _ _
    push_cast
    rw [key]
    nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : (0:ℝ) ≤ 1+x)]

theorem fib_le_two_pow (n : ℕ) : Nat.fib n ≤ 2 ^ n := by
  have h : ∀ n : ℕ, Nat.fib n ≤ 2 ^ n ∧ Nat.fib (n+1) ≤ 2 ^ (n+1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨h2, ?_⟩
      have e : Nat.fib (k+1+1) = Nat.fib k + Nat.fib (k+1) := Nat.fib_add_two
      have e1 : 2 ^ (k+1+1) = 4 * 2 ^ k := by ring
      have e2 : 2 ^ (k+1) = 2 * 2 ^ k := by ring
      rw [e, e1]
      rw [e2] at h2
      omega
  exact (h n).1

theorem two_mul_sum_range_le_sq (n : ℕ) : 2 * ∑ i ∈ Finset.range n, i ≤ n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem cube_le_sq_of_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ^ 3 ≤ x ^ 2 := by
  nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h1)]

theorem two_mul_abs_mul_le_sum_sq (a b : ℝ) : 2 * |a * b| ≤ a ^ 2 + b ^ 2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]

theorem mul_div_add_le_quarter_add (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a * b / (a + b) ≤ (a + b) / 4 := by
  have hs : 0 < a + b := add_pos ha hb
  rw [div_le_iff₀ hs]
  nlinarith [sq_nonneg (a - b)]

theorem add_add_mul_le_sq_sum_add_one (a b : ℝ) : a + b + a * b ≤ a ^ 2 + b ^ 2 + 1 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - 1), sq_nonneg (b - 1)]

theorem cube_mul_add_mul_cube_le_fourth_sum (a b : ℝ) : a ^ 3 * b + a * b ^ 3 ≤ a ^ 4 + b ^ 4 := by
  nlinarith [mul_nonneg (sq_nonneg (a-b)) (sq_nonneg (a+b)), mul_nonneg (sq_nonneg (a-b)) (add_nonneg (sq_nonneg a) (sq_nonneg b))]

theorem sq_avg_le_avg_sq (a b : ℝ) : ((a + b) / 2) ^ 2 ≤ (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem mul_le_quarter_of_add_eq_one (a b : ℝ) (h : a + b = 1) : a * b ≤ 1 / 4 := by
  have hb : b = 1 - a := by linarith
  subst hb
  nlinarith [sq_nonneg (a - 1/2)]

theorem four_le_inv_add_inv_of_add_eq_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + b = 1) : 4 ≤ 1 / a + 1 / b := by
  rw [div_add_div _ _ ha.ne' hb.ne', le_div_iff₀ (mul_pos ha hb)]
  have h2 : (a+b)^2 = 1 := by rw [h]; norm_num
  nlinarith [sq_nonneg (a-b)]

theorem eight_mul_le_prod_add (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 8 * (a * b * c) ≤ (a + b) * (b + c) * (c + a) := by
  nlinarith [mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (c - a)), mul_nonneg hc.le (sq_nonneg (a - b))]

theorem four_le_add_mul_inv_add_inv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 ≤ (a + b) * (1 / a + 1 / b) := by
  have h : (a+b)*(1/a+1/b) = (a+b)^2/(a*b) := by
    field_simp <;> ring
  rw [h, le_div_iff₀ (mul_pos ha hb)]
  nlinarith [sq_nonneg (a-b)]

theorem nat_le_sq_of_one_le (n : ℕ) (h : 1 ≤ n) : n ≤ n ^ 2 := by
  have h2 : n * 1 ≤ n * n := Nat.mul_le_mul_left n h
  rw [sq]
  simpa using h2

theorem one_add_two_mul_le_three_pow (n : ℕ) : 1 + 2 * n ≤ 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    omega

theorem two_mul_sub_one_le_sq (x : ℝ) : 2 * x - 1 ≤ x ^ 2 := by
  nlinarith [sq_nonneg (x - 1)]

theorem sin_add_cos_sq_le_two (x : ℝ) : (Real.sin x + Real.cos x) ^ 2 ≤ 2 := by
  nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x - Real.cos x)]

theorem div_one_add_lt_one (x : ℝ) (hx : 0 ≤ x) : x / (1 + x) < 1 := by
  have h : 0 < 1 + x := by linarith
  rw [div_lt_one h]
  linarith

theorem two_le_exp_add_exp_neg (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by
  have h1 := Real.add_one_le_exp x
  have h2 := Real.add_one_le_exp (-x)
  linarith

theorem sqrt_le_half_add_one (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ≤ (x + 1) / 2 := by
  have h := Real.sq_sqrt hx
  nlinarith [sq_nonneg (Real.sqrt x - 1), Real.sqrt_nonneg x]

theorem three_sq_sum_le_three_mul_sum_sq (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

theorem nine_le_sum_mul_sum_inv (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 9 ≤ (a + b + c) * (1 / a + 1 / b + 1 / c) := by
  have h : (a + b + c) * (1 / a + 1 / b + 1 / c) = (a + b + c) * (b * c + a * c + a * b) / (a * b * c) := by
    field_simp
  rw [h, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (a - c)), mul_nonneg hc.le (sq_nonneg (a - b))]

theorem two_mul_cross_le_sum_sq_three (x y z : ℝ) : 2 * x * y + 2 * y * z - 2 * z * x ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
  nlinarith [sq_nonneg (x - y + z)]

theorem abs_add_div_one_add_abs_le (a b : ℝ) : |a + b| / (1 + |a + b|) ≤ |a| / (1 + |a|) + |b| / (1 + |b|) := by
  have hx := abs_nonneg a
  have hy := abs_nonneg b
  have hs0 := abs_nonneg (a + b)
  have hs : |a + b| ≤ |a| + |b| :=
    abs_le.2 ⟨by linarith [neg_abs_le a, neg_abs_le b], by linarith [le_abs_self a, le_abs_self b]⟩
  generalize |a| = x at *
  generalize |b| = y at *
  generalize |a + b| = s at *
  have h1 : s / (1 + s) ≤ (x + y) / (1 + (x + y)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hx hy, mul_nonneg (mul_nonneg hx hy) hx, mul_nonneg (mul_nonneg hx hy) hy]
  exact le_trans h1 h2

theorem log_le_div_exp_one (x : ℝ) (hx : 0 < x) : Real.log x ≤ x / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx (Real.exp_pos 1))
  rw [Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  linarith

theorem one_sub_inv_le_log (x : ℝ) (hx : 0 < x) : 1 - 1 / x ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  rw [one_div]
  linarith

theorem sin_add_cos_le_sqrt_two (x : ℝ) : Real.sin x + Real.cos x ≤ Real.sqrt 2 := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x - Real.cos x)]

theorem central_choose_le_four_pow (n : ℕ) : Nat.choose (2 * n) n ≤ 4 ^ n := by
  have h1 : (2*n).choose n ≤ ∑ i ∈ Finset.range (2*n+1), (2*n).choose i := by
    apply Finset.single_le_sum (f := fun i => (2*n).choose i) (fun i _ => Nat.zero_le _)
    exact Finset.mem_range.mpr (by omega)
  rw [Nat.sum_range_choose] at h1
  calc (2*n).choose n ≤ 2^(2*n) := h1
    _ = 4^n := by rw [pow_mul]; norm_num

theorem three_mul_sum_range_sq_le_cube (n : ℕ) : 3 * ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih, Nat.zero_le k, Nat.zero_le (k^2)]

theorem rearrangement_two_terms (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : a * d + b * c ≤ a * c + b * d := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)]

theorem titu_two_terms (a b x y : ℝ) (hx : 0 < x) (hy : 0 < y) : (a + b) ^ 2 / (x + y) ≤ a ^ 2 / x + b ^ 2 / y := by
  have h : a ^ 2 / x + b ^ 2 / y - (a + b) ^ 2 / (x + y) = (a*y - b*x)^2 / (x*y*(x+y)) := by
    have hxy : x + y ≠ 0 := by positivity
    field_simp
    ring
  have h2 : 0 ≤ (a*y - b*x)^2 / (x*y*(x+y)) := by positivity
  linarith

theorem four_div_add_le_inv_add_inv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 / (a + b) ≤ 1 / a + 1 / b := by
  have h : 1 / a + 1 / b - 4 / (a + b) = (a - b) ^ 2 / (a * b * (a + b)) := by
    field_simp
    ring
  have h2 : 0 ≤ (a - b) ^ 2 / (a * b * (a + b)) := by positivity
  linarith

theorem two_le_div_add_div (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 ≤ a / b + b / a := by
  rw [div_add_div _ _ hb.ne' ha.ne', le_div_iff₀ (mul_pos hb ha)]
  nlinarith [sq_nonneg (a - b)]

theorem third_le_sum_sq_of_add_eq_one (a b c : ℝ) (h : a + b + c = 1) : 1 / 3 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

theorem pairwise_sum_le_third_of_add_eq_one (a b c : ℝ) (h : a + b + c = 1) : a * b + b * c + c * a ≤ 1 / 3 := by
  have hc : c = 1 - a - b := by linarith
  subst hc
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - (1 - a - b)), sq_nonneg ((1 - a - b) - a)]

theorem cube_avg_le_avg_cube (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : ((a + b) / 2) ^ 3 ≤ (a ^ 3 + b ^ 3) / 2 := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

theorem sqrt_add_sqrt_le_sqrt_two_mul_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt a + Real.sqrt b ≤ Real.sqrt (2 * (a + b)) := by
  have hx : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have hy : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  have h : (Real.sqrt a + Real.sqrt b) ^ 2 ≤ 2 * (a + b) := by
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]
  have h0 : 0 ≤ Real.sqrt a + Real.sqrt b := by positivity
  calc Real.sqrt a + Real.sqrt b = Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) := (Real.sqrt_sq h0).symm
    _ ≤ Real.sqrt (2 * (a + b)) := Real.sqrt_le_sqrt h

theorem sqrt_sub_sqrt_le_sqrt_sub (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) : Real.sqrt a - Real.sqrt b ≤ Real.sqrt (a - b) := by
  have h1 : 0 ≤ a - b := by linarith
  have h : Real.sqrt a ≤ Real.sqrt (a - b) + Real.sqrt b := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · have e1 := Real.sq_sqrt h1
      have e2 := Real.sq_sqrt hb
      have e3 : 0 ≤ Real.sqrt (a - b) * Real.sqrt b := by positivity
      nlinarith
  linarith

theorem sqrt_le_self_of_one_le (x : ℝ) (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  rw [Real.sqrt_le_iff]
  constructor
  · linarith
  · nlinarith

theorem sqrt_sq_add_sq_le_abs_add_abs (x y : ℝ) : Real.sqrt (x ^ 2 + y ^ 2) ≤ |x| + |y| := by
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith [sq_abs x, sq_abs y, abs_nonneg x, abs_nonneg y, mul_nonneg (abs_nonneg x) (abs_nonneg y)]

theorem cube_le_two_pow_of_ten_le (n : ℕ) (h : 10 ≤ n) : n ^ 3 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : 10 * n ≤ n * n := Nat.mul_le_mul_right n hn
    have h2 : 10 * (n * n) ≤ n * (n * n) := Nat.mul_le_mul_right (n*n) hn
    have h3 : (n+1)^3 ≤ 2 * n^3 := by
      nlinarith [h1, h2]
    calc (n+1)^3 ≤ 2 * n^3 := h3
      _ ≤ 2 * 2^n := Nat.mul_le_mul_left 2 ih
      _ = 2^(n+1) := by ring

theorem nat_two_mul_le_sq_add_sq (a b : ℕ) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
  have h : (2 * ((a : ℤ) * (b : ℤ))) ≤ (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by
    nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
  exact_mod_cast h

theorem factorial_mul_factorial_le_factorial_add (n m : ℕ) : n.factorial * m.factorial ≤ (n + m).factorial := by
  exact Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add n m)

theorem two_mul_choose_two_le_sq (n : ℕ) : 2 * n.choose 2 ≤ n ^ 2 := by
  rw [Nat.choose_two_right]
  have h2 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h1 : ∀ x : ℕ, 2 * (x / 2) ≤ x := by
    intro x
    omega
  have := h1 (n * (n - 1))
  rw [sq]
  omega

theorem fib_add_two_le_two_mul_fib_succ (n : ℕ) : Nat.fib (n + 2) ≤ 2 * Nat.fib (n + 1) := by
  rw [Nat.fib_add_two]
  have h : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_mono (by omega : n ≤ n + 1)
  omega

theorem sum_range_half_pow_lt_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i < 2 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h n]
  have : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  linarith

theorem sqrt_le_sum_inv_sqrt (n : ℕ) : Real.sqrt (n : ℝ) ≤ ∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hb : 0 < Real.sqrt ((n:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
    have ha : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    have hab : Real.sqrt n ≤ Real.sqrt ((n:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
    have ha2 := Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    have hb2 := Real.sq_sqrt (by positivity : (0:ℝ) ≤ (n:ℝ)+1)
    have key : Real.sqrt ((n:ℝ)+1) - Real.sqrt n ≤ 1 / Real.sqrt ((n:ℝ)+1) := by
      rw [le_div_iff₀ hb]
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hab)]
    push_cast
    linarith

theorem min_le_avg_and_avg_le_max (a b : ℝ) : min a b ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ max a b := by
  constructor
  · rcases le_total a b with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  · rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith

theorem abs_add_three_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  have h1 := abs_add_le (a + b) c
  have h2 := abs_add_le a b
  linarith

theorem cauchy_schwarz_three_dim (a b c d e f : ℝ) : (a * d + b * e + c * f) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) * (d ^ 2 + e ^ 2 + f ^ 2) := by
  nlinarith [sq_nonneg (a * e - b * d), sq_nonneg (a * f - c * d), sq_nonneg (b * f - c * e)]

theorem mul_sum_le_sum_fourth_pow (a b c : ℝ) : a * b * c * (a + b + c) ≤ a ^ 4 + b ^ 4 + c ^ 4 := by
  nlinarith [sq_nonneg (a^2 - b^2), sq_nonneg (b^2 - c^2), sq_nonneg (c^2 - a^2), sq_nonneg (a*b - b*c), sq_nonneg (b*c - c*a), sq_nonneg (c*a - a*b)]

theorem add_pow_four_le_eight_mul (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  nlinarith [mul_nonneg (sq_nonneg (a+b)) (sq_nonneg (a-b)), pow_nonneg (sq_nonneg (a-b)) 2]

theorem one_sub_le_inv_one_add (x : ℝ) (hx : 0 ≤ x) : 1 - x ≤ 1 / (1 + x) := by
  have h : 0 < 1 + x := by linarith
  rw [le_div_iff₀ h]
  nlinarith [sq_nonneg x]

theorem sqrt_one_add_le_one_add_half (x : ℝ) (hx : -1 ≤ x) : Real.sqrt (1 + x) ≤ 1 + x / 2 := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · linarith
  · nlinarith [sq_nonneg x]

theorem two_le_one_add_inv_pow (n : ℕ) (h : 1 ≤ n) : 2 ≤ (1 + 1 / (n : ℝ)) ^ n := by
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h0 : 0 ≤ 1/(n:ℝ) := by positivity
  have := one_add_mul_le_pow (a := 1/(n:ℝ)) (by linarith) n
  have h2 : (n:ℝ) * (1/(n:ℝ)) = 1 := by field_simp
  rw [h2] at this
  linarith

theorem nat_add_le_mul_add_one (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ a * b + 1 := by
  obtain ⟨x, rfl⟩ : ∃ x, a = x + 1 := ⟨a - 1, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = y + 1 := ⟨b - 1, by omega⟩
  nlinarith [Nat.zero_le (x*y)]

theorem two_pow_le_factorial_of_four_le (n : ℕ) (h : 4 ≤ n) : 2 ^ n ≤ n.factorial := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ, pow_succ]
    calc 2 ^ n * 2 = 2 * 2 ^ n := by ring
      _ ≤ (n + 1) * 2 ^ n := by
        apply Nat.mul_le_mul_right
        omega
      _ ≤ (n + 1) * n.factorial := Nat.mul_le_mul_left _ ih

theorem succ_sq_le_two_mul_sq_of_three_le (n : ℕ) (h : 3 ≤ n) : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by
  have h2 : 3 * n ≤ n * n := Nat.mul_le_mul h (le_refl n)
  nlinarith [h2, h]

theorem three_mul_sub_two_le_cube (x : ℝ) (hx : 0 ≤ x) : 3 * x - 2 ≤ x ^ 3 := by
  have h : 0 ≤ (x - 1) ^ 2 * (x + 2) := mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith [h]

theorem two_le_sq_add_inv_sq (x : ℝ) (hx : x ≠ 0) : 2 ≤ x ^ 2 + 1 / x ^ 2 := by
  have hy : 0 < x ^ 2 := by positivity
  generalize x ^ 2 = y at hy ⊢
  have h : y * y⁻¹ = 1 := mul_inv_cancel₀ hy.ne'
  have h2 : y * y * y⁻¹ = y := by rw [mul_assoc, h, mul_one]
  have h3 := mul_nonneg (sq_nonneg (y - 1)) (inv_pos.2 hy).le
  rw [one_div]
  nlinarith [h, h2, h3]

theorem two_le_abs_add_inv (x : ℝ) (hx : x ≠ 0) : 2 ≤ |x + 1 / x| := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [le_abs]
    right
    have hx' : -x ≠ 0 := neg_ne_zero.mpr hx
    have h1 : 0 ≤ (x+1)^2/(-x) := div_nonneg (sq_nonneg _) (by linarith)
    have e : -(x + 1/x) - 2 = (x+1)^2/(-x) := by
      field_simp
      ring
    linarith
  · rw [le_abs]
    left
    have h1 : 0 ≤ (x-1)^2/x := div_nonneg (sq_nonneg _) h.le
    have e : x + 1/x - 2 = (x-1)^2/x := by
      field_simp
      ring
    linarith

theorem div_lt_add_div_add_of_lt (a b c : ℝ) (hb : 0 < b) (hab : a < b) (hc : 0 < c) : a / b < (a + c) / (b + c) := by
  have hb' : b ≠ 0 := hb.ne'
  have hbc : 0 < b + c := by linarith
  have hbc' : b + c ≠ 0 := hbc.ne'
  have h : (a + c) / (b + c) - a / b = c * (b - a) / (b * (b + c)) := by
    field_simp
    ring
  have h2 : 0 < c * (b - a) / (b * (b + c)) :=
    div_pos (mul_pos hc (sub_pos.2 hab)) (mul_pos hb hbc)
  linarith

theorem div_le_add_div_add_of_div_le (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) (h : a / b ≤ c / d) : a / b ≤ (a + c) / (b + d) := by
  have hx : a = (a / b) * b := by field_simp
  have hy : c = (c / d) * d := by field_simp
  have hbd : 0 < b + d := add_pos hb hd
  rw [le_div_iff₀ hbd]
  have h2 : (a / b) * d ≤ (c / d) * d := mul_le_mul_of_nonneg_right h hd.le
  nlinarith [hx, hy, h2]

theorem exp_le_inv_one_sub (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (by linarith)]
  have h := Real.add_one_le_exp (-x)
  have h2 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 := mul_le_mul_of_nonneg_left h (Real.exp_pos x).le
  nlinarith [h3, h2]

theorem two_mul_exp_avg_le_exp_add_exp (a b : ℝ) : 2 * Real.exp ((a + b) / 2) ≤ Real.exp a + Real.exp b := by
  have h1 : Real.exp ((a+b)/2) = Real.exp (a/2) * Real.exp (b/2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp a = Real.exp (a/2) * Real.exp (a/2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp b = Real.exp (b/2) * Real.exp (b/2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2, h3]
  nlinarith [sq_nonneg (Real.exp (a/2) - Real.exp (b/2))]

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

theorem sum_range_two_pow_lt (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem add_div_one_add_le_sum_div_one_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) / (1 + a + b) ≤ a / (1 + a) + b / (1 + b) := by
  have h1 : (1 + a) ≠ 0 := by positivity
  have h2 : (1 + b) ≠ 0 := by positivity
  have h3 : (1 + a + b) ≠ 0 := by positivity
  have h : a/(1+a) + b/(1+b) - (a+b)/(1+a+b) = a*b*(2+a+b)/((1+a)*(1+b)*(1+a+b)) := by
    field_simp
    ring
  have h4 : 0 ≤ a*b*(2+a+b)/((1+a)*(1+b)*(1+a+b)) := by positivity
  linarith

theorem sub_sq_le_two_mul_sum_sq (a b : ℝ) : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a + b)]

theorem four_mul_le_sq_add_real (a b : ℝ) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem two_le_sq_add_sq_of_add_eq_two (a b : ℝ) (h : a + b = 2) : 2 ≤ a ^ 2 + b ^ 2 := by
  have hb : b = 2 - a := by linarith
  subst hb
  nlinarith [sq_nonneg (a - 1)]

theorem mul_le_avg_cube_three (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : a * b * c ≤ ((a + b + c) / 3) ^ 3 := by
  nlinarith [mul_nonneg ha (sq_nonneg (a - b)), mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg ha (sq_nonneg (a - c)),
    mul_nonneg hb (sq_nonneg (a - b)), mul_nonneg hb (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (a - c)),
    mul_nonneg hc (sq_nonneg (a - b)), mul_nonneg hc (sq_nonneg (b - c)), mul_nonneg hc (sq_nonneg (a - c))]

theorem two_fifty_six_mul_le_pow_four_sum (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) : 256 * (a * b * c * d) ≤ (a + b + c + d) ^ 4 := by
  have h1 : 4*(a*b) ≤ (a+b)^2 := by nlinarith [sq_nonneg (a-b)]
  have h2 : 4*(c*d) ≤ (c+d)^2 := by nlinarith [sq_nonneg (c-d)]
  have h3 : 4*((a+b)*(c+d)) ≤ (a+b+c+d)^2 := by nlinarith [sq_nonneg (a+b-c-d)]
  have h4 : (4*((a+b)*(c+d)))^2 ≤ ((a+b+c+d)^2)^2 :=
    pow_le_pow_left₀ (by positivity) h3 2
  have h5 : (4*(a*b))*(4*(c*d)) ≤ (a+b)^2*(c+d)^2 :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  nlinarith [h4, h5]

theorem sq_sum_four_le_four_mul_sum_sq (a b c d : ℝ) : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

theorem four_mul_le_pow_four_add_three (x : ℝ) : 4 * x ≤ x ^ 4 + 3 := by
  nlinarith [mul_nonneg (sq_nonneg (x-1)) (add_nonneg (sq_nonneg (x+1)) (by norm_num : (0:ℝ) ≤ 2))]

theorem four_mul_prod_le_sum_pow_four (a b c d : ℝ) : 4 * (a * b * c * d) ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 := by
  nlinarith [sq_nonneg (a^2 - b^2), sq_nonneg (c^2 - d^2), sq_nonneg (a*b - c*d)]

theorem schur_inequality_degree_one (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ a * (a - b) * (a - c) + b * (b - a) * (b - c) + c * (c - a) * (c - b) := by
  have key : ∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x →
      0 ≤ x*(x-y)*(x-z)+y*(y-x)*(y-z)+z*(z-x)*(z-y) := by
    intro x y z hz hzy hyx
    have h1 : 0 ≤ (x-y)^2*(x+y-z) := mul_nonneg (sq_nonneg _) (by linarith)
    have h2 : 0 ≤ z*((x-z)*(y-z)) :=
      mul_nonneg hz (mul_nonneg (by linarith) (by linarith))
    nlinarith [h1, h2]
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3 <;>
  first
  | nlinarith [key a b c hc (by assumption) (by assumption)]
  | nlinarith [key a c b hb (by assumption) (by assumption)]
  | nlinarith [key b a c hc (by assumption) (by assumption)]
  | nlinarith [key b c a ha (by assumption) (by assumption)]
  | nlinarith [key c a b hb (by assumption) (by assumption)]
  | nlinarith [key c b a ha (by assumption) (by assumption)]

theorem triangle_product_le_mul (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b - c) * (b + c - a) * (c + a - b) ≤ a * b * c := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;> rcases le_total a c with h3 | h3 <;>
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
    mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3),
    sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a), ha, hb, hc,
    sub_nonneg.2 h1, sub_nonneg.2 h2, sub_nonneg.2 h3]

theorem cyclic_sq_mul_le_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : a ^ 2 * b + b ^ 2 * c + c ^ 2 * a ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  have h1 : 0 ≤ (a - b) ^ 2 * (2 * a + b) := mul_nonneg (sq_nonneg _) (by linarith)
  have h2 : 0 ≤ (b - c) ^ 2 * (2 * b + c) := mul_nonneg (sq_nonneg _) (by linarith)
  have h3 : 0 ≤ (c - a) ^ 2 * (2 * c + a) := mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith [h1, h2, h3]

theorem three_mul_prod_sum_le_sq_pairwise (a b c : ℝ) : 3 * (a * b * c * (a + b + c)) ≤ (a * b + b * c + c * a) ^ 2 := by
  nlinarith [sq_nonneg (a*b - b*c), sq_nonneg (b*c - c*a), sq_nonneg (c*a - a*b)]

theorem two_mul_sum_le_sum_sq_add_three (a b c : ℝ) : 2 * (a + b + c) ≤ a ^ 2 + b ^ 2 + c ^ 2 + 3 := by
  nlinarith [sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg (c - 1)]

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

theorem mul_le_young_with_eps (a b ε : ℝ) (hε : 0 < ε) : a * b ≤ ε * a ^ 2 / 2 + b ^ 2 / (2 * ε) := by
  have h : ε * a ^ 2 / 2 + b ^ 2 / (2 * ε) - a * b = (ε * a - b) ^ 2 / (2 * ε) := by
    field_simp <;> ring
  have h2 : 0 ≤ (ε * a - b) ^ 2 / (2 * ε) := by positivity
  linarith

theorem cyclic_div_sum_between_one_and_two (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 1 < a / (a + b) + b / (b + c) + c / (c + a) ∧ a / (a + b) + b / (b + c) + c / (c + a) < 2 := by
  have h1 : (0:ℝ) < a + b := by positivity
  have h2 : (0:ℝ) < b + c := by positivity
  have h3 : (0:ℝ) < c + a := by positivity
  have h4 : (0:ℝ) < (a + b) * (b + c) := by positivity
  have h5 : (0:ℝ) < (a + b) * (b + c) * (c + a) := by positivity
  have m1 := mul_pos (mul_pos ha ha) hb
  have m2 := mul_pos (mul_pos ha ha) hc
  have m3 := mul_pos (mul_pos hb hb) ha
  have m4 := mul_pos (mul_pos hb hb) hc
  have m5 := mul_pos (mul_pos hc hc) ha
  have m6 := mul_pos (mul_pos hc hc) hb
  have m7 := mul_pos (mul_pos ha hb) hc
  constructor
  · rw [div_add_div _ _ h1.ne' h2.ne', div_add_div _ _ h4.ne' h3.ne', lt_div_iff₀ h5]
    nlinarith
  · rw [div_add_div _ _ h1.ne' h2.ne', div_add_div _ _ h4.ne' h3.ne', div_lt_iff₀ h5]
    nlinarith

theorem eight_mul_sum_mul_pairwise_le_nine_mul_prod_add (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 8 * ((a + b + c) * (a * b + b * c + c * a)) ≤ 9 * ((a + b) * (b + c) * (c + a)) := by
  nlinarith [mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (c - a)), mul_nonneg hc.le (sq_nonneg (a - b))]

theorem one_sub_sq_le_inv_one_add_sq (x : ℝ) : 1 - x ^ 2 ≤ 1 / (1 + x ^ 2) := by
  have h : (0:ℝ) < 1 + x ^ 2 := by positivity
  rw [le_div_iff₀ h]
  nlinarith [sq_nonneg (x ^ 2)]

theorem sq_le_abs_of_abs_le_one (x : ℝ) (h : |x| ≤ 1) : x ^ 2 ≤ |x| := by
  rw [← sq_abs x]
  nlinarith [mul_nonneg (abs_nonneg x) (sub_nonneg.2 h)]

theorem min_le_sqrt_mul_and_sqrt_mul_le_max (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : min a b ≤ Real.sqrt (a * b) ∧ Real.sqrt (a * b) ≤ max a b := by
  have hm0 : 0 < min a b := lt_min ha hb
  have hm1 : min a b ≤ a := min_le_left a b
  have hm2 : min a b ≤ b := min_le_right a b
  have hM1 : a ≤ max a b := le_max_left a b
  have hM2 : b ≤ max a b := le_max_right a b
  have hM0 : 0 ≤ max a b := ha.le.trans hM1
  constructor
  · apply Real.le_sqrt_of_sq_le
    have := mul_le_mul hm1 hm2 hm0.le ha.le
    nlinarith
  · rw [Real.sqrt_le_iff]
    refine ⟨hM0, ?_⟩
    have := mul_le_mul hM1 hM2 hb.le hM0
    nlinarith

theorem sqrt_lt_self_of_one_lt (x : ℝ) (hx : 1 < x) : Real.sqrt x < x := by
  have hx0 : 0 < x := by linarith
  rw [Real.sqrt_lt' hx0]
  nlinarith

theorem self_le_sqrt_of_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ≤ Real.sqrt x := by
  have h2 : x^2 ≤ x := by nlinarith
  have h3 := Real.sqrt_le_sqrt h2
  rw [Real.sqrt_sq h0] at h3
  exact h3

theorem sqrt_succ_sub_sqrt_le_inv (x : ℝ) (hx : 0 < x) : Real.sqrt (x + 1) - Real.sqrt x ≤ 1 / (2 * Real.sqrt x) := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hs2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have ht2 : Real.sqrt (x + 1) ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt (x + 1) - Real.sqrt x)]

theorem sum_inv_sqrt_le_two_sqrt (n : ℕ) : ∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have key : 1 / Real.sqrt ((k:ℝ)+1) ≤ 2*Real.sqrt (((k+1:ℕ):ℝ)) - 2*Real.sqrt (k:ℝ) := by
      push_cast
      have hapos : 0 < Real.sqrt ((k:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
      have hb0 : 0 ≤ Real.sqrt (k:ℝ) := Real.sqrt_nonneg _
      have hab : Real.sqrt (k:ℝ) ≤ Real.sqrt ((k:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
      have ha2 : Real.sqrt ((k:ℝ)+1) ^ 2 = (k:ℝ)+1 := Real.sq_sqrt (by positivity)
      have hb2 : Real.sqrt (k:ℝ) ^ 2 = (k:ℝ) := Real.sq_sqrt (by positivity)
      rw [div_le_iff₀ hapos]
      nlinarith [sq_nonneg (Real.sqrt ((k:ℝ)+1) - Real.sqrt (k:ℝ))]
    linarith

theorem log_le_two_mul_sqrt_sub_one (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * (Real.sqrt x - 1) := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx.le]; ring
  linarith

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

theorem sub_one_le_mul_log (x : ℝ) (hx : 0 < x) : x - 1 ≤ x * Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  have h2 := mul_le_mul_of_nonneg_left h hx.le
  have h3 : x * (x⁻¹ - 1) = 1 - x := by
    rw [mul_sub, mul_inv_cancel₀ hx.ne']
    ring
  rw [h3] at h2
  linarith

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

theorem one_add_sum_le_prod_one_add (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) : 1 + ∑ i ∈ Finset.range n, f i ≤ ∏ i ∈ Finset.range n, (1 + f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hS : 0 ≤ ∑ i ∈ Finset.range n, f i := Finset.sum_nonneg (fun i _ => hf i)
    have hP1 : 1 ≤ ∏ i ∈ Finset.range n, (1 + f i) := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 hP1) (hf n)]

theorem one_sub_pow_le_inv_one_add_mul (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : (1 - x) ^ n ≤ 1 / (1 + (n : ℝ) * x) := by
  have hb : 1 + (n:ℝ)*x ≤ (1+x)^n := one_add_mul_le_pow (by linarith) n
  have hnx : 0 ≤ (n:ℝ)*x := mul_nonneg (Nat.cast_nonneg n) h0
  have hpos : 0 < 1 + (n:ℝ)*x := by linarith
  rw [le_div_iff₀ hpos]
  calc (1-x)^n*(1+(n:ℝ)*x) ≤ (1-x)^n*(1+x)^n :=
        mul_le_mul_of_nonneg_left hb (pow_nonneg (by linarith) n)
    _ = (1-x^2)^n := by rw [← mul_pow]; congr 1; ring
    _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)

theorem four_mul_sum_range_cube_le_pow_four (n : ℕ) : 4 * ∑ i ∈ Finset.range n, i ^ 3 ≤ n ^ 4 := by
  have h : ∀ n : ℕ, 4 * ∑ i ∈ Finset.range n, i ^ 3 + 2 * n ^ 3 = n ^ 4 + n ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      nlinarith [ih]
  have h2 : n ^ 2 ≤ 2 * n ^ 3 := by
    rcases Nat.eq_zero_or_pos n with h0 | hp
    · subst h0; simp
    · have h3 : n ^ 2 * 1 ≤ n ^ 2 * n := Nat.mul_le_mul_left _ hp
      have h4 : n ^ 3 = n ^ 2 * n := by ring
      rw [h4]
      omega
  have h5 := h n
  omega

theorem three_pow_le_factorial_of_seven_le (n : ℕ) (h : 7 ≤ n) : 3 ^ n ≤ n.factorial := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ, Nat.factorial_succ]
    calc 3 ^ n * 3 ≤ n.factorial * 3 := Nat.mul_le_mul_right 3 ih
      _ ≤ n.factorial * (n + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (n + 1) * n.factorial := Nat.mul_comm _ _

theorem nat_le_fib_succ (n : ℕ) : n ≤ Nat.fib (n + 1) := by
  have key : ∀ n : ℕ, n ≤ Nat.fib (n + 1) ∧ n + 1 ≤ Nat.fib (n + 2) := by
    intro n
    induction n with
    | zero =>
      refine ⟨Nat.zero_le _, ?_⟩
      norm_num [Nat.fib_two]
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨h2, ?_⟩
      have hp : 0 < Nat.fib (k + 1) := Nat.fib_pos.2 (by omega)
      have h2' : k + 1 ≤ Nat.fib (k + 1 + 1) := h2
      rw [Nat.fib_add_two]
      omega
  exact (key n).1

theorem three_halves_pow_le_fib_add_two (n : ℕ) : ((3 : ℝ) / 2) ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  have h : ∀ n : ℕ, (3/2:ℝ)^n ≤ (Nat.fib (n+2) : ℝ) ∧ (3/2:ℝ)^(n+1) ≤ (Nat.fib (n+3) : ℝ) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩ <;> norm_num [show Nat.fib 2 = 1 by decide, show Nat.fib 3 = 2 by decide]
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨h2, ?_⟩
      have hf : Nat.fib (k+1+3) = Nat.fib (k+2) + Nat.fib (k+3) := by
        rw [show k+1+3 = (k+2)+2 by ring]
        exact Nat.fib_add_two
      rw [hf]
      push_cast
      have hp : (0:ℝ) < (3/2)^k := by positivity
      have e1 : (3/2:ℝ)^(k+1) = (3/2)^k * (3/2) := by ring
      have e2 : (3/2:ℝ)^(k+1+1) = (3/2)^k * (9/4) := by ring
      linarith
  exact (h n).1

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

theorem two_pow_le_central_choose (n : ℕ) : 2 ^ n ≤ Nat.choose (2 * n) n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : (k+1) * (k+1).centralBinom = 2*(2*k+1) * k.centralBinom :=
      Nat.succ_mul_centralBinom_succ k
    rw [← Nat.centralBinom_eq_two_mul_choose] at ih ⊢
    have h1 := Nat.mul_le_mul_left (2*(k+1)) ih
    have h2 : (k+1) * 2^(k+1) ≤ (k+1) * (k+1).centralBinom := by
      rw [h, pow_succ]
      nlinarith [Nat.zero_le (k * k.centralBinom)]
    exact Nat.le_of_mul_le_mul_left h2 (Nat.succ_pos k)

theorem nat_add_sq_le_two_mul_sq_add (a b : ℕ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  have h : ((a:ℤ) + b)^2 ≤ 2 * ((a:ℤ)^2 + (b:ℤ)^2) := by
    nlinarith [sq_nonneg ((a:ℤ) - b)]
  exact_mod_cast h

theorem abs_sin_mul_cos_le_half (x : ℝ) : |Real.sin x * Real.cos x| ≤ 1 / 2 := by
  rw [abs_mul]
  have h1 : |Real.sin x| ^ 2 + |Real.cos x| ^ 2 = 1 := by
    rw [sq_abs, sq_abs]
    exact Real.sin_sq_add_cos_sq x
  nlinarith [sq_nonneg (|Real.sin x| - |Real.cos x|)]

theorem abs_div_one_add_sq_le_half (x : ℝ) : |x| / (1 + x ^ 2) ≤ 1 / 2 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

theorem self_le_exp_sub_one (x : ℝ) : x ≤ Real.exp (x - 1) := by
  have h := Real.add_one_le_exp (x - 1)
  rwa [sub_add_cancel] at h

theorem log_add_log_le_two_mul_log_avg (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : Real.log a + Real.log b ≤ 2 * Real.log ((a + b) / 2) := by
  have h1 : Real.log a + Real.log b = Real.log (a*b) := (Real.log_mul ha.ne' hb.ne').symm
  have h2 : 2 * Real.log ((a+b)/2) = Real.log (((a+b)/2)^2) := by
    rw [Real.log_pow]; norm_num
  rw [h1, h2]
  apply Real.log_le_log (mul_pos ha hb)
  nlinarith [sq_nonneg (a-b)]

theorem titu_three_terms (a b c x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (a + b + c) ^ 2 / (x + y + z) ≤ a ^ 2 / x + b ^ 2 / y + c ^ 2 / z := by
  obtain ⟨p, rfl⟩ : ∃ p, a = p * x := ⟨a / x, by field_simp⟩
  obtain ⟨q, rfl⟩ : ∃ q, b = q * y := ⟨b / y, by field_simp⟩
  obtain ⟨r, rfl⟩ : ∃ r, c = r * z := ⟨c / z, by field_simp⟩
  have h1 : (p * x) ^ 2 / x = p ^ 2 * x := by
    rw [div_eq_iff hx.ne']; ring
  have h2 : (q * y) ^ 2 / y = q ^ 2 * y := by
    rw [div_eq_iff hy.ne']; ring
  have h3 : (r * z) ^ 2 / z = r ^ 2 * z := by
    rw [div_eq_iff hz.ne']; ring
  rw [h1, h2, h3, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (mul_pos hx hy).le (sq_nonneg (p - q)),
    mul_nonneg (mul_pos hx hz).le (sq_nonneg (p - r)),
    mul_nonneg (mul_pos hy hz).le (sq_nonneg (q - r))]

theorem abs_sub_le_max_of_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |a - b| ≤ max a b := by
  rw [abs_le]
  have h1 := le_max_left a b
  have h2 := le_max_right a b
  constructor <;> linarith

theorem abs_add_abs_le_sqrt_two_mul_sum_sq (x y : ℝ) : |x| + |y| ≤ Real.sqrt (2 * (x ^ 2 + y ^ 2)) := by
  have h : (|x| + |y|) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
    nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

theorem cube_sum_le_nine_mul_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b + c) ^ 3 ≤ 9 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  have h1 := mul_nonneg (add_nonneg ha hb) (sq_nonneg (a-b))
  have h2 := mul_nonneg (add_nonneg hb hc) (sq_nonneg (b-c))
  have h3 := mul_nonneg (add_nonneg ha hc) (sq_nonneg (a-c))
  have habc : 0 ≤ a + b + c := by linarith
  have h4 := mul_nonneg habc (sq_nonneg (a-b))
  have h5 := mul_nonneg habc (sq_nonneg (b-c))
  have h6 := mul_nonneg habc (sq_nonneg (a-c))
  nlinarith [h1, h2, h3, h4, h5, h6]

theorem sum_inv_sq_lt_two (n : ℕ) : ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) ^ 2) < 2 := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) ^ 2) ≤ 2 - 2 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hk : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
      have : 1 / (((k:ℝ) + 1) ^ 2) ≤ 2 / ((k:ℝ) + 1) - 2 / (((k + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg hk hk, mul_nonneg hk (sq_nonneg ((k:ℝ)+1)), sq_nonneg ((k:ℝ)+1)]
      linarith
  have h1 := h n
  have h2 : 0 < 2 / ((n : ℝ) + 1) := by positivity
  linarith

theorem log_succ_le_sum_inv (n : ℕ) : Real.log ((n : ℝ) + 1) ≤ ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h : Real.log ((k:ℝ)+1+1) - Real.log ((k:ℝ)+1) ≤ 1/((k:ℝ)+1) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have := Real.log_le_sub_one_of_pos (x := ((k:ℝ)+1+1)/((k:ℝ)+1)) (by positivity)
      have e : ((k:ℝ)+1+1)/((k:ℝ)+1) - 1 = 1/((k:ℝ)+1) := by
        first
          | (field_simp; ring)
          | field_simp
      linarith
    push_cast
    linarith

theorem floor_add_le_floor_add_floor_add_one (x y : ℝ) : ⌊x + y⌋ ≤ ⌊x⌋ + ⌊y⌋ + 1 := by
  rw [Int.floor_le_iff]
  have h1 := Int.lt_floor_add_one x
  have h2 := Int.lt_floor_add_one y
  push_cast
  linarith

theorem three_le_div_add_div_add_div_cyclic (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 ≤ a / b + b / c + c / a := by
  have key : 3 * (a * b * c) ≤ a^2 * c + b^2 * a + c^2 * b := by
    rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;> rcases le_total a c with h3 | h3 <;>
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3), sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a), ha, hb, hc, mul_pos ha hb, mul_pos hb hc, mul_pos ha hc]
  have e : a / b + b / c + c / a = (a^2 * c + b^2 * a + c^2 * b) / (a * b * c) := by
    field_simp <;> ring
  rw [e, le_div_iff₀ (by positivity)]
  linarith

theorem avg_pow_le_avg_pow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : ((a + b) / 2) ^ n ≤ (a ^ n + b ^ n) / 2 := by
  have h : ((1/2:ℝ)*a+(1/2:ℝ)*b)^n ≤ (1/2:ℝ)*a^n+(1/2:ℝ)*b^n :=
    (convexOn_pow n).2 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 hb)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have h1 : (a+b)/2 = (1/2:ℝ)*a+(1/2:ℝ)*b := by ring
  rw [h1]
  linarith

theorem two_mul_sq_mul_sq_le_pow_four_add (a b : ℝ) : 2 * (a ^ 2 * b ^ 2) ≤ a ^ 4 + b ^ 4 := by
  nlinarith [sq_nonneg (a^2 - b^2)]

theorem mul_sum_le_sum_sq_mul_sq (a b c : ℝ) : a * b * c * (a + b + c) ≤ a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2 := by
  nlinarith [sq_nonneg (a*b - b*c), sq_nonneg (b*c - c*a), sq_nonneg (c*a - a*b)]

theorem two_mul_sub_le_sq_div (a b : ℝ) (hb : 0 < b) : 2 * a - b ≤ a ^ 2 / b := by
  rw [le_div_iff₀ hb]
  nlinarith [sq_nonneg (a - b)]

theorem four_le_add_four_div (x : ℝ) (hx : 0 < x) : 4 ≤ x + 4 / x := by
  have h : 4 / x * x = 4 := div_mul_cancel₀ 4 hx.ne'
  by_contra hc
  push_neg at hc
  nlinarith [sq_nonneg (x - 2), mul_pos hx hx, mul_lt_mul_of_pos_right hc hx]

theorem add_inv_le_neg_two (x : ℝ) (hx : x < 0) : x + 1 / x ≤ -2 := by
  have hne : x ≠ 0 := hx.ne
  have hy : x * (1 / x) = 1 := by
    rw [one_div]
    exact mul_inv_cancel₀ hne
  have hyneg : 1 / x < 0 := by
    rw [one_div]
    exact inv_lt_zero.mpr hx
  generalize 1 / x = y at hy hyneg ⊢
  by_contra h
  push_neg at h
  nlinarith [sq_nonneg (x - y), mul_pos (by linarith : 0 < x + y + 2) (by linarith : 0 < -(x + y))]

theorem three_quarter_sq_add_le_sq_add_mul_add_sq (a b : ℝ) : 3 / 4 * (a + b) ^ 2 ≤ a ^ 2 + a * b + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem quarter_sq_add_le_sq_sub_mul_add_sq (a b : ℝ) : (a + b) ^ 2 / 4 ≤ a ^ 2 - a * b + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem two_div_one_add_mul_le_sum_inv_one_add_sq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 1 ≤ a * b) : 2 / (1 + a * b) ≤ 1 / (1 + a ^ 2) + 1 / (1 + b ^ 2) := by
  have h1 : 0 < 1 + a ^ 2 := by positivity
  have h2 : 0 < 1 + b ^ 2 := by positivity
  have h3 : 0 < 1 + a * b := by nlinarith [mul_nonneg ha hb]
  have key : 1 / (1 + a ^ 2) + 1 / (1 + b ^ 2) - 2 / (1 + a * b)
      = (a * b - 1) * (a - b) ^ 2 / ((1 + a ^ 2) * (1 + b ^ 2) * (1 + a * b)) := by
    field_simp
    ring
  have hnn : 0 ≤ (a * b - 1) * (a - b) ^ 2 / ((1 + a ^ 2) * (1 + b ^ 2) * (1 + a * b)) := by
    apply div_nonneg
    · exact mul_nonneg (by linarith) (sq_nonneg _)
    · exact (mul_pos (mul_pos h1 h2) h3).le
  linarith

theorem sq_div_one_add_pow_four_le_half (x : ℝ) : x ^ 2 / (1 + x ^ 4) ≤ 1 / 2 := by
  have h : 0 < 1 + x ^ 4 := by positivity
  rw [div_le_iff₀ h]
  nlinarith [sq_nonneg (x^2 - 1)]

theorem inv_sq_succ_le_inv_sub_inv_succ (n : ℕ) (h : 1 ≤ n) : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
  have hx : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast h
  have hx0 : (0:ℝ) < (n:ℝ) := by linarith
  have hx1 : (0:ℝ) < (n:ℝ) + 1 := by linarith
  have h1 : 1 / (n:ℝ) - 1 / ((n:ℝ) + 1) = 1 / ((n:ℝ) * ((n:ℝ) + 1)) := by
    field_simp <;> ring_nf
  rw [h1]
  apply one_div_le_one_div_of_le
  · positivity
  · nlinarith

theorem cube_le_three_mul_sum_range_succ_sq (n : ℕ) : n ^ 3 ≤ 3 * ∑ i ∈ Finset.range (n + 1), i ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h : (k+1)^3 ≤ k^3 + 3*(k+1)^2 := by
      nlinarith [sq_nonneg k, Nat.zero_le k]
    calc (k+1)^3 ≤ k^3 + 3*(k+1)^2 := h
      _ ≤ 3 * ∑ i ∈ Finset.range (k + 1), i ^ 2 + 3*(k+1)^2 := Nat.add_le_add_right ih _
      _ = 3 * (∑ i ∈ Finset.range (k + 1), i ^ 2 + (k+1)^2) := by ring

theorem pow_four_le_four_mul_sum_range_succ_cube (n : ℕ) : n ^ 4 ≤ 4 * ∑ i ∈ Finset.range (n + 1), i ^ 3 := by
  have h : ∀ m : ℕ, 4 * ∑ i ∈ Finset.range (m + 1), i ^ 3 = m ^ 2 * (m + 1) ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have e : n ^ 2 * (n + 1) ^ 2 = n ^ 4 + n ^ 2 * (2 * n + 1) := by ring
  rw [h n, e]
  exact Nat.le_add_right _ _

theorem choose_mul_factorial_le_pow (n k : ℕ) : n.choose k * k.factorial ≤ n ^ k := by
  calc n.choose k * k.factorial = n.descFactorial k := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    _ ≤ n ^ k := Nat.descFactorial_le_pow n k

theorem four_pow_le_mul_central_choose (n : ℕ) : 4 ^ n ≤ (2 * n + 1) * Nat.choose (2 * n) n := by
  have h := Nat.sum_range_choose (2 * n)
  calc 4 ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
    _ = ∑ i ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) i := h.symm
    _ ≤ ∑ i ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) n := by
        apply Finset.sum_le_sum
        intro i _
        have h1 := Nat.choose_le_middle i (2 * n)
        have e : 2 * n / 2 = n := by omega
        rwa [e] at h1
    _ = (2 * n + 1) * Nat.choose (2 * n) n := by
        simp

theorem one_add_inv_pow_le_exp_one (n : ℕ) (h : 1 ≤ n) : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
  have hn : (0:ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.one_pos h)
  have hne : (n:ℝ) ≠ 0 := hn.ne'
  have h1 : 1 + 1/(n:ℝ) ≤ Real.exp (1/(n:ℝ)) := by
    have := Real.add_one_le_exp (1/(n:ℝ))
    linarith
  have h0 : 0 ≤ 1 + 1/(n:ℝ) := by positivity
  calc (1 + 1/(n:ℝ))^n ≤ (Real.exp (1/(n:ℝ)))^n := pow_le_pow_left₀ h0 h1 n
    _ = Real.exp ((n:ℝ) * (1/(n:ℝ))) := (Real.exp_nat_mul _ n).symm
    _ = Real.exp 1 := by
      congr 1
      field_simp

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

theorem sq_div_two_le_exp (x : ℝ) (hx : 0 ≤ x) : x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.quadratic_le_exp_of_nonneg hx
  linarith

theorem half_le_log_two : 1 / 2 ≤ Real.log 2 := by
  have h := Real.log_two_gt_d9
  linarith

theorem floor_two_mul_le_two_mul_floor_add_one (x : ℝ) : ⌊2 * x⌋ ≤ 2 * ⌊x⌋ + 1 := by
  have h := Int.lt_floor_add_one x
  have h2 : ⌊2 * x⌋ < 2 * ⌊x⌋ + 2 := by
    rw [Int.floor_lt]
    push_cast
    linarith
  omega

theorem nat_add_div_two_le_max (a b : ℕ) : (a + b) / 2 ≤ max a b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    omega
  · rw [max_eq_left h]
    omega

theorem nat_sq_mul_add_mul_sq_le_cube_add (a b : ℕ) : a ^ 2 * b + a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by
  have ha : (0:ℤ) ≤ a := Int.natCast_nonneg a
  have hb : (0:ℤ) ≤ b := Int.natCast_nonneg b
  have h : (a:ℤ)^2*b + a*b^2 ≤ (a:ℤ)^3+(b:ℤ)^3 := by
    nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg ((a:ℤ)-b))]
  exact_mod_cast h

theorem two_mul_fib_le_fib_add_two (n : ℕ) : 2 * Nat.fib n ≤ Nat.fib (n + 2) := by
  have h : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_mono (Nat.le_succ n)
  rw [Nat.fib_add_two]
  omega

theorem sum_range_geom_le_inv_one_sub (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) : ∑ i ∈ Finset.range n, r ^ i ≤ 1 / (1 - r) := by
  have hpos : 0 < 1 - r := by linarith
  rw [le_div_iff₀ hpos, geom_sum_mul_neg]
  have := pow_nonneg h0 n
  linarith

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

theorem abs_sqrt_sub_sqrt_le_sqrt_abs_sub (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  apply Real.abs_le_sqrt
  have hx := Real.sq_sqrt ha
  have hy := Real.sq_sqrt hb
  have x0 := Real.sqrt_nonneg a
  have y0 := Real.sqrt_nonneg b
  rcases le_total (Real.sqrt a) (Real.sqrt b) with h | h
  · have hab : a ≤ b := by
      nlinarith [mul_nonneg (sub_nonneg.2 h) (add_nonneg x0 y0)]
    rw [abs_of_nonpos (by linarith)]
    nlinarith [mul_nonneg x0 (sub_nonneg.2 h)]
  · have hab : b ≤ a := by
      nlinarith [mul_nonneg (sub_nonneg.2 h) (add_nonneg x0 y0)]
    rw [abs_of_nonneg (by linarith)]
    nlinarith [mul_nonneg y0 (sub_nonneg.2 h)]

theorem abs_le_sqrt_sq_add_sq (x y : ℝ) : |x| ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])

theorem neg_sqrt_two_le_sin_add_cos (x : ℝ) : -Real.sqrt 2 ≤ Real.sin x + Real.cos x := by
  have h : (Real.sin x + Real.cos x)^2 ≤ 2 := by
    nlinarith [sq_nonneg (Real.sin x - Real.cos x), Real.sin_sq_add_cos_sq x]
  have h2 := Real.abs_le_sqrt h
  have h3 := neg_abs_le (Real.sin x + Real.cos x)
  linarith

theorem half_le_sin_pow_four_add_cos_pow_four (x : ℝ) : 1 / 2 ≤ Real.sin x ^ 4 + Real.cos x ^ 4 := by
  have h : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  have h2 : (Real.sin x ^ 2 + Real.cos x ^ 2) ^ 2 = 1 := by rw [h]; norm_num
  nlinarith [sq_nonneg (Real.sin x ^ 2 - Real.cos x ^ 2), h2]

theorem mul_mul_le_one_div_27_of_add_eq_one (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) : a * b * c ≤ 1 / 27 := by
  have hc' : c = 1 - a - b := by linarith
  subst hc'
  nlinarith [mul_nonneg ha (sq_nonneg (b - (1 - a - b))), mul_nonneg hb (sq_nonneg ((1 - a - b) - a)), mul_nonneg hc (sq_nonneg (a - b)),
    mul_nonneg ha (sq_nonneg (a - b)), mul_nonneg ha (sq_nonneg (a - (1 - a - b))),
    mul_nonneg hb (sq_nonneg (a - b)), mul_nonneg hb (sq_nonneg (b - (1 - a - b))),
    mul_nonneg hc (sq_nonneg (a - (1 - a - b))), mul_nonneg hc (sq_nonneg (b - (1 - a - b)))]

theorem quarter_le_cube_add_cube_of_add_eq_one (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1) : 1 / 4 ≤ a ^ 3 + b ^ 3 := by
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [sq_nonneg (a - 1/2)]

theorem mul_sum_sq_le_three_mul_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) ≤ 3 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a-b)), mul_nonneg (add_nonneg hb hc) (sq_nonneg (b-c)), mul_nonneg (add_nonneg ha hc) (sq_nonneg (a-c))]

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

theorem div_add_one_lt_succ_div (x : ℝ) (hx : 0 ≤ x) : x / (x + 1) < (x + 1) / (x + 2) := by
  have h1 : 0 < x + 1 := by linarith
  have h2 : 0 < x + 2 := by linarith
  have key : (x+1)/(x+2) - x/(x+1) = 1/((x+1)*(x+2)) := by
    field_simp <;> ring
  have h3 : 0 < 1/((x+1)*(x+2)) := by positivity
  linarith

theorem half_add_le_sq_add_div (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : (a + b) / 2 ≤ (a ^ 2 + b ^ 2) / (a + b) := by
  have hab : 0 < a + b := by linarith
  rw [le_div_iff₀ hab]
  nlinarith [sq_nonneg (a - b)]

theorem harmonic_mean_le_arith_mean (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 * a * b / (a + b) ≤ (a + b) / 2 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a - b)]

theorem two_sub_le_inv (x : ℝ) (hx : 0 < x) : 2 - x ≤ 1 / x := by
  rw [le_div_iff₀ hx]
  nlinarith [sq_nonneg (x - 1)]

theorem sqrt_le_add_sq_div_two_mul (x a : ℝ) (hx : 0 ≤ x) (ha : 0 < a) : Real.sqrt x ≤ (x + a ^ 2) / (2 * a) := by
  rw [le_div_iff₀ (by positivity)]
  have h : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  nlinarith [sq_nonneg (Real.sqrt x - a), h]

theorem abs_add_abs_le_abs_add_add_abs_sub (a b : ℝ) : |a| + |b| ≤ |a + b| + |a - b| := by
  rcases abs_cases a with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
  rcases abs_cases b with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
  rcases abs_cases (a+b) with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
  rcases abs_cases (a-b) with ⟨h4, h4'⟩ | ⟨h4, h4'⟩ <;>
  linarith

theorem min_le_harmonic_and_harmonic_le_max (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : min a b ≤ 2 * a * b / (a + b) ∧ 2 * a * b / (a + b) ≤ max a b := by
  have hab : 0 < a + b := add_pos ha hb
  constructor
  · rw [le_div_iff₀ hab]
    have hma : min a b ≤ a := min_le_left a b
    have hmb : min a b ≤ b := min_le_right a b
    nlinarith [mul_le_mul_of_nonneg_right hmb ha.le, mul_le_mul_of_nonneg_right hma hb.le]
  · rw [div_le_iff₀ hab]
    have haM : a ≤ max a b := le_max_left a b
    have hbM : b ≤ max a b := le_max_right a b
    nlinarith [mul_le_mul_of_nonneg_right haM hb.le, mul_le_mul_of_nonneg_right hbM ha.le]

theorem sq_sum_range_le_mul_sum_sq (f : ℕ → ℝ) (n : ℕ) : (∑ i ∈ Finset.range n, f i) ^ 2 ≤ (n : ℝ) * ∑ i ∈ Finset.range n, f i ^ 2 := by
  first
  | (have h := sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := f)
     simpa using h)
  | (have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) f (fun _ => (1:ℝ))
     simp at h
     rw [mul_comm]
     exact h)

theorem two_pow_mul_factorial_le_factorial_two_mul (n : ℕ) : 2 ^ n * n.factorial ≤ (2 * n).factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : (2*k+2).factorial = (2*k+2)*(2*k+1).factorial := Nat.factorial_succ (2*k+1)
    have h2 : (2*k+1).factorial = (2*k+1)*(2*k).factorial := Nat.factorial_succ (2*k)
    have h4 : (k+1).factorial = (k+1)*k.factorial := Nat.factorial_succ k
    rw [show 2*(k+1) = 2*k+2 by ring, h1, h2, h4, pow_succ]
    have h5 : (2*k+2) * (2^k * k.factorial) ≤ (2*k+2) * (2*k).factorial :=
      Nat.mul_le_mul_left _ ih
    have h6 : (2*k).factorial ≤ (2*k+1) * (2*k).factorial :=
      Nat.le_mul_of_pos_left _ (by omega)
    have h7 : (2*k+2) * (2*k).factorial ≤ (2*k+2) * ((2*k+1) * (2*k).factorial) :=
      Nat.mul_le_mul_left _ h6
    calc 2^k * 2 * ((k+1) * k.factorial) = (2*k+2) * (2^k * k.factorial) := by ring
      _ ≤ _ := le_trans h5 h7

theorem nat_sub_le_sub_add_sub (a b c : ℕ) : a - b ≤ (a - c) + (c - b) := by
  omega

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

theorem mul_one_add_le_exp_add (x y : ℝ) (hx : -1 ≤ x) (hy : -1 ≤ y) : (1 + x) * (1 + y) ≤ Real.exp (x + y) := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h2 : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  rw [Real.exp_add]
  calc (1+x)*(1+y) ≤ Real.exp x * (1+y) := mul_le_mul_of_nonneg_right h1 (by linarith)
    _ ≤ Real.exp x * Real.exp y := mul_le_mul_of_nonneg_left h2 (Real.exp_pos x).le

theorem log_add_le_log_two_add_log_add_log (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) : Real.log (a + b) ≤ Real.log 2 + Real.log a + Real.log b := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have h : Real.log (2*a*b) = Real.log 2 + Real.log a + Real.log b := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
  rw [← h]
  apply Real.log_le_log (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb)]

theorem inv_succ_le_log_one_add_inv (n : ℕ) (h : 1 ≤ n) : 1 / ((n : ℝ) + 1) ≤ Real.log (1 + 1 / (n : ℝ)) := by
  have hn : (0:ℝ) < n := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one h)
  have hx : 0 < 1 + 1/(n:ℝ) := by positivity
  have h1 := Real.one_sub_inv_le_log_of_pos hx
  have e : 1 - (1 + 1/(n:ℝ))⁻¹ = 1/((n:ℝ)+1) := by
    have hn1 : (n:ℝ) + 1 ≠ 0 := by positivity
    have hn0 : (n:ℝ) ≠ 0 := ne_of_gt hn
    field_simp <;> ring
  rw [e] at h1
  exact h1

theorem sum_range_mul_two_pow_le (n : ℕ) : ∑ i ∈ Finset.range n, i * 2 ^ i ≤ n * 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 : k * 2^k + k*2^k = k * 2^(k+1) := by ring
    have h2 : k * 2^(k+1) ≤ (k+1)*2^(k+1) := Nat.mul_le_mul_right _ (Nat.le_succ k)
    nlinarith [ih, h1, h2]

theorem sum_range_mul_factorial_lt_factorial (n : ℕ) : ∑ i ∈ Finset.range n, i * i.factorial < n.factorial := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, i * i.factorial + 1 = n.factorial := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.factorial_succ]
      nlinarith [ih]
  have := h n
  omega

theorem cyclic_sq_div_ge_sum (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a + b + c ≤ a ^ 2 / b + b ^ 2 / c + c ^ 2 / a := by
  have key : ∀ x y : ℝ, 0 < y → 2*x - y ≤ x^2/y := by
    intro x y hy
    rw [le_div_iff₀ hy]
    nlinarith [sq_nonneg (x-y)]
  have h1 := key a b hb
  have h2 := key b c hc
  have h3 := key c a ha
  linarith

theorem sum_sq_le_sq_sum_of_nonneg (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : a ^ 2 + b ^ 2 + c ^ 2 ≤ (a + b + c) ^ 2 := by
  nlinarith [mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg ha hc]

theorem sum_sq_mul_sq_le_sum_pow_four (a b c : ℝ) : a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2 ≤ a ^ 4 + b ^ 4 + c ^ 4 := by
  nlinarith [sq_nonneg (a^2 - b^2), sq_nonneg (b^2 - c^2), sq_nonneg (c^2 - a^2)]

theorem sq_sum_sq_le_add_mul_add_cube (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a ^ 2 + b ^ 2) ^ 2 ≤ (a + b) * (a ^ 3 + b ^ 3) := by
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (a-b))]

theorem mul_add_add_le_sq_add_sq_add_one (x y : ℝ) : x * y + x + y ≤ x ^ 2 + y ^ 2 + 1 := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x - 1), sq_nonneg (y - 1)]

theorem succ_sq_le_two_pow_of_six_le (n : ℕ) (h : 6 ≤ n) : (n + 1) ^ 2 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h2 : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
    rw [h2]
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

theorem max_add_zero_le_add_max_zero (a b : ℝ) : max (a + b) 0 ≤ max a 0 + max b 0 := by
  apply max_le
  · linarith [le_max_left a 0, le_max_left b 0]
  · linarith [le_max_right a 0, le_max_right b 0]

theorem sq_mul_add_mul_sub_one_le_prod_sq_add_one (a b c : ℝ) : (a * b + b * c + c * a - 1) ^ 2 ≤ (a ^ 2 + 1) * (b ^ 2 + 1) * (c ^ 2 + 1) := by
  nlinarith [sq_nonneg (a + b + c - a * b * c)]

theorem sq_mul_sub_mul_le_prod_sum_sq (a b c d : ℝ) : (a * d - b * c) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a * c + b * d)]

theorem lt_sqrt_sq_add_one (x : ℝ) : x < Real.sqrt (x ^ 2 + 1) := by
  apply Real.lt_sqrt_of_sq_lt
  linarith

theorem ceil_add_le_ceil_add_ceil (x y : ℝ) : ⌈x + y⌉ ≤ ⌈x⌉ + ⌈y⌉ := by
  rw [Int.ceil_le]
  push_cast
  exact add_le_add (Int.le_ceil x) (Int.le_ceil y)

theorem fib_sq_le_mul_fib_succ (n : ℕ) : Nat.fib n ^ 2 ≤ Nat.fib n * Nat.fib (n + 1) := by
  rw [pow_two]
  exact Nat.mul_le_mul le_rfl (Nat.fib_mono (Nat.le_succ n))

theorem fib_add_three_le_three_mul_fib_succ (n : ℕ) : Nat.fib (n + 3) ≤ 3 * Nat.fib (n + 1) := by
  have h1 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two (n := n + 1)
  have h2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two (n := n)
  have h3 : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_mono (Nat.le_succ n)
  omega

theorem nat_min_le_add_div_two (a b : ℕ) : min a b ≤ (a + b) / 2 := by
  have h1 := min_le_left a b
  have h2 := min_le_right a b
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
  omega

theorem six_mul_choose_three_le_cube (n : ℕ) : 6 * n.choose 3 ≤ n ^ 3 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  have h2 := Nat.descFactorial_le_pow n 3
  have h3 : Nat.factorial 3 = 6 := rfl
  rw [h3] at h
  rw [← h]
  exact h2

theorem one_le_abs_sin_add_abs_cos_le_sqrt_two (x : ℝ) : 1 ≤ |Real.sin x| + |Real.cos x| ∧ |Real.sin x| + |Real.cos x| ≤ Real.sqrt 2 := by
  have h1 : |Real.sin x| ^ 2 + |Real.cos x| ^ 2 = 1 := by
    rw [sq_abs, sq_abs]
    exact Real.sin_sq_add_cos_sq x
  have hs : 0 ≤ |Real.sin x| := abs_nonneg _
  have hc : 0 ≤ |Real.cos x| := abs_nonneg _
  constructor
  · by_contra h
    push_neg at h
    nlinarith [mul_nonneg hs hc]
  · have h2 : (|Real.sin x| + |Real.cos x|) ^ 2 ≤ 2 := by
      nlinarith [sq_nonneg (|Real.sin x| - |Real.cos x|)]
    exact le_trans (le_abs_self _) (Real.abs_le_sqrt h2)

theorem avg_three_le_sqrt_mean_sq (a b c : ℝ) : (a + b + c) / 3 ≤ Real.sqrt ((a ^ 2 + b ^ 2 + c ^ 2) / 3) := by
  have h : ((a + b + c) / 3) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) / 3 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt h)

theorem harmonic_three_le_avg_three (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 / (1 / a + 1 / b + 1 / c) ≤ (a + b + c) / 3 := by
  have h : 1/a+1/b+1/c = (b*c+a*c+a*b)/(a*b*c) := by
    field_simp <;> ring
  rw [h, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_nonneg ha.le (sq_nonneg (b-c)), mul_nonneg hb.le (sq_nonneg (c-a)), mul_nonneg hc.le (sq_nonneg (a-b))]

theorem div_add_div_le_max_div (a b c d : ℝ) (hc : 0 < c) (hd : 0 < d) : (a + b) / (c + d) ≤ max (a / c) (b / d) := by
  have h1 : a / c ≤ max (a / c) (b / d) := le_max_left _ _
  have h2 : b / d ≤ max (a / c) (b / d) := le_max_right _ _
  have h1' := (div_le_iff₀ hc).mp h1
  have h2' := (div_le_iff₀ hd).mp h2
  rw [div_le_iff₀ (add_pos hc hd)]
  nlinarith

theorem chebyshev_two_terms (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : (a + b) * (c + d) ≤ 2 * (a * c + b * d) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)]

theorem cyclic_four_mul_le_sum_sq (a b c d : ℝ) : a * b + b * c + c * d + d * a ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - d), sq_nonneg (d - a)]

theorem nine_mul_prod_le_sum_mul_sum_sq (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 9 * (a * b * c) ≤ (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [mul_nonneg hb (sq_nonneg (a - c)), mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hc (sq_nonneg (a - b)), mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (a - b)), mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (b - c)), mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (c - a))]

theorem four_le_inv_mul_of_add_le_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + b ≤ 1) : 4 ≤ 1 / (a * b) := by
  have hab : 0 < a * b := mul_pos ha hb
  rw [le_div_iff₀ hab]
  have h1 : 0 ≤ (1 - (a + b)) * (1 + (a + b)) := by
    apply mul_nonneg
    · linarith
    · linarith
  nlinarith [sq_nonneg (a - b), h1]

theorem three_le_sq_add_two_div (x : ℝ) (hx : 0 < x) : 3 ≤ x ^ 2 + 2 / x := by
  have h : 3 - x^2 ≤ 2/x := by
    rw [le_div_iff₀ hx]
    nlinarith [mul_nonneg (sq_nonneg (x-1)) (by linarith : (0:ℝ) ≤ x+2)]
  linarith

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

theorem sum_inv_factorial_succ_le_two (n : ℕ) : ∑ i ∈ Finset.range n, 1 / ((i + 1).factorial : ℝ) ≤ 2 := by
  have key : ∀ m : ℕ, ∑ i ∈ Finset.range (m+1), 1/((i+1).factorial:ℝ) ≤ 2 - 1/((m+1).factorial:ℝ) := by
    intro m
    induction m with
    | zero => norm_num [Finset.sum_range_one]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hf : (0:ℝ) < ((k+1).factorial:ℝ) := by positivity
      have h2 : ((k+1+1).factorial:ℝ) = ((k:ℝ)+2) * ((k+1).factorial:ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [h2]
      have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
      have h3 : 1/(((k:ℝ)+2)*((k+1).factorial:ℝ)) ≤ 1/(2*((k+1).factorial:ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h4 : 1/(2*((k+1).factorial:ℝ)) = (1/((k+1).factorial:ℝ))/2 := by
        field_simp
      linarith
  cases n with
  | zero => simp
  | succ m =>
    have h := key m
    have h' : (0:ℝ) < 1/((m+1).factorial:ℝ) := by positivity
    linarith

theorem abs_mul_add_mul_le_sqrt_prod (a b c d : ℝ) : |a * c + b * d| ≤ Real.sqrt ((a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2)) := by
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (a*d - b*c)]

theorem three_mul_sq_mul_le_two_cube_add_cube (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 3 * (a ^ 2 * b) ≤ 2 * a ^ 3 + b ^ 3 := by
  have h : 0 ≤ (a - b) ^ 2 * (2 * a + b) := mul_nonneg (sq_nonneg (a - b)) (by linarith)
  nlinarith [h]

theorem two_le_add_of_mul_eq_one (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (h : x * y = 1) : 2 ≤ x + y := by
  by_contra hc
  push_neg at hc
  nlinarith [sq_nonneg (x - y), mul_pos (sub_pos.mpr hc) (add_pos (add_pos hx hy) (by norm_num : (0:ℝ) < 2))]

theorem add_le_sqrt_two_of_sq_add_sq_eq_one (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : x + y ≤ Real.sqrt 2 := by
  have h2 : (x + y) ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (x - y)]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt h2)

theorem nine_div_two_mul_sum_le_sum_inv_pairs (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 9 / (2 * (a + b + c)) ≤ 1 / (a + b) + 1 / (b + c) + 1 / (c + a) := by
  have hx : 0 < a + b := by linarith
  have hy : 0 < b + c := by linarith
  have hz : 0 < c + a := by linarith
  have hs : 0 < 2 * (a + b + c) := by linarith
  rw [div_add_div _ _ hx.ne' hy.ne', div_add_div _ _ (mul_pos hx hy).ne' hz.ne', div_le_div_iff₀ hs (mul_pos (mul_pos hx hy) hz)]
  nlinarith [mul_nonneg hx.le (sq_nonneg (c - a - (b + c) + (a + b) - (a+b) + (a + b) - (c + a) + (c+a) - (a+b) + 0)), mul_nonneg hx.le (sq_nonneg (c - b)), mul_nonneg hy.le (sq_nonneg (a - c)), mul_nonneg hz.le (sq_nonneg (b - a)), mul_nonneg hx.le (sq_nonneg (a - c)), mul_nonneg hx.le (sq_nonneg (b - a)), mul_nonneg hy.le (sq_nonneg (c - b)), mul_nonneg hy.le (sq_nonneg (b - a)), mul_nonneg hz.le (sq_nonneg (c - b)), mul_nonneg hz.le (sq_nonneg (a - c))]

theorem avg_pow_four_le_avg_pow_four (a b : ℝ) : ((a + b) / 2) ^ 4 ≤ (a ^ 4 + b ^ 4) / 2 := by
  nlinarith [sq_nonneg ((a+b)*(a-b)), sq_nonneg ((a-b)^2), sq_nonneg (a-b), sq_nonneg (a+b)]

theorem sq_add_le_mul_sq_add_inv_mul_sq (a b ε : ℝ) (hε : 0 < ε) : (a + b) ^ 2 ≤ (1 + ε) * a ^ 2 + (1 + 1 / ε) * b ^ 2 := by
  have h : (1 + ε) * a^2 + (1 + 1/ε) * b^2 - (a+b)^2 = (ε*a - b)^2 / ε := by
    field_simp
    ring
  have h2 : 0 ≤ (ε*a - b)^2 / ε := by positivity
  linarith

theorem weighted_sq_le_weighted_sq_sum (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t * a + (1 - t) * b) ^ 2 ≤ t * a ^ 2 + (1 - t) * b ^ 2 := by
  have h2 : 0 ≤ t * (1 - t) * (a - b) ^ 2 :=
    mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (a - b))
  nlinarith [h2]

theorem floor_mul_floor_le_floor_mul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : ⌊x⌋ * ⌊y⌋ ≤ ⌊x * y⌋ := by
  rw [Int.le_floor]
  push_cast
  exact mul_le_mul (Int.floor_le x) (Int.floor_le y) (by exact_mod_cast Int.floor_nonneg.mpr hy) hx

theorem nat_div_add_div_le_add_div (a b c : ℕ) (hc : 0 < c) : a / c + b / c ≤ (a + b) / c := by
  rw [Nat.le_div_iff_mul_le hc, add_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self a c) (Nat.div_mul_le_self b c)

theorem log_two_lt_one : Real.log 2 < 1 := by
  have h := Real.log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num)
  norm_num at h
  linarith

theorem sq_mul_one_sub_le_four_div_27 (x : ℝ) (hx : 0 ≤ x) : x ^ 2 * (1 - x) ≤ 4 / 27 := by
  nlinarith [mul_nonneg (sq_nonneg (x - 2/3)) (by linarith : (0:ℝ) ≤ x + 1/3)]

theorem three_quarters_le_sq_add_self_add_one (x : ℝ) : 3 / 4 ≤ x ^ 2 + x + 1 := by
  nlinarith [sq_nonneg (x + 1/2)]

theorem pow_four_add_sq_le_pow_six_add_one (x : ℝ) : x ^ 4 + x ^ 2 ≤ x ^ 6 + 1 := by
  have h := mul_nonneg (sq_nonneg (x^2-1)) (by positivity : (0:ℝ) ≤ x^2+1)
  nlinarith [h]

theorem sqrt_sq_add_one_le_abs_add_one (x : ℝ) : Real.sqrt (x ^ 2 + 1) ≤ |x| + 1 := by
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith [sq_abs x, abs_nonneg x]

theorem nat_sq_sum_three_le_three_mul_sum_sq (a b c : ℕ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  have h : ((a:ℤ)+b+c)^2 ≤ 3*((a:ℤ)^2+b^2+c^2) := by
    nlinarith [sq_nonneg ((a:ℤ)-b), sq_nonneg ((b:ℤ)-c), sq_nonneg ((a:ℤ)-c)]
  exact_mod_cast h

theorem two_mul_factorial_le_factorial_succ (n : ℕ) (h : 1 ≤ n) : 2 * n.factorial ≤ (n + 1).factorial := by
  rw [Nat.factorial_succ]
  exact Nat.mul_le_mul (by omega) (le_refl _)

theorem nat_choose_le_two_pow_bound (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  first
  | exact Nat.choose_le_two_pow n k
  | by_cases h : k < n + 1
    · have h1 := Nat.sum_range_choose n
      have h2 : n.choose k ≤ ∑ i ∈ Finset.range (n+1), n.choose i :=
        Finset.single_le_sum (f := fun i => n.choose i) (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr h)
      omega
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      exact Nat.zero_le _

theorem sum_range_three_pow_lt (n : ℕ) : ∑ i ∈ Finset.range n, 3 ^ i < 3 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    first | omega | linarith

theorem log_sub_log_le_div_sub_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : Real.log a - Real.log b ≤ a / b - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h
  exact h

theorem mixed_pow_five_le_sum_pow_five (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 4 * b + a * b ^ 4 ≤ a ^ 5 + b ^ 5 := by
  have h : 0 ≤ (a-b)^2 * ((a+b)*(a^2+b^2)) := by positivity
  nlinarith [h]

theorem six_mul_prod_le_sum_mul_sq (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 6 * (a * b * c) ≤ a * (b ^ 2 + c ^ 2) + b * (c ^ 2 + a ^ 2) + c * (a ^ 2 + b ^ 2) := by
  nlinarith [mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (c - a)), mul_nonneg hc (sq_nonneg (a - b))]

theorem sq_mul_add_mul_le_prod_sum_sq (a b c d : ℝ) : (a * d + b * c) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a*c - b*d)]

theorem sq_add_le_mul_sq_add_one (x y : ℝ) : (x + y) ^ 2 ≤ (x ^ 2 + 1) * (y ^ 2 + 1) := by
  nlinarith [sq_nonneg (x*y-1)]

theorem two_mul_sub_sub_two_le_sq_add_sq (x y : ℝ) : 2 * (x - y) - 2 ≤ x ^ 2 + y ^ 2 := by
  nlinarith [sq_nonneg (x - 1), sq_nonneg (y + 1)]

theorem neg_half_le_div_one_add_sq (x : ℝ) : -(1 / 2) ≤ x / (1 + x ^ 2) := by
  have h : (0:ℝ) < 1 + x ^ 2 := by positivity
  rw [le_div_iff₀ h]
  nlinarith [sq_nonneg (x + 1)]

theorem one_add_sq_le_two_mul_one_add_sq (x : ℝ) : (1 + x) ^ 2 ≤ 2 * (1 + x ^ 2) := by
  nlinarith [sq_nonneg (x - 1)]

theorem add_le_one_add_mul_of_le_one (a b : ℝ) (ha : a ≤ 1) (hb : b ≤ 1) : a + b ≤ 1 + a * b := by
  have h := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
  nlinarith [h]

theorem cube_mul_one_sub_le_27_div_256 (x : ℝ) : x ^ 3 * (1 - x) ≤ 27 / 256 := by
  have h : 0 ≤ x^2 + x/2 + 3/16 := by nlinarith [sq_nonneg (x + 1/4)]
  nlinarith [mul_nonneg (sq_nonneg (x - 3/4)) h]

theorem mul_one_sub_sq_le_four_div_27 (x : ℝ) (hx : x ≤ 1) : x * (1 - x) ^ 2 ≤ 4 / 27 := by
  nlinarith [mul_nonneg (sq_nonneg (x-1/3)) (show (0:ℝ) ≤ 4/3 - x by linarith)]

theorem sq_mul_one_sub_sq_le_sixteenth (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : (x * (1 - x)) ^ 2 ≤ 1 / 16 := by
  have ht0 : 0 ≤ x * (1 - x) := mul_nonneg h0 (by linarith)
  have ht1 : x * (1 - x) ≤ 1/4 := by nlinarith [sq_nonneg (x - 1/2)]
  nlinarith [ht0, ht1, mul_nonneg ht0 (sub_nonneg.mpr ht1)]

theorem pos_pow_four_add_pow_three_add_sq_add_self_add_one (x : ℝ) : 0 < x ^ 4 + x ^ 3 + x ^ 2 + x + 1 := by
  nlinarith [sq_nonneg (x^2 + x/2), sq_nonneg (x + 2/3)]

theorem half_le_sq_add_sq_of_add_eq_one (a b : ℝ) (h : a + b = 1) : 1 / 2 ≤ a ^ 2 + b ^ 2 := by
  have hb : b = 1 - a := by linarith
  subst hb
  nlinarith [sq_nonneg (a - 1/2)]

theorem mul_le_half_of_sq_add_sq_eq_one (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : a * b ≤ 1 / 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem three_le_sum_cubes_of_add_eq_three (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 3) : 3 ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  have h1 : a ^ 3 ≥ 3 * a - 2 := by
    nlinarith [mul_nonneg (sq_nonneg (a-1)) (by linarith : (0:ℝ) ≤ a+2)]
  have h2 : b ^ 3 ≥ 3 * b - 2 := by
    nlinarith [mul_nonneg (sq_nonneg (b-1)) (by linarith : (0:ℝ) ≤ b+2)]
  have h3 : c ^ 3 ≥ 3 * c - 2 := by
    nlinarith [mul_nonneg (sq_nonneg (c-1)) (by linarith : (0:ℝ) ≤ c+2)]
  linarith

theorem eight_mul_prod_le_prod_one_sub_of_add_eq_one (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) : 8 * (a * b * c) ≤ (1 - a) * (1 - b) * (1 - c) := by
  have h1 : 1 - a = b + c := by linarith
  have h2 : 1 - b = a + c := by linarith
  have h3 : 1 - c = a + b := by linarith
  rw [h1, h2, h3]
  nlinarith [mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (a - c)), mul_nonneg hc (sq_nonneg (a - b))]

theorem nine_le_sum_inv_of_add_eq_one (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c = 1) : 9 ≤ 1 / a + 1 / b + 1 / c := by
  have key : ∀ x : ℝ, 0 < x → 6 - 9 * x ≤ 1 / x := by
    intro x hx
    rw [le_div_iff₀ hx]
    nlinarith [sq_nonneg (3 * x - 1)]
  have h1 := key a ha
  have h2 := key b hb
  have h3 := key c hc
  linarith

theorem sum_inv_one_add_sq_le_two_div_one_add_mul (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * b ≤ 1) : 1 / (1 + a ^ 2) + 1 / (1 + b ^ 2) ≤ 2 / (1 + a * b) := by
  have h1 : 0 < 1 + a ^ 2 := by positivity
  have h2 : 0 < 1 + b ^ 2 := by positivity
  have h3 : 0 < 1 + a * b := by positivity
  rw [div_add_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) h3]
  nlinarith [mul_nonneg (sub_nonneg.2 h) (sq_nonneg (a - b))]

theorem max_le_add_of_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : max a b ≤ a + b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

theorem abs_sub_abs_le_abs_add_real (a b : ℝ) : |a| - |b| ≤ |a + b| := by
  rcases abs_cases a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases abs_cases b with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
  rcases abs_cases (a + b) with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
  linarith

theorem sqrt_add_sqrt_add_sqrt_le_sqrt_three_mul (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : Real.sqrt a + Real.sqrt b + Real.sqrt c ≤ Real.sqrt (3 * (a + b + c)) := by
  have hx := Real.sq_sqrt ha
  have hy := Real.sq_sqrt hb
  have hz := Real.sq_sqrt hc
  have h : (Real.sqrt a + Real.sqrt b + Real.sqrt c)^2 ≤ 3 * (a + b + c) := by
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b), sq_nonneg (Real.sqrt b - Real.sqrt c), sq_nonneg (Real.sqrt a - Real.sqrt c)]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt h)

theorem two_mul_div_one_add_le_sqrt (x : ℝ) (hx : 0 ≤ x) : 2 * x / (1 + x) ≤ Real.sqrt x := by
  obtain ⟨s, hs0, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ x = s ^ 2 :=
    ⟨Real.sqrt x, Real.sqrt_nonneg x, (Real.sq_sqrt hx).symm⟩
  rw [Real.sqrt_sq hs0, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hs0 (sq_nonneg (s - 1))]

theorem inv_two_mul_sqrt_succ_le_sqrt_succ_sub_sqrt (x : ℝ) (hx : 0 ≤ x) : 1 / (2 * Real.sqrt (x + 1)) ≤ Real.sqrt (x + 1) - Real.sqrt x := by
  have ha : 0 < Real.sqrt (x+1) := Real.sqrt_pos.mpr (by linarith)
  have ha2 : Real.sqrt (x+1) ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
  have hb2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt (x+1) - Real.sqrt x)]

theorem two_mul_sqrt_succ_sub_two_le_sum_inv_sqrt (n : ℕ) : 2 * (Real.sqrt ((n : ℝ) + 1) - 1) ≤ ∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have ha : 0 < Real.sqrt ((n:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
    have h1 := Real.sq_sqrt (show (0:ℝ) ≤ (n:ℝ)+1 by positivity)
    have h2 := Real.sq_sqrt (show (0:ℝ) ≤ (n:ℝ)+1+1 by positivity)
    have key : 2*(Real.sqrt ((n:ℝ)+1+1) - Real.sqrt ((n:ℝ)+1)) ≤ 1/Real.sqrt ((n:ℝ)+1) := by
      rw [le_div_iff₀ ha]
      nlinarith [sq_nonneg (Real.sqrt ((n:ℝ)+1+1) - Real.sqrt ((n:ℝ)+1))]
    push_cast
    linarith

theorem one_add_add_sq_div_two_le_exp (x : ℝ) (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  first
  | exact Real.quadratic_le_exp_of_nonneg hx
  | (have h := Real.sum_le_exp_of_nonneg hx 3
     simp [Finset.sum_range_succ, Nat.factorial] at h
     linarith)

theorem exp_sub_one_le_mul_exp (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have h2 : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos x
  nlinarith [mul_le_mul_of_nonneg_right h h3.le]

theorem log_one_add_le_self_of_neg_one_lt (x : ℝ) (hx : -1 < x) : Real.log (1 + x) ≤ x := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + x by linarith)
  linarith

theorem neg_exp_neg_one_le_mul_log (x : ℝ) (hx : 0 < x) : -Real.exp (-1) ≤ x * Real.log x := by
  have h := Real.log_le_sub_one_of_pos (show 0 < Real.exp (-1) / x from by positivity)
  rw [Real.log_div (Real.exp_pos _).ne' hx.ne', Real.log_exp] at h
  have h2 : -Real.log x ≤ Real.exp (-1) / x := by linarith
  have h3 : -Real.log x * x ≤ Real.exp (-1) := by
    calc -Real.log x * x ≤ Real.exp (-1) / x * x := mul_le_mul_of_nonneg_right h2 hx.le
      _ = Real.exp (-1) := by field_simp
  nlinarith

theorem one_sub_pow_le_exp_neg_mul (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : (1 - x) ^ n ≤ Real.exp (-((n : ℝ) * x)) := by
  have h : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith
  calc (1 - x)^n ≤ (Real.exp (-x))^n := pow_le_pow_left₀ (by linarith) h n
    _ = Real.exp ((n:ℝ) * (-x)) := (Real.exp_nat_mul (-x) n).symm
    _ = Real.exp (-((n:ℝ) * x)) := by
      congr 1
      ring

theorem one_add_pow_le_exp_mul (x : ℝ) (hx : -1 ≤ x) (n : ℕ) : (1 + x) ^ n ≤ Real.exp ((n : ℝ) * x) := by
  have h0 : 0 ≤ 1 + x := by linarith
  have h1 : 1 + x ≤ Real.exp x := by
    have := Real.add_one_le_exp x
    linarith
  have h2 : (1 + x) ^ n ≤ (Real.exp x) ^ n := by
    first
      | exact pow_le_pow_left₀ h0 h1 n
      | exact pow_le_pow_left h0 h1 n
  rw [Real.exp_nat_mul]
  exact h2

theorem one_sub_two_mul_sq_le_cos_two_mul (x : ℝ) : 1 - 2 * x ^ 2 ≤ Real.cos (2 * x) := by
  have h1 : Real.sin x ^ 2 ≤ x ^ 2 := by
    have := Real.abs_sin_le_abs (x := x)
    exact sq_le_sq.mpr this
  have h2 := Real.cos_two_mul x
  have h3 := Real.cos_sq' x
  nlinarith

theorem floor_sub_le_floor_sub_floor (x y : ℝ) : ⌊x - y⌋ ≤ ⌊x⌋ - ⌊y⌋ := by
  rw [Int.floor_le_iff]
  push_cast
  have h1 := Int.lt_floor_add_one x
  have h2 := Int.floor_le y
  linarith

theorem two_mul_floor_le_floor_two_mul (x : ℝ) : 2 * ⌊x⌋ ≤ ⌊2 * x⌋ := by
  rw [Int.le_floor]
  push_cast
  linarith [Int.floor_le x]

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

theorem sq_le_two_pow_add_one (n : ℕ) : n ^ 2 ≤ 2 ^ n + 1 := by
  have h : ∀ n : ℕ, 4 ≤ n → n^2 ≤ 2^n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have h1 : (k+1)^2 = k^2 + 2*k + 1 := by ring
      have h2 : 2^(k+1) = 2^k * 2 := pow_succ 2 k
      rw [h1, h2]
      nlinarith [hk, ih]
  by_cases hn : 4 ≤ n
  · have := h n hn
    exact le_trans this (Nat.le_succ _)
  · have : n < 4 := by omega
    interval_cases n <;> norm_num

theorem two_mul_add_one_le_sq_of_three_le (n : ℕ) (h : 3 ≤ n) : 2 * n + 1 ≤ n ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  nlinarith [Nat.zero_le (m*m), Nat.zero_le m]

theorem choose_le_succ_choose_succ (n k : ℕ) : n.choose k ≤ (n + 1).choose (k + 1) := by
  first
    | (rw [Nat.choose_succ_succ]; exact Nat.le_add_right _ _)
    | (have h := Nat.choose_succ_succ n k
       omega)

theorem factorial_add_le_two_pow_mul_factorial_mul_factorial (n m : ℕ) : (n + m).factorial ≤ 2 ^ (n + m) * n.factorial * m.factorial := by
  have h := Nat.add_choose_mul_factorial_mul_factorial n m
  rw [← h]
  have h2 := Nat.choose_le_two_pow (n + m) m
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)

theorem sum_inv_succ_le_card (n : ℕ) : ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ≤ (n : ℝ) := by
  calc ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ≤ ∑ i ∈ Finset.range n, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have h : (0:ℝ) < (i:ℝ) + 1 := by positivity
        rw [div_le_one h]
        have : (0:ℝ) ≤ (i:ℝ) := Nat.cast_nonneg i
        linarith
    _ = (n:ℝ) := by simp

theorem nat_div_two_pow_le_one (n : ℕ) : (n : ℝ) / 2 ^ n ≤ 1 := by
  have h : ∀ m : ℕ, m ≤ 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have hp : 0 < 2 ^ k := by positivity
      rw [pow_succ]
      omega
  have h2 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast h n
  exact (div_le_one (by positivity)).mpr h2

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

theorem mul_le_sq_max_of_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a * b ≤ (max a b) ^ 2 := by
  have h1 : a ≤ max a b := le_max_left a b
  have h2 : b ≤ max a b := le_max_right a b
  have h3 : 0 ≤ max a b := ha.trans h1
  rw [sq]
  exact mul_le_mul h1 h2 hb h3

theorem sq_mul_le_sq_avg_sq (a b : ℝ) : (a * b) ^ 2 ≤ ((a ^ 2 + b ^ 2) / 2) ^ 2 := by
  nlinarith [sq_nonneg (a^2 - b^2)]

theorem nat_mul_le_sq_max (a b : ℕ) : a * b ≤ (max a b) ^ 2 := by
  have ha : a ≤ max a b := le_max_left a b
  have hb : b ≤ max a b := le_max_right a b
  calc a * b ≤ max a b * max a b := Nat.mul_le_mul ha hb
    _ = (max a b) ^ 2 := (pow_two _).symm

theorem three_mul_sub_two_mul_le_cube_div_sq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) : 3 * a - 2 * b ≤ a ^ 3 / b ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg (a-b)) (by positivity : (0:ℝ) ≤ a+2*b)]

theorem sum_sq_sub_cyclic_le_three_mul_sum_sq (a b c : ℝ) : (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a + b + c)]

theorem sum_range_fib_lt_fib_add_two (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib i < Nat.fib (n + 1) := by
  have h : ∀ n, ∑ i ∈ Finset.range n, Nat.fib i + 1 = Nat.fib (n+1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have h2 : Nat.fib (k+1+1) = Nat.fib k + Nat.fib (k+1) := Nat.fib_add_two
      omega
  have := h n
  omega

end Inequalities
