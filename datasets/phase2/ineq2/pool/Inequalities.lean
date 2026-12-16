import Mathlib

namespace Inequalities

theorem am_gm_two_sqrt (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a * b) ≤ (a + b) / 2 := by
  rw [Real.sqrt_le_iff]
  constructor
  · linarith
  · nlinarith [sq_nonneg (a - b)]

theorem two_mul_le_sq_add_sq (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem cauchy_two_dim (a b c d : ℝ) : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a * d - b * c)]

theorem sum_mul_le_sum_sq_three (a b c : ℝ) : a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem sq_add_three_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem bernoulli_quadratic (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : 1 + (n : ℝ) * x + (n : ℝ) * ((n : ℝ) - 1) / 2 * x ^ 2 ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : (0:ℝ) ≤ (k:ℝ) * ((k:ℝ) - 1) := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp
      · have : (1:ℝ) ≤ k := by exact_mod_cast h
        nlinarith
    push_cast
    rw [pow_succ (1 + x) k]
    have h2 : 0 ≤ (k:ℝ) * ((k:ℝ) - 1) / 2 * x^3 :=
      mul_nonneg (div_nonneg h1 (by norm_num)) (pow_nonneg hx 3)
    nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : (0:ℝ) ≤ 1 + x)]

theorem nat_sq_le_two_pow (n : ℕ) (h : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    have h4 : 4 * n ≤ n * n := Nat.mul_le_mul_right n hn
    nlinarith [ih, hn, h4]

theorem two_pow_pred_le_factorial (n : ℕ) : 2 ^ (n - 1) ≤ n.factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [Nat.factorial_succ (m+1), pow_succ]
      nlinarith [ih, Nat.factorial_pos (m+1), Nat.zero_le (m * (m+1).factorial)]

theorem sum_inv_sq_le_two_sub_inv (n : ℕ) (hn : 1 ≤ n) : ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Finset.sum_range_one]
  | succ k hk ih =>
    rw [Finset.sum_range_succ]
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    have hk0 : (k:ℝ) ≠ 0 := hk'.ne'
    have hk1 : (k:ℝ) + 1 ≠ 0 := by positivity
    push_cast
    have h : 1/(k:ℝ) - 1/((k:ℝ)+1) = 1/((k:ℝ)*((k:ℝ)+1)) := by
      first
        | (field_simp; ring)
        | field_simp
    have h2 : 1/((k:ℝ)+1)^2 ≤ 1/((k:ℝ)*((k:ℝ)+1)) := by
      apply one_div_le_one_div_of_le (mul_pos hk' (by linarith))
      nlinarith
    linarith

theorem sqrt_le_sum_inv_sqrt (n : ℕ) : Real.sqrt (n : ℝ) ≤ ∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 : Real.sqrt (k:ℝ) ≤ Real.sqrt ((k:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
    have hpos : 0 < Real.sqrt ((k:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
    have hsq : Real.sqrt ((k:ℝ)+1) * Real.sqrt ((k:ℝ)+1) = (k:ℝ)+1 := Real.mul_self_sqrt (by positivity)
    have hk : Real.sqrt (k:ℝ) * Real.sqrt (k:ℝ) = k := Real.mul_self_sqrt (by positivity)
    push_cast
    have key : Real.sqrt ((k:ℝ)+1) - Real.sqrt (k:ℝ) ≤ 1 / Real.sqrt ((k:ℝ)+1) := by
      rw [le_div_iff₀ hpos]
      nlinarith [mul_nonneg (Real.sqrt_nonneg (k:ℝ)) (sub_nonneg.2 h1)]
    linarith

theorem abs_add_three_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  have ha := le_abs_self a
  have hb := le_abs_self b
  have hc := le_abs_self c
  have ha' := neg_abs_le a
  have hb' := neg_abs_le b
  have hc' := neg_abs_le c
  rw [abs_le]
  constructor <;> linarith

theorem abs_mul_le_half_sq_add_sq (a b : ℝ) : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (a + b)]
  · nlinarith [sq_nonneg (a - b)]

theorem div_one_add_sq_le_half (x : ℝ) : x / (1 + x ^ 2) ≤ 1 / 2 := by
  have h : (0:ℝ) < 1 + x ^ 2 := by positivity
  rw [div_le_iff₀ h]
  nlinarith [sq_nonneg (x - 1)]

theorem div_add_div_ge_two (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 ≤ a / b + b / a := by
  have ha' : a ≠ 0 := ha.ne'
  have hb' : b ≠ 0 := hb.ne'
  have h : a / b + b / a = (a^2 + b^2) / (a*b) := by
    field_simp <;> ring
  rw [h, le_div_iff₀ (mul_pos ha hb)]
  nlinarith [sq_nonneg (a - b)]

theorem add_mul_inv_add_inv_ge_four (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 ≤ (a + b) * (1 / a + 1 / b) := by
  have h : (a + b) * (1 / a + 1 / b) = (a + b)^2 / (a * b) := by
    field_simp <;> ring_nf
  rw [h, le_div_iff₀ (mul_pos ha hb)]
  nlinarith [sq_nonneg (a - b)]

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

theorem one_sub_inv_le_log (x : ℝ) (hx : 0 < x) : 1 - 1 / x ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  rw [one_div]
  linarith

theorem sin_mul_cos_le_half (x : ℝ) : Real.sin x * Real.cos x ≤ 1 / 2 := by
  nlinarith [sq_nonneg (Real.sin x - Real.cos x), Real.sin_sq_add_cos_sq x]

theorem geom_sum_le_inv_one_sub (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) : ∑ i ∈ Finset.range n, r ^ i ≤ 1 / (1 - r) := by
  have hpos : 0 < 1 - r := by linarith
  rw [le_div_iff₀ hpos]
  have h := geom_sum_mul_neg r n
  have hp : 0 ≤ r ^ n := pow_nonneg h0 n
  rw [h]
  linarith

theorem nat_four_mul_le_sq_add (a b : ℕ) : 4 * a * b ≤ (a + b) ^ 2 := by
  have h : (4 * (a:ℤ) * b) ≤ ((a:ℤ) + b) ^ 2 := by
    nlinarith [sq_nonneg ((a:ℤ) - b)]
  exact_mod_cast h

theorem nat_sum_sq_le_cube (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih, Nat.zero_le (n*n), Nat.zero_le n, Nat.zero_le (n^2)]

theorem one_add_inv_pow_le_exp_one (n : ℕ) (hn : 1 ≤ n) : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  have h : 1 + 1/(n:ℝ) ≤ Real.exp (1/(n:ℝ)) := by
    have := Real.add_one_le_exp (1/(n:ℝ))
    linarith
  have h0 : 0 ≤ 1 + 1/(n:ℝ) := by positivity
  calc (1 + 1/(n:ℝ))^n ≤ (Real.exp (1/(n:ℝ)))^n := pow_le_pow_left₀ h0 h n
    _ = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp

theorem convex_sq_combination (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t * a + (1 - t) * b) ^ 2 ≤ t * a ^ 2 + (1 - t) * b ^ 2 := by
  have h : 0 ≤ t * (1 - t) * (a - b) ^ 2 :=
    mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (a - b))
  nlinarith [h]

theorem sq_mean_le_mean_sq (a b : ℝ) : ((a + b) / 2) ^ 2 ≤ (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem cube_add_ge_mixed (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b + a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

theorem fourth_pow_add_ge_mixed (a b : ℝ) : a ^ 3 * b + a * b ^ 3 ≤ a ^ 4 + b ^ 4 := by
  nlinarith [mul_nonneg (sq_nonneg (a-b)) (add_nonneg (sq_nonneg (a+b)) (add_nonneg (sq_nonneg a) (sq_nonneg b)))]

theorem am_gm_three (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : a * b * c ≤ ((a + b + c) / 3) ^ 3 := by
  have h : 27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
    nlinarith [mul_nonneg ha (sq_nonneg (a - b)), mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg ha (sq_nonneg (c - a)),
      mul_nonneg hb (sq_nonneg (a - b)), mul_nonneg hb (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (c - a)),
      mul_nonneg hc (sq_nonneg (a - b)), mul_nonneg hc (sq_nonneg (b - c)), mul_nonneg hc (sq_nonneg (c - a))]
  have : ((a + b + c) / 3) ^ 3 = (a + b + c) ^ 3 / 27 := by ring
  rw [this]
  linarith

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

theorem abs_div_one_add_abs_subadditive (a b : ℝ) : |a + b| / (1 + |a + b|) ≤ |a| / (1 + |a|) + |b| / (1 + |b|) := by
  have h1 : |a + b| ≤ |a| + |b| := by
    first
      | exact abs_add_le a b
      | exact abs_add a b
  have hx := abs_nonneg a
  have hy := abs_nonneg b
  have ht := abs_nonneg (a + b)
  generalize |a + b| = t at *
  generalize |a| = x at *
  generalize |b| = y at *
  have hx' : (0:ℝ) < 1 + x := by linarith
  have hy' : (0:ℝ) < 1 + y := by linarith
  have ht' : (0:ℝ) < 1 + t := by linarith
  rw [div_add_div _ _ hx'.ne' hy'.ne', div_le_div_iff₀ ht' (mul_pos hx' hy')]
  nlinarith [mul_nonneg hx hy, mul_nonneg (mul_nonneg hx hy) ht]

theorem fib_le_two_pow (n : ℕ) : Nat.fib n ≤ 2 ^ n := by
  have h : ∀ n : ℕ, Nat.fib n ≤ 2 ^ n ∧ Nat.fib (n+1) ≤ 2 ^ (n+1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨h2, ?_⟩
      have e : Nat.fib (k+1+1) = Nat.fib k + Nat.fib (k+1) := Nat.fib_add_two
      rw [e]
      have p1 : 2 ^ (k+1) = 2 ^ k * 2 := pow_succ 2 k
      have p2 : 2 ^ (k+1+1) = 2 ^ (k+1) * 2 := pow_succ 2 (k+1)
      omega
  exact (h n).1

theorem two_pow_le_succ_factorial (n : ℕ) : 2 ^ n ≤ (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.factorial_succ (k+1)]
    have h : 2 ≤ k + 1 + 1 := by omega
    calc 2^k * 2 ≤ (k+1).factorial * 2 := Nat.mul_le_mul_right 2 ih
      _ ≤ (k+1).factorial * (k+1+1) := Nat.mul_le_mul_left _ h
      _ = (k+1+1) * (k+1).factorial := by ring

theorem nat_two_mul_sum_range_le_sq (n : ℕ) : 2 * ∑ i ∈ Finset.range n, i ≤ n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem div_one_add_le_log_one_add (x : ℝ) (hx : -1 < x) : x / (1 + x) ≤ Real.log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hpos
  have hne : (1 + x) ≠ 0 := ne_of_gt hpos
  have e : x / (1 + x) = 1 - (1 + x)⁻¹ := by
    field_simp <;> ring
  rw [e]
  exact h

theorem exp_le_inv_one_sub (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  have h : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  rw [le_div_iff₀ hpos]
  have h2 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]; simp
  calc Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos x).le
    _ = 1 := h2

theorem sqrt_add_le_add_sqrt (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  have h3 := Real.sqrt_nonneg a
  have h4 := Real.sqrt_nonneg b
  constructor
  · linarith
  · nlinarith [mul_nonneg h3 h4]

theorem sum_inv_mul_succ_le_one (n : ℕ) : ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) ≤ 1 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = 1 - 1 / ((m : ℝ) + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
      have h3 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp
      ring
  rw [h n]
  have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  linarith

theorem lt_midpoint_lt (a b : ℝ) (h : a < b) : a < (a + b) / 2 ∧ (a + b) / 2 < b := by
  constructor <;> linarith

theorem mul_one_sub_le_quarter (x : ℝ) : x * (1 - x) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (x - 1/2)]

theorem one_add_sum_le_prod_one_add (a : ℕ → ℝ) (h : ∀ i, 0 ≤ a i) (n : ℕ) : 1 + ∑ i ∈ Finset.range n, a i ≤ ∏ i ∈ Finset.range n, (1 + a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hS : 0 ≤ ∑ i ∈ Finset.range n, a i := Finset.sum_nonneg (fun i _ => h i)
    have h1 := mul_le_mul_of_nonneg_right ih (by linarith [h n] : (0:ℝ) ≤ 1 + a n)
    have h2 := mul_nonneg hS (h n)
    nlinarith

theorem sq_sum_le_card_mul_sum_sq (a : ℕ → ℝ) (n : ℕ) : (∑ i ∈ Finset.range n, a i) ^ 2 ≤ (n : ℝ) * ∑ i ∈ Finset.range n, (a i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1:ℝ)) a
  simpa using h

theorem nat_factorial_le_pow_self (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, pow_succ]
    have h : m ^ m ≤ (m+1) ^ m := Nat.pow_le_pow_left (Nat.le_succ m) m
    calc (m+1) * m.factorial ≤ (m+1) * (m+1)^m := Nat.mul_le_mul_left _ (ih.trans h)
      _ = (m+1)^m * (m+1) := Nat.mul_comm _ _

theorem nat_two_mul_choose_two_le_sq (n : ℕ) : 2 * n.choose 2 ≤ n ^ 2 := by
  rw [Nat.choose_two_right]
  have h1 : n * (n - 1) ≤ n ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h2 : 2 * (n * (n - 1) / 2) ≤ n * (n - 1) := by
    generalize n * (n - 1) = m
    omega
  exact le_trans h2 h1

theorem sq_add_sq_add_one_ge (a b : ℝ) : a * b + a + b ≤ a ^ 2 + b ^ 2 + 1 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - 1), sq_nonneg (b - 1)]

theorem harmonic_mean_le_geometric_mean (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 * a * b / (a + b) ≤ Real.sqrt (a * b) := by
  have hs0 : 0 ≤ Real.sqrt (a * b) := Real.sqrt_nonneg _
  have hs : Real.sqrt (a * b) * Real.sqrt (a * b) = a * b :=
    Real.mul_self_sqrt (by positivity)
  have hab : 0 < a + b := add_pos ha hb
  have key : 2 * Real.sqrt (a * b) ≤ a + b := by
    by_contra h
    push_neg at h
    have h1 : 0 < 2 * Real.sqrt (a * b) - (a + b) := by linarith
    have h2 : 0 < 2 * Real.sqrt (a * b) + (a + b) := by linarith
    have h3 := mul_pos h1 h2
    nlinarith [sq_nonneg (a - b)]
  rw [div_le_iff₀ hab]
  nlinarith [mul_le_mul_of_nonneg_left key hs0]

theorem three_mul_sum_mul_le_sq_sum (a b c : ℝ) : 3 * (a * b + b * c + c * a) ≤ (a + b + c) ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem nat_two_mul_mul_le_sq_add_sq (n m : ℕ) : 2 * n * m ≤ n ^ 2 + m ^ 2 := by
  have h : (2 * (n:ℤ) * (m:ℤ)) ≤ (n:ℤ)^2 + (m:ℤ)^2 := by
    nlinarith [sq_nonneg ((n:ℤ) - (m:ℤ))]
  exact_mod_cast h

theorem add_inv_ge_two (a : ℝ) (ha : 0 < a) : 2 ≤ a + 1 / a := by
  have hb : 0 < 1 / a := by positivity
  have hab : a * (1 / a) = 1 := mul_one_div_cancel ha.ne'
  generalize 1 / a = b at hb hab ⊢
  by_contra h
  push_neg at h
  have h1 : 0 < 2 - (a + b) := by linarith
  have h2 : 0 < 2 + (a + b) := by linarith
  nlinarith [sq_nonneg (a - b), mul_pos h1 h2]

theorem abs_pow_le_abs_of_abs_lt_one (x : ℝ) (hx : |x| < 1) (n : ℕ) (hn : 1 ≤ n) : |x ^ n| ≤ |x| := by
  rw [abs_pow]
  have h0 : 0 ≤ |x| := abs_nonneg x
  have h1 : |x| ≤ 1 := hx.le
  calc |x| ^ n ≤ |x| ^ 1 := pow_le_pow_of_le_one h0 h1 hn
    _ = |x| := pow_one _

theorem pow_succ_le_pow_of_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : x ^ (n + 1) ≤ x ^ n := by
  rw [pow_succ]
  calc x ^ n * x ≤ x ^ n * 1 := mul_le_mul_of_nonneg_left h1 (pow_nonneg h0 n)
    _ = x ^ n := mul_one _

theorem sq_add_le_two_mul_sq_add_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

theorem am_gm_four (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) : a * b * c * d ≤ ((a + b + c + d) / 4) ^ 4 := by
  have h1 : a*b ≤ ((a+b)/2)^2 := by nlinarith [sq_nonneg (a-b)]
  have h2 : c*d ≤ ((c+d)/2)^2 := by nlinarith [sq_nonneg (c-d)]
  have h3 : ((a+b)/2)*((c+d)/2) ≤ ((a+b+c+d)/4)^2 := by
    nlinarith [sq_nonneg (a+b-c-d)]
  have h4 : a*b*(c*d) ≤ (((a+b)/2)*((c+d)/2))^2 := by
    calc a*b*(c*d) ≤ ((a+b)/2)^2 * ((c+d)/2)^2 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (((a+b)/2)*((c+d)/2))^2 := by ring
  have h5 : (((a+b)/2)*((c+d)/2))^2 ≤ (((a+b+c+d)/4)^2)^2 :=
    pow_le_pow_left₀ (by positivity) h3 2
  calc a*b*c*d = a*b*(c*d) := by ring
    _ ≤ (((a+b)/2)*((c+d)/2))^2 := h4
    _ ≤ (((a+b+c+d)/4)^2)^2 := h5
    _ = ((a+b+c+d)/4)^4 := by ring

theorem sum_sq_mul_sq_le_sum_fourth_pow (a b c : ℝ) : a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2 ≤ a ^ 4 + b ^ 4 + c ^ 4 := by
  nlinarith [sq_nonneg (a^2 - b^2), sq_nonneg (b^2 - c^2), sq_nonneg (c^2 - a^2)]

theorem three_mul_abc_sum_le_sq_pair_sum (a b c : ℝ) : 3 * (a * b * c * (a + b + c)) ≤ (a * b + b * c + c * a) ^ 2 := by
  nlinarith [sq_nonneg (a*b - b*c), sq_nonneg (b*c - c*a), sq_nonneg (c*a - a*b)]

theorem nat_choose_le_pow_self (n k : ℕ) : n.choose k ≤ n ^ k := by
  calc n.choose k ≤ Nat.factorial k * n.choose k := by
        first
          | exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
          | nlinarith [Nat.factorial_pos k, Nat.zero_le (n.choose k)]
    _ = n.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose n k).symm
    _ ≤ n ^ k := Nat.descFactorial_le_pow n k

theorem nat_pow_three_le_three_pow (n : ℕ) : n ^ 3 ≤ 3 ^ n := by
  have h : ∀ m : ℕ, 3 ≤ m → m ^ 3 ≤ 3 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have h1 : (k + 1) ^ 3 ≤ 3 * k ^ 3 := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
        nlinarith [Nat.zero_le (j ^ 3), Nat.zero_le (j ^ 2), Nat.zero_le j]
      calc (k + 1) ^ 3 ≤ 3 * k ^ 3 := h1
        _ ≤ 3 * 3 ^ k := Nat.mul_le_mul_left 3 ih
        _ = 3 ^ (k + 1) := by ring
  by_cases hn : n < 3
  · interval_cases n <;> norm_num
  · exact h n (by omega)

theorem nat_sum_cube_le_pow_four (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 3 ≤ n ^ 4 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [Nat.zero_le (k^3), Nat.zero_le (k^2), Nat.zero_le k, ih]

theorem sum_inv_sqrt_le_two_sqrt (n : ℕ) : ∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have ha : 0 < Real.sqrt ((k:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
    have hb : 0 ≤ Real.sqrt (k:ℝ) := Real.sqrt_nonneg _
    have ha2 : Real.sqrt ((k:ℝ)+1)^2 = k+1 := Real.sq_sqrt (by positivity)
    have hb2 : Real.sqrt (k:ℝ)^2 = k := Real.sq_sqrt (by positivity)
    have key : 1 / Real.sqrt ((k:ℝ)+1) ≤ 2*Real.sqrt ((k:ℝ)+1) - 2*Real.sqrt (k:ℝ) := by
      rw [div_le_iff₀ ha]
      nlinarith [sq_nonneg (Real.sqrt ((k:ℝ)+1) - Real.sqrt (k:ℝ))]
    push_cast
    linarith

theorem log_le_div_exp_one (x : ℝ) (hx : 0 < x) : Real.log x ≤ x / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx (Real.exp_pos 1))
  rw [Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  linarith

theorem abs_sin_add_cos_le_sqrt_two (x : ℝ) : |Real.sin x + Real.cos x| ≤ Real.sqrt 2 := by
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (Real.sin x - Real.cos x), Real.sin_sq_add_cos_sq x]

theorem abs_mul_cos_add_mul_sin_le_sqrt (a b x : ℝ) : |a * Real.cos x + b * Real.sin x| ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  apply Real.abs_le_sqrt
  have h : (a * Real.cos x + b * Real.sin x)^2 + (a * Real.sin x - b * Real.cos x)^2 = (a^2+b^2)*(Real.cos x ^2 + Real.sin x ^2) := by ring
  rw [Real.cos_sq_add_sin_sq] at h
  nlinarith [sq_nonneg (a * Real.sin x - b * Real.cos x)]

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

theorem young_inequality_eps (a b ε : ℝ) (hε : 0 < ε) : a * b ≤ ε * a ^ 2 / 2 + b ^ 2 / (2 * ε) := by
  have h : a * b - ε * a ^ 2 / 2 ≤ b ^ 2 / (2 * ε) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (ε * a - b)]
  linarith

theorem titu_two_terms (a b x y : ℝ) (hx : 0 < x) (hy : 0 < y) : (a + b) ^ 2 / (x + y) ≤ a ^ 2 / x + b ^ 2 / y := by
  have h : a^2/x + b^2/y - (a+b)^2/(x+y) = (a*y - b*x)^2/(x*y*(x+y)) := by
    field_simp
    ring
  have h2 : 0 ≤ (a*y - b*x)^2/(x*y*(x+y)) := by positivity
  linarith

theorem four_div_add_le_inv_add_inv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 / (a + b) ≤ 1 / a + 1 / b := by
  have h : 1 / a + 1 / b - 4 / (a + b) = (a - b)^2 / (a * b * (a + b)) := by
    field_simp
    ring
  have h2 : 0 ≤ (a - b)^2 / (a * b * (a + b)) := by positivity
  linarith

theorem one_add_pow_le_exp_mul (x : ℝ) (hx : -1 ≤ x) (n : ℕ) : (1 + x) ^ n ≤ Real.exp ((n : ℝ) * x) := by
  have h0 : 0 ≤ 1 + x := by linarith
  have h1 : 1 + x ≤ Real.exp x := by
    have := Real.add_one_le_exp x
    linarith
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ h0 h1 n

theorem nat_central_binom_le_four_pow (n : ℕ) : (2 * n).choose n ≤ 4 ^ n := by
  have h := Nat.sum_range_choose (2*n)
  have h2 : (2*n).choose n ≤ ∑ i ∈ Finset.range (2*n+1), (2*n).choose i :=
    Finset.single_le_sum (f := fun i => (2*n).choose i) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  rw [h] at h2
  have h3 : (4:ℕ)^n = 2^(2*n) := by
    rw [pow_mul]
    norm_num
  rw [h3]
  exact h2

theorem nat_add_sq_le_two_mul_sq_add_sq (a b : ℕ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  have h : (((a:ℤ) + b) ^ 2) ≤ 2 * ((a:ℤ) ^ 2 + (b:ℤ) ^ 2) := by
    nlinarith [sq_nonneg ((a:ℤ) - b)]
  exact_mod_cast h

theorem two_mul_abs_le_abs_add_add_abs_sub (a b : ℝ) : 2 * |a| ≤ |a + b| + |a - b| := by
  have h := abs_add_le (a + b) (a - b)
  have e : (a + b) + (a - b) = 2 * a := by ring
  rw [e, abs_mul, abs_two] at h
  exact h

theorem prod_one_add_le_exp_sum (a : ℕ → ℝ) (h : ∀ i, 0 ≤ a i) (n : ℕ) : ∏ i ∈ Finset.range n, (1 + a i) ≤ Real.exp (∑ i ∈ Finset.range n, a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
    have h1 : 1 + a n ≤ Real.exp (a n) := by
      have := Real.add_one_le_exp (a n)
      linarith
    have h2 : 0 ≤ 1 + a n := by
      have := h n
      linarith
    exact mul_le_mul ih h1 h2 (Real.exp_pos _).le

theorem one_sub_sum_le_prod_one_sub (a : ℕ → ℝ) (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1) (n : ℕ) : 1 - ∑ i ∈ Finset.range n, a i ≤ ∏ i ∈ Finset.range n, (1 - a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hS : 0 ≤ ∑ i ∈ Finset.range n, a i := Finset.sum_nonneg (fun i _ => h0 i)
    have h2 := mul_le_mul_of_nonneg_right ih (sub_nonneg.2 (h1 n))
    have h3 := mul_nonneg hS (h0 n)
    nlinarith

theorem log_succ_le_sum_inv (n : ℕ) : Real.log ((n : ℝ) + 1) ≤ ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h : Real.log ((k:ℝ)+1+1) - Real.log ((k:ℝ)+1) ≤ 1/((k:ℝ)+1) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have := Real.log_le_sub_one_of_pos (x := ((k:ℝ)+1+1)/((k:ℝ)+1)) (by positivity)
      have h2 : ((k:ℝ)+1+1)/((k:ℝ)+1) - 1 = 1/((k:ℝ)+1) := by
        rw [div_sub_one (by positivity)]
        congr 1
        ring
      linarith
    push_cast
    linarith

theorem nat_fib_succ_le_two_mul_fib (n : ℕ) (hn : 1 ≤ n) : Nat.fib (n + 1) ≤ 2 * Nat.fib n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
  have h2 : Nat.fib m ≤ Nat.fib (m + 1) := Nat.fib_mono (Nat.le_succ m)
  show Nat.fib (m + 2) ≤ 2 * Nat.fib (m + 1)
  omega

theorem exp_neg_le_inv_one_add (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  have h := Real.add_one_le_exp x
  have h2 : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add]; simp
  have hp := Real.exp_pos (-x)
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_nonneg hp.le (sub_nonneg.mpr h)]

theorem log_le_two_mul_sqrt_sub_one (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * (Real.sqrt x - 1) := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx.le
  linarith

theorem mediant_between (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) (h : a / b < c / d) : a / b < (a + c) / (b + d) ∧ (a + c) / (b + d) < c / d := by
  have h' : a * d < c * b := by
    rw [div_lt_div_iff₀ hb hd] at h
    exact h
  have hbd : 0 < b + d := by linarith
  constructor
  · rw [div_lt_div_iff₀ hb hbd]
    nlinarith
  · rw [div_lt_div_iff₀ hbd hd]
    nlinarith

theorem mul_le_sq_midpoint (a b : ℝ) : a * b ≤ ((a + b) / 2) ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem three_mul_prod_le_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 3 * a * b * c ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  have h : a^3+b^3+c^3 - 3*a*b*c = (a+b+c)*((a-b)^2+(b-c)^2+(c-a)^2)/2 := by ring
  have h2 : 0 ≤ (a+b+c)*((a-b)^2+(b-c)^2+(c-a)^2)/2 := by
    apply div_nonneg
    · apply mul_nonneg
      · linarith
      · positivity
    · norm_num
  linarith

theorem schur_degree_one (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ a * (a - b) * (a - c) + b * (b - a) * (b - c) + c * (c - a) * (c - b) := by
  have key : ∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x →
      0 ≤ x * (x - y) * (x - z) + y * (y - x) * (y - z) + z * (z - x) * (z - y) := by
    intro x y z hz hzy hyx
    have h : x * (x - y) * (x - z) + y * (y - x) * (y - z) + z * (z - x) * (z - y)
        = (x - y)^2 * (x + y - z) + z * (x - z) * (y - z) := by ring
    rw [h]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (by linarith))
      (mul_nonneg (mul_nonneg hz (by linarith)) (by linarith))
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3 <;>
  first
  | nlinarith [key a b c hc (by linarith) (by linarith)]
  | nlinarith [key a c b hb (by linarith) (by linarith)]
  | nlinarith [key b a c hc (by linarith) (by linarith)]
  | nlinarith [key b c a ha (by linarith) (by linarith)]
  | nlinarith [key c a b hb (by linarith) (by linarith)]
  | nlinarith [key c b a ha (by linarith) (by linarith)]

theorem cauchy_three_dim (a b c d e f : ℝ) : (a * d + b * e + c * f) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) * (d ^ 2 + e ^ 2 + f ^ 2) := by
  nlinarith [sq_nonneg (a * e - b * d), sq_nonneg (a * f - c * d), sq_nonneg (b * f - c * e)]

theorem nat_factorial_mul_factorial_le (m n : ℕ) : m.factorial * n.factorial ≤ (m + n).factorial := by
  exact Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add m n)

theorem nat_sum_two_pow_lt (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem sqrt_succ_sub_sqrt_le (x : ℝ) (hx : 0 < x) : Real.sqrt (x + 1) - Real.sqrt x ≤ 1 / (2 * Real.sqrt x) := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have h2 : Real.sqrt (x + 1) ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt (x + 1) - Real.sqrt x)]

theorem abs_sin_add_le (x y : ℝ) : |Real.sin (x + y)| ≤ |Real.sin x| + |Real.sin y| := by
  rw [Real.sin_add]
  calc |Real.sin x * Real.cos y + Real.cos x * Real.sin y|
      ≤ |Real.sin x * Real.cos y| + |Real.cos x * Real.sin y| := abs_add_le _ _
    _ = |Real.sin x| * |Real.cos y| + |Real.cos x| * |Real.sin y| := by rw [abs_mul, abs_mul]
    _ ≤ |Real.sin x| * 1 + 1 * |Real.sin y| :=
        add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one y) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one x) (abs_nonneg _))
    _ = |Real.sin x| + |Real.sin y| := by ring

theorem quad_discriminant_le (a b c : ℝ) (ha : 0 < a) (h : ∀ x : ℝ, 0 ≤ a * x ^ 2 + b * x + c) : b ^ 2 ≤ 4 * a * c := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = -b/(2*a) := ⟨_, rfl⟩
  have h0 := h x
  have hb : b = -(2*a*x) := by
    rw [hx]
    field_simp
  have h1 : 0 ≤ 4*a*(a*x^2+b*x+c) := by
    have : 0 ≤ 4*a := by linarith
    exact mul_nonneg this h0
  rw [hb] at h1 ⊢
  nlinarith [h1]

theorem cube_midpoint_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : ((a + b) / 2) ^ 3 ≤ (a ^ 3 + b ^ 3) / 2 := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

theorem cube_sum_three_le (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b + c) ^ 3 ≤ 9 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b)),
    mul_nonneg (add_nonneg hb hc) (sq_nonneg (b - c)),
    mul_nonneg (add_nonneg ha hc) (sq_nonneg (a - c)),
    mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (a - b)),
    mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (b - c)),
    mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (a - c))]

theorem one_sub_pow_le_inv_one_add_mul (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : (1 - x) ^ n ≤ 1 / (1 + (n : ℝ) * x) := by
  have hb : 1 + (n:ℝ)*x ≤ (1+x)^n := one_add_mul_le_pow (by linarith) n
  have hpos : 0 < 1 + (n:ℝ)*x := by positivity
  rw [le_div_iff₀ hpos]
  calc (1-x)^n*(1+(n:ℝ)*x) ≤ (1-x)^n*(1+x)^n :=
        mul_le_mul_of_nonneg_left hb (pow_nonneg (by linarith) n)
    _ = (1-x^2)^n := by
        rw [← mul_pow]
        congr 1
        ring
    _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)

theorem sqrt_add_sqrt_le_sqrt_two_mul (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt a + Real.sqrt b ≤ Real.sqrt (2 * (a + b)) := by
  have h : (Real.sqrt a + Real.sqrt b)^2 ≤ 2*(a+b) := by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, sq_nonneg (Real.sqrt a - Real.sqrt b)]
  calc Real.sqrt a + Real.sqrt b = Real.sqrt ((Real.sqrt a + Real.sqrt b)^2) :=
        (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt (2*(a+b)) := Real.sqrt_le_sqrt h

theorem cyclic_frac_sum_lt_two (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a / (a + b) + b / (b + c) + c / (c + a) < 2 := by
  have hab : 0 < a + b := by linarith
  have hbc : 0 < b + c := by linarith
  have hca : 0 < c + a := by linarith
  rw [div_add_div _ _ hab.ne' hbc.ne', div_add_div _ _ (mul_pos hab hbc).ne' hca.ne', div_lt_iff₀ (mul_pos (mul_pos hab hbc) hca)]
  have h1 : 0 < a * a * c := by positivity
  have h2 : 0 < a * b * b := by positivity
  have h3 : 0 < b * c * c := by positivity
  have h4 : 0 < a * b * c := by positivity
  nlinarith [h1, h2, h3, h4]

theorem one_lt_cyclic_frac_sum (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 1 < a / (a + b) + b / (b + c) + c / (c + a) := by
  have h1 : a / (a + b + c) < a / (a + b) := by
    first
      | exact div_lt_div_of_pos_left ha (by positivity) (by linarith)
      | (rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [mul_pos ha hc])
  have h2 : b / (a + b + c) < b / (b + c) := by
    first
      | exact div_lt_div_of_pos_left hb (by positivity) (by linarith)
      | (rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [mul_pos hb ha])
  have h3 : c / (a + b + c) < c / (c + a) := by
    first
      | exact div_lt_div_of_pos_left hc (by positivity) (by linarith)
      | (rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [mul_pos hc hb])
  have h4 : a / (a + b + c) + b / (a + b + c) + c / (a + b + c) = 1 := by
    field_simp
  linarith

theorem nat_add_one_sq_le_two_mul_sq_add_two (n : ℕ) : (n + 1) ^ 2 ≤ 2 * n ^ 2 + 2 := by
  zify
  nlinarith [sq_nonneg ((n:ℤ) - 1)]

theorem nat_mul_succ_div_two_le_sq (n : ℕ) : n * (n + 1) / 2 ≤ n ^ 2 := by
  have h : n * (n + 1) ≤ 2 * n ^ 2 := by
    rcases n with _ | k
    · simp
    · nlinarith [Nat.zero_le (k * k), Nat.zero_le k]
  first
    | exact Nat.div_le_of_le_mul h
    | exact (Nat.div_le_iff_le_mul_add_pred (by norm_num)).2 (by omega)
    | (calc n * (n + 1) / 2 ≤ (2 * n ^ 2) / 2 := Nat.div_le_div_right h
        _ = n ^ 2 := by omega)

theorem nat_two_mul_add_one_le_three_pow (n : ℕ) : 2 * n + 1 ≤ 3 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    first | omega | nlinarith [ih]

theorem nat_sq_le_factorial (n : ℕ) (h : 4 ≤ n) : n ^ 2 ≤ n.factorial := by
  induction n, h using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ n hn ih =>
    rw [Nat.factorial_succ]
    have h1 : n + 1 ≤ n ^ 2 := by nlinarith
    nlinarith [Nat.mul_le_mul_left (n+1) ih, Nat.mul_le_mul_left (n+1) h1]

theorem two_le_exp_add_exp_neg (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by
  have h1 := Real.add_one_le_exp x
  have h2 := Real.add_one_le_exp (-x)
  linarith

theorem sub_one_le_mul_log (x : ℝ) (hx : 0 < x) : x - 1 ≤ x * Real.log x := by
  have h := Real.one_sub_inv_le_log_of_pos hx
  have h2 := mul_le_mul_of_nonneg_left h hx.le
  have e : x * (1 - x⁻¹) = x - 1 := by
    rw [mul_sub, mul_one, mul_inv_cancel₀ hx.ne']
  linarith

theorem sqrt_sub_sqrt_le_sqrt_sub (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) : Real.sqrt a - Real.sqrt b ≤ Real.sqrt (a - b) := by
  have h1 : Real.sqrt (a-b)^2 = a-b := Real.sq_sqrt (by linarith)
  have h2 : Real.sqrt b^2 = b := Real.sq_sqrt hb
  have h3 : 0 ≤ Real.sqrt (a-b) * Real.sqrt b := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h4 : Real.sqrt a ≤ Real.sqrt (a-b) + Real.sqrt b := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith
  linarith

theorem add_sub_mul_le_one (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : a + b - a * b ≤ 1 := by
  nlinarith [mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hb1)]

theorem four_mul_le_sq_add_real (a b : ℝ) : 4 * a * b ≤ (a + b) ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem cyclic_sq_mul_sum_le_cube_sum (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : a ^ 2 * b + b ^ 2 * c + c ^ 2 * a ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  have h1 : 0 ≤ (a - b) ^ 2 * (2 * a + b) := mul_nonneg (sq_nonneg _) (by linarith)
  have h2 : 0 ≤ (b - c) ^ 2 * (2 * b + c) := mul_nonneg (sq_nonneg _) (by linarith)
  have h3 : 0 ≤ (c - a) ^ 2 * (2 * c + a) := mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith [h1, h2, h3]

theorem mul_mul_sum_le_fourth_pow_sum (a b c : ℝ) : a * b * c * (a + b + c) ≤ a ^ 4 + b ^ 4 + c ^ 4 := by
  nlinarith [sq_nonneg (a^2 - b^2), sq_nonneg (b^2 - c^2), sq_nonneg (c^2 - a^2), sq_nonneg (a*b - b*c), sq_nonneg (b*c - c*a), sq_nonneg (c*a - a*b)]

theorem eight_mul_le_prod_add_pairs (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 8 * a * b * c ≤ (a + b) * (b + c) * (c + a) := by
  nlinarith [mul_nonneg ha (sq_nonneg (b-c)), mul_nonneg hb (sq_nonneg (c-a)), mul_nonneg hc (sq_nonneg (a-b))]

theorem cyclic_div_sum_ge_three (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 ≤ a / b + b / c + c / a := by
  have key : 3 * (a * b * c) ≤ a^2 * c + b^2 * a + c^2 * b := by
    rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;> rcases le_total a c with h3 | h3 <;>
    nlinarith [mul_nonneg ha.le (sq_nonneg (a-b)), mul_nonneg ha.le (sq_nonneg (b-c)), mul_nonneg ha.le (sq_nonneg (a-c)),
      mul_nonneg hb.le (sq_nonneg (a-b)), mul_nonneg hb.le (sq_nonneg (b-c)), mul_nonneg hb.le (sq_nonneg (a-c)),
      mul_nonneg hc.le (sq_nonneg (a-b)), mul_nonneg hc.le (sq_nonneg (b-c)), mul_nonneg hc.le (sq_nonneg (a-c)),
      sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (a-c), mul_pos ha hb, mul_pos hb hc, mul_pos ha hc]
  have eq : a / b + b / c + c / a = (a^2 * c + b^2 * a + c^2 * b) / (a * b * c) := by
    field_simp
  rw [eq, le_div_iff₀ (by positivity)]
  linarith

theorem two_le_sq_add_inv_sq (x : ℝ) (hx : x ≠ 0) : 2 ≤ x ^ 2 + 1 / x ^ 2 := by
  have hy : 0 < x ^ 2 := by positivity
  have h : x ^ 2 + 1 / x ^ 2 - 2 = (x ^ 2 - 1) ^ 2 / x ^ 2 := by
    field_simp
    ring
  have h2 : 0 ≤ (x ^ 2 - 1) ^ 2 / x ^ 2 := by positivity
  linarith

theorem add_inv_le_neg_two (x : ℝ) (hx : x < 0) : x + 1 / x ≤ -2 := by
  have hy : 1 / x < 0 := by
    rw [one_div]
    exact inv_lt_zero.mpr hx
  have h3 : (x+1)^2 * (1/x) ≤ 0 :=
    mul_nonpos_iff.mpr (Or.inl ⟨sq_nonneg _, le_of_lt hy⟩)
  have hne : x ≠ 0 := ne_of_lt hx
  have h4 : (x+1)^2*(1/x) = x + 2 + 1/x := by
    field_simp
    ring
  linarith

theorem div_le_add_div_add_of_le (a b c : ℝ) (hb : 0 < b) (hc : 0 ≤ c) (hab : a ≤ b) : a / b ≤ (a + c) / (b + c) := by
  rw [div_le_div_iff₀ hb (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hab hc]

theorem one_sub_le_inv_one_add (x : ℝ) (hx : -1 < x) : 1 - x ≤ 1 / (1 + x) := by
  have h : 0 < 1 + x := by linarith
  rw [le_div_iff₀ h]
  nlinarith [sq_nonneg x]

theorem sqrt_one_add_le_one_add_half (x : ℝ) (hx : -1 ≤ x) : Real.sqrt (1 + x) ≤ 1 + x / 2 := by
  rw [Real.sqrt_le_iff]
  constructor
  · linarith
  · nlinarith [sq_nonneg x]

theorem am_le_sqrt_quadratic_mean (a b : ℝ) : (a + b) / 2 ≤ Real.sqrt ((a ^ 2 + b ^ 2) / 2) := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (a - b)]

theorem harmonic_mean_le_arith_mean (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 * a * b / (a + b) ≤ (a + b) / 2 := by
  have hab : 0 < a + b := by linarith
  rw [div_le_iff₀ hab]
  nlinarith [sq_nonneg (a - b)]

theorem min_le_sqrt_mul_le_max (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : min a b ≤ Real.sqrt (a * b) ∧ Real.sqrt (a * b) ≤ max a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor
    · calc a = Real.sqrt (a^2) := (Real.sqrt_sq ha).symm
        _ ≤ Real.sqrt (a*b) := Real.sqrt_le_sqrt (by nlinarith)
    · calc Real.sqrt (a*b) ≤ Real.sqrt (b^2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = b := Real.sqrt_sq hb
  · rw [min_eq_right h, max_eq_left h]
    constructor
    · calc b = Real.sqrt (b^2) := (Real.sqrt_sq hb).symm
        _ ≤ Real.sqrt (a*b) := Real.sqrt_le_sqrt (by nlinarith)
    · calc Real.sqrt (a*b) ≤ Real.sqrt (a^2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = a := Real.sqrt_sq ha

theorem sq_div_one_add_pow_four_le_half (x : ℝ) : x ^ 2 / (1 + x ^ 4) ≤ 1 / 2 := by
  have h : (0:ℝ) < 1 + x ^ 4 := by positivity
  rw [div_le_iff₀ h]
  nlinarith [sq_nonneg (x^2 - 1)]

theorem two_mul_sub_le_sq_div (a b : ℝ) (hb : 0 < b) : 2 * a - b ≤ a ^ 2 / b := by
  rw [le_div_iff₀ hb]
  nlinarith [sq_nonneg (a - b)]

theorem sum_mul_le_third_of_sum_eq_one (a b c : ℝ) (h : a + b + c = 1) : a * b + b * c + c * a ≤ 1 / 3 := by
  have hc : c = 1 - a - b := by linarith
  subst hc
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - (1 - a - b)), sq_nonneg ((1 - a - b) - a)]

theorem mul_le_quarter_of_add_eq_one (a b : ℝ) (h : a + b = 1) : a * b ≤ 1 / 4 := by
  have hb : b = 1 - a := by linarith
  subst hb
  nlinarith [sq_nonneg (a - 1/2)]

theorem half_le_sq_add_sq_of_add_eq_one (a b : ℝ) (h : a + b = 1) : 1 / 2 ≤ a ^ 2 + b ^ 2 := by
  have hb : b = 1 - a := by linarith
  subst hb
  nlinarith [sq_nonneg (a - 1/2)]

theorem sq_det_le_mul_sq_add_sq (a b c d : ℝ) : (a * d - b * c) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a*c + b*d)]

theorem mul_add_mul_le_sqrt_mul_sq_add (a b c d : ℝ) : a * b + c * d ≤ Real.sqrt ((a ^ 2 + c ^ 2) * (b ^ 2 + d ^ 2)) := by
  have h : (a * b + c * d) ^ 2 ≤ (a ^ 2 + c ^ 2) * (b ^ 2 + d ^ 2) := by
    nlinarith [sq_nonneg (a * d - b * c)]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt h)

theorem sqrt_sq_add_sq_triangle (a b c d : ℝ) : Real.sqrt ((a + c) ^ 2 + (b + d) ^ 2) ≤ Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (c ^ 2 + d ^ 2) := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 := Real.sq_sqrt (show 0 ≤ a^2+b^2 by positivity)
  have h2 := Real.sq_sqrt (show 0 ≤ c^2+d^2 by positivity)
  have h3 : a*c+b*d ≤ Real.sqrt (a^2+b^2) * Real.sqrt (c^2+d^2) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (a*d-b*c)]
  nlinarith [h1, h2, h3]

theorem nat_factorial_mul_choose_le_pow (n k : ℕ) : k.factorial * n.choose k ≤ n ^ k := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow n k

theorem nat_mul_le_sq_add_div_four (a b : ℕ) : a * b ≤ (a + b) ^ 2 / 4 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  zify
  nlinarith [sq_nonneg ((a:ℤ) - (b:ℤ))]

theorem nat_two_pow_le_central_binom (n : ℕ) : 2 ^ n ≤ (2 * n).choose n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.centralBinom_eq_two_mul_choose n] at ih
    rw [← Nat.centralBinom_eq_two_mul_choose (n+1)]
    have h := Nat.succ_mul_centralBinom_succ n
    have h2 : (n+1) * (2 * n.centralBinom) ≤ (n+1) * (n+1).centralBinom := by
      nlinarith [h, Nat.zero_le (n * n.centralBinom)]
    have h3 := Nat.le_of_mul_le_mul_left h2 (Nat.succ_pos n)
    rw [pow_succ]
    omega

theorem nat_two_pow_le_factorial (n : ℕ) (h : 4 ≤ n) : 2 ^ n ≤ n.factorial := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ, pow_succ]
    calc 2 ^ n * 2 ≤ n.factorial * 2 := Nat.mul_le_mul_right 2 ih
      _ ≤ n.factorial * (n + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (n + 1) * n.factorial := mul_comm _ _

theorem nat_two_mul_fib_le_fib_add_two (n : ℕ) : 2 * Nat.fib n ≤ Nat.fib (n + 2) := by
  have h : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_mono (Nat.le_succ n)
  rw [Nat.fib_add_two]
  omega

theorem nat_sum_factorial_le_factorial (n : ℕ) : ∑ i ∈ Finset.range n, i.factorial ≤ n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases n with _ | m
    · simp
    · have h : (m+1+1).factorial = (m+2) * (m+1).factorial := Nat.factorial_succ (m+1)
      nlinarith [ih, Nat.factorial_pos (m+1), h]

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

theorem sum_sqrt_le_mul_sqrt (n : ℕ) : ∑ i ∈ Finset.range n, Real.sqrt (i : ℝ) ≤ (n : ℝ) * Real.sqrt (n : ℝ) := by
  have h := Finset.sum_le_card_nsmul (Finset.range n) (fun i : ℕ => Real.sqrt (i : ℝ)) (Real.sqrt (n : ℝ)) (by
    intro i hi
    apply Real.sqrt_le_sqrt
    have := Finset.mem_range.mp hi
    exact_mod_cast this.le)
  simpa [nsmul_eq_mul] using h

theorem nat_sq_le_two_mul_sum_succ (n : ℕ) : n ^ 2 ≤ 2 * ∑ i ∈ Finset.range n, (i + 1) := by
  have h : ∀ m : ℕ, 2 * ∑ i ∈ Finset.range m, (i + 1) = m * (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  rw [h n]
  nlinarith [Nat.zero_le n]

theorem nat_three_mul_sum_sq_le_cube (n : ℕ) : 3 * ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih, Nat.zero_le k]

theorem sq_card_le_sum_mul_sum_inv (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (n : ℕ) : (n : ℝ) ^ 2 ≤ (∑ i ∈ Finset.range n, a i) * ∑ i ∈ Finset.range n, 1 / a i := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun i => Real.sqrt (a i)) (fun i => 1 / Real.sqrt (a i))
  have e1 : ∀ i, Real.sqrt (a i) * (1 / Real.sqrt (a i)) = 1 := by
    intro i
    have := Real.sqrt_pos.2 (ha i)
    field_simp
  have e2 : ∀ i, Real.sqrt (a i) ^ 2 = a i := fun i => Real.sq_sqrt (ha i).le
  have e3 : ∀ i, (1 / Real.sqrt (a i)) ^ 2 = 1 / a i := by
    intro i
    rw [div_pow, e2]
    simp
  have h' : (∑ i ∈ Finset.range n, (1:ℝ)) ^ 2 ≤ (∑ i ∈ Finset.range n, a i) * ∑ i ∈ Finset.range n, 1 / a i := by
    simpa only [e1, e2, e3] using h
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h'
  exact h'

theorem abs_sum_sub_sum_le_sum_abs_sub (a b : ℕ → ℝ) (n : ℕ) : |∑ i ∈ Finset.range n, a i - ∑ i ∈ Finset.range n, b i| ≤ ∑ i ∈ Finset.range n, |a i - b i| := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

theorem pow_five_add_ge_mixed (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b ^ 3 + a ^ 3 * b ^ 2 ≤ a ^ 5 + b ^ 5 := by
  have h : a^5 + b^5 - (a^2*b^3 + a^3*b^2) = (a-b)^2 * ((a+b)*(a^2+a*b+b^2)) := by ring
  have h2 : 0 ≤ (a-b)^2 * ((a+b)*(a^2+a*b+b^2)) := by
    apply mul_nonneg (sq_nonneg _)
    apply mul_nonneg
    · linarith
    · have := mul_nonneg ha hb
      nlinarith [sq_nonneg a, sq_nonneg b]
  linarith

theorem sum_mul_sum_sq_le_three_mul_sum_cube (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) ≤ 3 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a-b)), mul_nonneg (add_nonneg hb hc) (sq_nonneg (b-c)), mul_nonneg (add_nonneg ha hc) (sq_nonneg (a-c))]

theorem add_pow_four_le_eight_mul (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  nlinarith [sq_nonneg ((a+b)*(a-b)), sq_nonneg ((a-b)^2)]

theorem half_le_sin_pow_four_add_cos_pow_four (x : ℝ) : 1 / 2 ≤ Real.sin x ^ 4 + Real.cos x ^ 4 := by
  have h : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  have h2 : (Real.sin x ^ 2 + Real.cos x ^ 2) ^ 2 = 1 := by
    rw [h]; norm_num
  nlinarith [sq_nonneg (Real.sin x ^ 2 - Real.cos x ^ 2), h2]

theorem le_sqrt_of_nonneg_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ≤ Real.sqrt x := by
  have h : x^2 ≤ x := by nlinarith
  calc x = Real.sqrt (x^2) := (Real.sqrt_sq h0).symm
    _ ≤ Real.sqrt x := Real.sqrt_le_sqrt h

theorem sqrt_le_self_of_one_le (x : ℝ) (h : 1 ≤ x) : Real.sqrt x ≤ x := by
  rw [Real.sqrt_le_iff]
  constructor
  · linarith
  · nlinarith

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

theorem log_two_lt_one : Real.log 2 < 1 := by
  have h := Real.log_two_lt_d9
  linarith [h]

theorem one_sub_inv_pow_le_exp_neg_one (n : ℕ) (hn : 1 ≤ n) : (1 - 1 / (n : ℝ)) ^ n ≤ Real.exp (-1) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0:ℝ) < n := by linarith
  have hne : (n:ℝ) ≠ 0 := ne_of_gt hpos
  have h0 : 0 ≤ 1 - 1/(n:ℝ) := by
    have : 1/(n:ℝ) ≤ 1 := by
      rw [div_le_one hpos]; exact hn1
    linarith
  have h1 : 1 - 1/(n:ℝ) ≤ Real.exp (-(1/(n:ℝ))) := by
    have := Real.add_one_le_exp (-(1/(n:ℝ)))
    linarith
  calc (1 - 1/(n:ℝ))^n ≤ (Real.exp (-(1/(n:ℝ))))^n := pow_le_pow_left₀ h0 h1 n
    _ = Real.exp (-1) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp

theorem two_mul_exp_midpoint_le_add_exp (x y : ℝ) : 2 * Real.exp ((x + y) / 2) ≤ Real.exp x + Real.exp y := by
  have h1 : Real.exp ((x + y) / 2) = Real.exp (x / 2) * Real.exp (y / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp y = Real.exp (y / 2) * Real.exp (y / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  nlinarith [sq_nonneg (Real.exp (x / 2) - Real.exp (y / 2))]

theorem int_floor_add_le_add_floor_add_one (x y : ℝ) : ⌊x + y⌋ ≤ ⌊x⌋ + ⌊y⌋ + 1 := by
  have h1 := Int.floor_le (x+y)
  have h2 := Int.lt_floor_add_one x
  have h3 := Int.lt_floor_add_one y
  have h4 : ((⌊x+y⌋ : ℤ) : ℝ) < ((⌊x⌋ + ⌊y⌋ + 2 : ℤ) : ℝ) := by
    push_cast
    linarith
  have h5 := Int.cast_lt.mp h4
  omega

theorem nat_min_le_add_div_two_le_max (a b : ℕ) : min a b ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ max a b := by
  simp only [min_def, max_def]
  split_ifs <;> omega

theorem harmonic_le_one_add_log (n : ℕ) (hn : 1 ≤ n) : ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ≤ 1 + Real.log (n : ℝ) := by
  have h := _root_.harmonic_le_one_add_log n
  have e : ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) = (harmonic n : ℝ) := by
    first
      | (unfold harmonic; push_cast; simp [one_div])
      | simp [harmonic]
      | (simp [harmonic, one_div])
  rw [e]
  exact h

theorem two_le_one_add_inv_pow (n : ℕ) (hn : 1 ≤ n) : 2 ≤ (1 + 1 / (n : ℝ)) ^ n := by
  have h : (-2:ℝ) ≤ 1/(n:ℝ) := by
    have h0 : (0:ℝ) ≤ 1/(n:ℝ) := by positivity
    linarith
  have hb := one_add_mul_le_pow h n
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (n:ℝ) * (1/(n:ℝ)) = 1 := by field_simp
  linarith

theorem inv_two_mul_sqrt_succ_le_sqrt_succ_sub_sqrt (x : ℝ) (hx : 0 ≤ x) : 1 / (2 * Real.sqrt (x + 1)) ≤ Real.sqrt (x + 1) - Real.sqrt x := by
  have ha : Real.sqrt (x + 1) ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
  have hb : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have hpos : 0 < Real.sqrt (x + 1) := Real.sqrt_pos.mpr (by linarith)
  rw [div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg (Real.sqrt (x + 1) - Real.sqrt x)]

theorem abs_mul_sub_mul_le (a b c d : ℝ) : |a * b - c * d| ≤ |a| * |b - d| + |d| * |a - c| := by
  have h : a * b - c * d = a * (b - d) + d * (a - c) := by ring
  rw [h]
  calc |a * (b - d) + d * (a - c)| ≤ |a * (b - d)| + |d * (a - c)| := abs_add_le _ _
    _ = |a| * |b - d| + |d| * |a - c| := by rw [abs_mul, abs_mul]

theorem abs_add_le_sqrt_two_mul_sq_add_sq (a b : ℝ) : |a + b| ≤ Real.sqrt (2 * (a ^ 2 + b ^ 2)) := by
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (a - b)]

theorem add_three_le_sqrt_three_mul_sq_sum (a b c : ℝ) : a + b + c ≤ Real.sqrt (3 * (a ^ 2 + b ^ 2 + c ^ 2)) := by
  have h : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt h)

theorem nat_choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases h : k ≤ n
  · have h1 := Nat.sum_range_choose n
    rw [← h1]
    exact Finset.single_le_sum (f := fun i => n.choose i) (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  · push_neg at h
    rw [Nat.choose_eq_zero_of_lt h]
    exact Nat.zero_le _

theorem nat_mul_succ_le_two_pow_succ (n : ℕ) : n * (n + 1) ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k <;> norm_num
    · have h1 : (k+1)*(k+1+1) ≤ 2*(k*(k+1)) := by nlinarith
      calc (k+1)*(k+1+1) ≤ 2*(k*(k+1)) := h1
        _ ≤ 2*2^(k+1) := Nat.mul_le_mul_left 2 ih
        _ = 2^(k+1+1) := by ring

theorem nat_fib_sq_le_mul_fib_succ (n : ℕ) : Nat.fib n ^ 2 ≤ Nat.fib n * Nat.fib (n + 1) := by
  have h : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_mono (Nat.le_succ n)
  rw [pow_two]
  exact Nat.mul_le_mul le_rfl h

theorem nat_one_add_mul_le_one_add_pow (x n : ℕ) : 1 + n * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    calc 1 + (k+1)*x ≤ (1 + k*x) * (1+x) := by nlinarith [Nat.zero_le (k*x*x)]
      _ ≤ (1+x)^k * (1+x) := Nat.mul_le_mul_right _ ih

theorem nat_div_add_div_le_add_div (a b c : ℕ) : a / c + b / c ≤ (a + b) / c := by
  rcases Nat.eq_zero_or_pos c with rfl | h
  · simp
  · rw [Nat.le_div_iff_mul_le h, add_mul]
    exact add_le_add (Nat.div_mul_le_self a c) (Nat.div_mul_le_self b c)

theorem nat_choose_le_choose_succ (n k : ℕ) : n.choose k ≤ (n + 1).choose k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.choose_succ_succ]
    exact Nat.le_add_left _ _

theorem real_choose_le_pow_div_factorial (n k : ℕ) : ((n.choose k : ℕ) : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := by
  first
  | exact Nat.choose_le_pow_div k n
  | (rw [le_div_iff₀ (by positivity)]
     have h : k.factorial * n.choose k ≤ n ^ k := by
       rw [← Nat.descFactorial_eq_factorial_mul_choose]
       exact Nat.descFactorial_le_pow n k
     have h2 : ((k.factorial * n.choose k : ℕ) : ℝ) ≤ ((n ^ k : ℕ) : ℝ) := by exact_mod_cast h
     push_cast at h2
     linarith)

theorem one_add_add_half_sq_le_exp (x : ℝ) (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  first
  | exact Real.quadratic_le_exp_of_nonneg hx
  | (have h := Real.sum_le_exp_of_nonneg hx 3
     simp [Finset.sum_range_succ, Nat.factorial] at h
     linarith)

theorem abs_sin_le_abs_self (x : ℝ) : |Real.sin x| ≤ |x| := by
  have key : ∀ y : ℝ, 0 ≤ y → |Real.sin y| ≤ y := by
    intro y hy
    refine abs_le.mpr ⟨?_, Real.sin_le hy⟩
    by_cases h : y ≤ Real.pi
    · have := Real.sin_nonneg_of_nonneg_of_le_pi hy h
      linarith
    · have h3 := Real.pi_gt_three
      have := Real.neg_one_le_sin y
      push_neg at h
      linarith
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact key x hx
  · rw [abs_of_nonpos hx]
    have := key (-x) (by linarith)
    rwa [Real.sin_neg, abs_neg] at this

theorem one_sub_half_sq_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  first
    | exact Real.one_sub_sq_div_two_le_cos
    | exact Real.one_sub_sq_div_two_le_cos (x := x)
    | exact Real.one_sub_sq_div_two_le_cos x
    | (have h1 : Real.cos x = 1 - 2 * Real.sin (x/2) ^ 2 := by
         have h := Real.cos_two_mul (x/2)
         have h2 := Real.sin_sq_add_cos_sq (x/2)
         have h3 : 2 * (x/2) = x := by ring
         rw [h3] at h
         nlinarith
       have h4 : |Real.sin (x/2)| ≤ |x/2| := Real.abs_sin_le_abs
       have h5 : Real.sin (x/2) ^ 2 ≤ (x/2) ^ 2 := by
         have := sq_le_sq' (abs_le.mp h4).1 (abs_le.mp h4).2
         simpa using this
       nlinarith)

theorem two_div_pi_mul_le_sin (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ Real.pi / 2) : 2 / Real.pi * x ≤ Real.sin x := by
  exact Real.mul_le_sin h0 h1

theorem two_div_one_add_mul_le_inv_sq_sum (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : 1 ≤ a * b) : 2 / (1 + a * b) ≤ 1 / (1 + a ^ 2) + 1 / (1 + b ^ 2) := by
  have h1 : (1 + a ^ 2) ≠ 0 := by positivity
  have h2 : (1 + b ^ 2) ≠ 0 := by positivity
  have h3 : 0 < 1 + a * b := by positivity
  rw [div_add_div _ _ h1 h2]
  have hp1 : 0 < 1 + a ^ 2 := by positivity
  have hp2 : 0 < 1 + b ^ 2 := by positivity
  have hp : 0 < (1 + a ^ 2) * (1 + b ^ 2) := by positivity
  first
    | rw [div_le_div_iff₀ h3 hp]
    | rw [div_le_div_iff h3 hp]
  nlinarith [mul_nonneg (sub_nonneg.2 hab) (sq_nonneg (a - b))]

theorem chebyshev_two_terms (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : (a + b) * (c + d) ≤ 2 * (a * c + b * d) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)]

theorem rearrangement_two_terms (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : a * d + b * c ≤ a * c + b * d := by
  nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hcd)]

theorem sqrt_two_lt_three_halves : Real.sqrt 2 < 3 / 2 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

theorem half_lt_log_two : 1 / 2 < Real.log 2 := by
  have h := Real.log_two_gt_d9
  norm_num at h ⊢
  linarith

theorem sum_range_cast_le_half_sq (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [ih]

theorem sum_inv_sq_add_two_le_one_sub_inv (n : ℕ) : ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 2) ^ 2 ≤ 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hx : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    have h : 1/((n:ℝ)+1) - 1/((n:ℝ)+2) - 1/((n:ℝ)+2)^2 = 1/(((n:ℝ)+1)*((n:ℝ)+2)^2) := by
      field_simp
      ring
    have h2 : 0 ≤ 1/(((n:ℝ)+1)*((n:ℝ)+2)^2) := by positivity
    have h3 : (((n+1:ℕ):ℝ) + 1) = (n:ℝ) + 2 := by
      push_cast; ring
    rw [h3]
    linarith

theorem sum_sq_le_sq_sum_of_nonneg (a : ℕ → ℝ) (h : ∀ i, 0 ≤ a i) (n : ℕ) : ∑ i ∈ Finset.range n, (a i) ^ 2 ≤ (∑ i ∈ Finset.range n, a i) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hS : 0 ≤ ∑ i ∈ Finset.range n, a i := Finset.sum_nonneg (fun i _ => h i)
    nlinarith [mul_nonneg hS (h n), ih]

theorem prod_one_sub_le_exp_neg_sum (a : ℕ → ℝ) (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1) (n : ℕ) : ∏ i ∈ Finset.range n, (1 - a i) ≤ Real.exp (-∑ i ∈ Finset.range n, a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, neg_add, Real.exp_add]
    have h2 : 1 - a n ≤ Real.exp (-a n) := by
      have := Real.add_one_le_exp (-a n)
      linarith
    have h3 : 0 ≤ 1 - a n := by linarith [h1 n]
    exact mul_le_mul ih h2 h3 (Real.exp_pos _).le

theorem cyclic_four_mul_le_sum_sq (a b c d : ℝ) : a * b + b * c + c * d + d * a ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - d), sq_nonneg (d - a)]

theorem two_mul_sum_le_sum_sq_add_three (a b c : ℝ) : 2 * (a + b + c) ≤ a ^ 2 + b ^ 2 + c ^ 2 + 3 := by
  nlinarith [sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg (c - 1)]

theorem prod_sub_le_mul_of_nonneg (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b - c) * (b + c - a) * (c + a - b) ≤ a * b * c := by
  have key : ∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x →
      (x + y - z) * (y + z - x) * (z + x - y) ≤ x * y * z := by
    intro x y z hz hzy hyx
    nlinarith [mul_nonneg (sq_nonneg (x - y)) (by linarith : (0:ℝ) ≤ x + y - z),
      mul_nonneg hz (mul_nonneg (sub_nonneg.2 (le_trans hzy hyx)) (sub_nonneg.2 hzy))]
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3 <;>
    first
    | nlinarith [key a b c hc (by linarith) (by linarith)]
    | nlinarith [key a c b hb (by linarith) (by linarith)]
    | nlinarith [key b a c hc (by linarith) (by linarith)]
    | nlinarith [key b c a ha (by linarith) (by linarith)]
    | nlinarith [key c a b hb (by linarith) (by linarith)]
    | nlinarith [key c b a ha (by linarith) (by linarith)]

theorem eight_ninths_mul_le_prod_add_pairs (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 8 / 9 * ((a + b + c) * (a * b + b * c + c * a)) ≤ (a + b) * (b + c) * (c + a) := by
  nlinarith [mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (c - a)), mul_nonneg hc (sq_nonneg (a - b))]

theorem titu_three_terms (a b c x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (a + b + c) ^ 2 / (x + y + z) ≤ a ^ 2 / x + b ^ 2 / y + c ^ 2 / z := by
  have h : ∀ a b p q : ℝ, 0 < p → 0 < q → (a + b) ^ 2 / (p + q) ≤ a ^ 2 / p + b ^ 2 / q := by
    intro a b p q hp hq
    have h1 : a ^ 2 / p + b ^ 2 / q - (a + b) ^ 2 / (p + q) = (a * q - b * p) ^ 2 / (p * q * (p + q)) := by
      field_simp
      ring
    have h2 : 0 ≤ (a * q - b * p) ^ 2 / (p * q * (p + q)) := by positivity
    linarith
  have h1 := h (a + b) c (x + y) z (by positivity) hz
  have h2 := h a b x y hx hy
  have e : a + b + c = (a + b) + c := by ring
  have e2 : x + y + z = (x + y) + z := by ring
  rw [e, e2]
  linarith

theorem sq_div_one_add_sq_lt_one (x : ℝ) : x ^ 2 / (1 + x ^ 2) < 1 := by
  have h : (0:ℝ) < 1 + x ^ 2 := by positivity
  rw [div_lt_one h]
  linarith

theorem abs_add_abs_le_abs_add_add_abs_sub (a b : ℝ) : |a| + |b| ≤ |a + b| + |a - b| := by
  rcases abs_cases a with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
  rcases abs_cases b with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
  rcases abs_cases (a + b) with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
  rcases abs_cases (a - b) with ⟨h4, h4'⟩ | ⟨h4, h4'⟩ <;>
  linarith

theorem min_add_min_le_min_add (a b c d : ℝ) : min a b + min c d ≤ min (a + c) (b + d) := by
  apply le_min
  · exact add_le_add (min_le_left a b) (min_le_left c d)
  · exact add_le_add (min_le_right a b) (min_le_right c d)

theorem max_add_le_max_add_max (a b c d : ℝ) : max (a + c) (b + d) ≤ max a b + max c d := by
  apply max_le
  · exact add_le_add (le_max_left a b) (le_max_left c d)
  · exact add_le_add (le_max_right a b) (le_max_right c d)

theorem abs_max_sub_max_le_max_abs_sub (a b c d : ℝ) : |max a b - max c d| ≤ max |a - c| |b - d| := by
  have h1 : |a - c| ≤ max |a - c| |b - d| := le_max_left _ _
  have h2 : |b - d| ≤ max |a - c| |b - d| := le_max_right _ _
  obtain ⟨h1a, h1b⟩ := abs_le.mp h1
  obtain ⟨h2a, h2b⟩ := abs_le.mp h2
  set M := max |a - c| |b - d|
  have c1 := le_max_left c d
  have c2 := le_max_right c d
  have c3 := le_max_left a b
  have c4 := le_max_right a b
  rw [abs_le]
  constructor
  · have : max c d ≤ max a b + M := by
      apply max_le
      · linarith
      · linarith
    linarith
  · have : max a b ≤ max c d + M := by
      apply max_le
      · linarith
      · linarith
    linarith

theorem int_floor_add_floor_le_floor_add (x y : ℝ) : Int.floor x + Int.floor y ≤ Int.floor (x + y) := by
  rw [Int.le_floor]
  push_cast
  exact add_le_add (Int.floor_le x) (Int.floor_le y)

theorem int_ceil_add_le_ceil_add_ceil (x y : ℝ) : Int.ceil (x + y) ≤ Int.ceil x + Int.ceil y := by
  rw [Int.ceil_le]
  push_cast
  exact add_le_add (Int.le_ceil x) (Int.le_ceil y)

theorem nat_floor_add_floor_le_floor_add (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : Nat.floor x + Nat.floor y ≤ Nat.floor (x + y) := by
  apply Nat.le_floor
  push_cast
  exact add_le_add (Nat.floor_le hx) (Nat.floor_le hy)

theorem int_floor_mul_floor_le_floor_mul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : Int.floor x * Int.floor y ≤ Int.floor (x * y) := by
  apply Int.le_floor.mpr
  push_cast
  have h1 : (0:ℝ) ≤ (⌊y⌋ : ℝ) := by
    exact_mod_cast Int.floor_nonneg.mpr hy
  exact mul_le_mul (Int.floor_le x) (Int.floor_le y) h1 hx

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

theorem one_sub_mul_exp_le_one (x : ℝ) : (1 - x) * Real.exp x ≤ 1 := by
  have h := Real.add_one_le_exp (-x)
  have h2 : (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos x).le
  have h3 : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add]; simp
  linarith

theorem mul_exp_neg_le_exp_neg_one (x : ℝ) : x * Real.exp (-x) ≤ Real.exp (-1) := by
  have h := Real.add_one_le_exp (x - 1)
  have h2 : Real.exp (-1) = Real.exp (x - 1) * Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : x ≤ Real.exp (x - 1) := by linarith
  rw [h2]
  exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

theorem log_one_add_le_self (x : ℝ) (hx : -1 < x) : Real.log (1 + x) ≤ x := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + x by linarith)
  linarith

theorem lt_thirds_lt_of_lt (a b : ℝ) (h : a < b) : a < (2 * a + b) / 3 ∧ (2 * a + b) / 3 < (a + 2 * b) / 3 ∧ (a + 2 * b) / 3 < b := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem four_le_inv_add_inv_of_add_eq_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + b = 1) : 4 ≤ 1 / a + 1 / b := by
  have hb' : b = 1 - a := by linarith
  subst hb'
  rw [div_add_div _ _ ha.ne' hb.ne', le_div_iff₀ (mul_pos ha hb)]
  nlinarith [sq_nonneg (2*a-1)]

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

theorem third_le_sum_sq_of_sum_eq_one (a b c : ℝ) (h : a + b + c = 1) : 1 / 3 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  have hc : c = 1 - a - b := by linarith
  subst hc
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - (1 - a - b)), sq_nonneg (a - (1 - a - b))]

theorem three_le_sum_of_prod_eq_one (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a * b * c = 1) : 3 ≤ a + b + c := by
  have hs : 0 < a + b + c := by positivity
  have key : (a+b+c)^3 ≥ 27*(a*b*c) := by
    nlinarith [mul_nonneg ha.le (sq_nonneg (b-c)), mul_nonneg hb.le (sq_nonneg (a-c)),
      mul_nonneg hc.le (sq_nonneg (a-b)), mul_nonneg hs.le (sq_nonneg (a-b)),
      mul_nonneg hs.le (sq_nonneg (b-c)), mul_nonneg hs.le (sq_nonneg (a-c))]
  by_contra hlt
  push_neg at hlt
  have h1 : 0 < 3 - (a+b+c) := by linarith
  have h2 : 0 < 9 + 3*(a+b+c) + (a+b+c)^2 := by positivity
  have h3 := mul_pos h1 h2
  rw [h] at key
  nlinarith [h3, key]

theorem abs_cos_sub_cos_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  have h : ∀ z : ℝ, |Real.sin z| ≤ |z| := by
    have key : ∀ z : ℝ, 0 ≤ z → |Real.sin z| ≤ z := by
      intro z hz
      rw [abs_le]
      refine ⟨?_, Real.sin_le hz⟩
      by_cases hp : z ≤ Real.pi
      · have := Real.sin_nonneg_of_nonneg_of_le_pi hz hp
        linarith
      · have := Real.neg_one_le_sin z
        have := Real.pi_gt_three
        linarith
    intro z
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz]; exact key z hz
    · have := key (-z) (by linarith)
      rw [Real.sin_neg, abs_neg] at this
      rw [abs_of_nonpos hz]; exact this
  have h1 := Real.abs_sin_le_one ((x+y)/2)
  have h2 := h ((x-y)/2)
  have h3 : |(x-y)/2| = |x-y|/2 := by
    rw [abs_div]; norm_num
  rw [h3] at h2
  have h4 : |(-2:ℝ)| = 2 := by norm_num
  rw [Real.cos_sub_cos, abs_mul, abs_mul, h4]
  nlinarith [abs_nonneg (Real.sin ((x+y)/2)), abs_nonneg (Real.sin ((x-y)/2)),
    mul_nonneg (sub_nonneg.mpr h1) (abs_nonneg (Real.sin ((x-y)/2)))]

theorem abs_sqrt_sub_sqrt_le_sqrt_abs_sub (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  apply Real.abs_le_sqrt
  have hx := Real.sq_sqrt ha
  have hy := Real.sq_sqrt hb
  have hx0 := Real.sqrt_nonneg a
  have hy0 := Real.sqrt_nonneg b
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.2 h)]
    have := Real.sqrt_le_sqrt h
    nlinarith [mul_nonneg hx0 (sub_nonneg.2 this)]
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    have := Real.sqrt_le_sqrt h
    nlinarith [mul_nonneg hy0 (sub_nonneg.2 this)]

theorem nat_pow_add_pow_le_add_pow (a b n : ℕ) (hn : 1 ≤ n) : a ^ n + b ^ n ≤ (a + b) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    calc a^(n+1)+b^(n+1) ≤ (a^n+b^n)*(a+b) := by
          simp only [pow_succ]
          nlinarith [Nat.zero_le (a^n*b), Nat.zero_le (b^n*a)]
      _ ≤ (a+b)^n*(a+b) := Nat.mul_le_mul_right _ ih
      _ = (a+b)^(n+1) := (pow_succ _ _).symm

theorem sq_add_sq_sq_le_two_mul_fourth_add_fourth (a b : ℝ) : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by
  nlinarith [sq_nonneg (a^2 - b^2)]

theorem three_mul_sum_sq_mul_sq_le_sq_sum_sq (a b c : ℝ) : 3 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2) ≤ (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 := by
  nlinarith [sq_nonneg (a^2 - b^2), sq_nonneg (b^2 - c^2), sq_nonneg (c^2 - a^2)]

theorem sq_sum_pairs_sub_one_le_prod_sq_add_one (a b c : ℝ) : (a * b + b * c + c * a - 1) ^ 2 ≤ (a ^ 2 + 1) * (b ^ 2 + 1) * (c ^ 2 + 1) := by
  nlinarith [sq_nonneg (a + b + c - a * b * c)]

theorem four_mul_prod_le_sum_pow_four (a b c d : ℝ) : 4 * a * b * c * d ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 := by
  nlinarith [sq_nonneg (a^2 - b^2), sq_nonneg (c^2 - d^2), sq_nonneg (a*b - c*d)]

theorem sq_sub_le_two_mul_sq_add_sq (a b : ℝ) : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a + b)]

theorem abs_div_one_add_sq_le_half (x : ℝ) : |x / (1 + x ^ 2)| ≤ 1 / 2 := by
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 1 + x^2), div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

theorem min_le_harmonic_mean_le_max (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : min a b ≤ 2 * a * b / (a + b) ∧ 2 * a * b / (a + b) ≤ max a b := by
  have hab : 0 < a + b := by linarith
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor
    · rw [le_div_iff₀ hab]
      nlinarith [mul_pos ha hb, mul_le_mul_of_nonneg_left h ha.le]
    · rw [div_le_iff₀ hab]
      nlinarith [mul_pos ha hb, mul_le_mul_of_nonneg_left h hb.le]
  · rw [min_eq_right h, max_eq_left h]
    constructor
    · rw [le_div_iff₀ hab]
      nlinarith [mul_pos ha hb, mul_le_mul_of_nonneg_left h hb.le]
    · rw [div_le_iff₀ hab]
      nlinarith [mul_pos ha hb, mul_le_mul_of_nonneg_left h ha.le]

theorem sqrt_sq_add_one_between (x : ℝ) (hx : 0 ≤ x) : x ≤ Real.sqrt (x ^ 2 + 1) ∧ Real.sqrt (x ^ 2 + 1) ≤ x + 1 := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    nlinarith
  · apply Real.sqrt_le_iff.mpr
    constructor
    · linarith
    · nlinarith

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

theorem exp_le_one_add_two_mul (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp x ≤ 1 + 2 * x := by
  have h := Real.exp_bound_div_one_sub_of_interval h0 (by linarith)
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg h0 (by linarith : (0:ℝ) ≤ 1 - 2*x)]

theorem log_lt_sqrt (x : ℝ) (hx : 0 < x) : Real.log x < Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx.le
  have h2 : Real.log (Real.sqrt x / 2) ≤ Real.sqrt x / 2 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h3 : Real.log (Real.sqrt x / 2) = Real.log (Real.sqrt x) - Real.log 2 :=
    Real.log_div hs.ne' two_ne_zero
  have h4 := Real.log_two_lt_d9
  norm_num at h4
  linarith

theorem pow_midpoint_le_midpoint_pow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : ((a + b) / 2) ^ n ≤ (a ^ n + b ^ n) / 2 := by
  have h := (convexOn_pow n).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1/2:ℝ) + 1/2 = 1 by norm_num)
  have h2 : ((1/2:ℝ)*a + (1/2)*b)^n ≤ (1/2)*a^n + (1/2)*b^n := h
  have e1 : (1/2:ℝ)*a + 1/2*b = (a+b)/2 := by ring
  rw [e1] at h2
  linarith

theorem sum_range_cast_sq_le_cube_div_three (n : ℕ) : ∑ i ∈ Finset.range n, ((i : ℝ)) ^ 2 ≤ (n : ℝ) ^ 3 / 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [ih, (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem sum_pow_le_card_of_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ (n : ℝ) := by
  calc ∑ i ∈ Finset.range n, x ^ i ≤ ∑ i ∈ Finset.range n, (1:ℝ) := Finset.sum_le_sum (fun i _ => pow_le_one₀ h0 h1)
    _ = n := by simp

theorem nat_sum_pow_le_pow_succ (n k : ℕ) : ∑ i ∈ Finset.range n, i ^ k ≤ n ^ (k + 1) := by
  have h := Finset.sum_le_card_nsmul (Finset.range n) (fun i => i ^ k) (n ^ k) (by
    intro i hi
    exact Nat.pow_le_pow_left (Finset.mem_range.mp hi).le k)
  simp only [Finset.card_range, smul_eq_mul] at h
  calc _ ≤ n * n ^ k := h
    _ = n ^ (k+1) := by rw [pow_succ, mul_comm]

theorem nat_sum_fib_lt_fib_succ (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib i < Nat.fib (n + 1) := by
  have h : ∀ n, ∑ i ∈ Finset.range n, Nat.fib i + 1 = Nat.fib (n+1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have h2 : Nat.fib (k+1+1) = Nat.fib k + Nat.fib (k+1) := Nat.fib_add_two
      rw [Finset.sum_range_succ]
      omega
  have := h n
  omega

theorem nat_fib_le_factorial (n : ℕ) : Nat.fib n ≤ n.factorial := by
  have h : ∀ n : ℕ, Nat.fib n ≤ n.factorial ∧ Nat.fib (n+1) ≤ (n+1).factorial := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      show Nat.fib (k+2) ≤ (k+2).factorial
      have hf : Nat.fib (k+2) = Nat.fib k + Nat.fib (k+1) := Nat.fib_add_two
      have e1 : (k+2).factorial = (k+2) * (k+1).factorial := Nat.factorial_succ (k+1)
      have e2 : (k+1).factorial = (k+1) * k.factorial := Nat.factorial_succ k
      have h1 := ih.1
      have h2 := ih.2
      rw [hf, e1]
      rw [e2] at h2 ⊢
      nlinarith [Nat.zero_le (k * (k+2) * k.factorial)]
  exact (h n).1

theorem nat_mul_two_pow_le_four_pow (n : ℕ) : n * 2 ^ n ≤ 4 ^ n := by
  have h : n ≤ 2 ^ n := by
    first
      | exact (Nat.lt_two_pow_self).le
      | exact (Nat.lt_two_pow n).le
      | exact (Nat.lt_pow_self (by norm_num)).le
  have h4 : (4:ℕ) ^ n = 2 ^ n * 2 ^ n := by
    have : (4:ℕ) = 2 * 2 := by norm_num
    rw [this, mul_pow]
  rw [h4]
  exact Nat.mul_le_mul_right _ h

theorem nat_half_sq_le_sq_div_four (n : ℕ) : (n / 2) ^ 2 ≤ n ^ 2 / 4 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h : 2 * (n / 2) ≤ n := by omega
  have h2 := Nat.pow_le_pow_left h 2
  nlinarith [h2]

theorem nat_sub_le_sq_sub_sq (a b : ℕ) : a - b ≤ a ^ 2 - b ^ 2 := by
  by_cases h : a ≤ b
  · rw [Nat.sub_eq_zero_of_le h]
    exact Nat.zero_le _
  · obtain ⟨c, rfl⟩ : ∃ c, a = b + c := ⟨a - b, by omega⟩
    have h2 : (b + c) ^ 2 = b ^ 2 + (2 * b * c + c ^ 2) := by ring
    rw [h2, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    rcases c with _ | c
    · simp
    · nlinarith [Nat.zero_le (b * c), Nat.zero_le (c * c), Nat.zero_le b]

theorem succ_pow_le_three_mul_pow (n : ℕ) (hn : 1 ≤ n) : ((n : ℝ) + 1) ^ n ≤ 3 * (n : ℝ) ^ n := by
  have hpos : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : (1:ℝ) + 1/(n:ℝ) ≤ Real.exp (1/(n:ℝ)) := by
    have := Real.add_one_le_exp (1/(n:ℝ))
    linarith
  have h2 : ((n:ℝ)+1) = (1+1/(n:ℝ)) * n := by
    field_simp
  have h3 : (1+1/(n:ℝ))^n ≤ Real.exp 1 := by
    calc (1+1/(n:ℝ))^n ≤ (Real.exp (1/(n:ℝ)))^n := pow_le_pow_left₀ (by positivity) h1 n
      _ = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp
  have h4 := Real.exp_one_lt_d9
  have h5 : (0:ℝ) < (n:ℝ)^n := pow_pos hpos n
  rw [h2, mul_pow]
  calc (1+1/(n:ℝ))^n * (n:ℝ)^n ≤ Real.exp 1 * (n:ℝ)^n :=
        mul_le_mul_of_nonneg_right h3 h5.le
    _ ≤ 3 * (n:ℝ)^n := by nlinarith

theorem int_floor_two_mul_bounds (x : ℝ) : 2 * ⌊x⌋ ≤ ⌊2 * x⌋ ∧ ⌊2 * x⌋ ≤ 2 * ⌊x⌋ + 1 := by
  constructor
  · rw [Int.le_floor]
    push_cast
    have := Int.floor_le x
    linarith
  · have h : ⌊2 * x⌋ < 2 * ⌊x⌋ + 2 := by
      rw [Int.floor_lt]
      push_cast
      have := Int.lt_floor_add_one x
      linarith
    omega

theorem abs_sin_two_mul_le (x : ℝ) : |Real.sin (2 * x)| ≤ 2 * |Real.sin x| := by
  have h : |(2:ℝ)| = 2 := abs_two
  rw [Real.sin_two_mul, abs_mul, abs_mul, h]
  have ha : 0 ≤ |Real.sin x| := abs_nonneg _
  have hc : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
  nlinarith [mul_le_mul_of_nonneg_left hc ha]

theorem one_sub_sq_le_cos_sq (x : ℝ) : 1 - x ^ 2 ≤ Real.cos x ^ 2 := by
  have key : ∀ t : ℝ, 0 ≤ t → Real.sin t ^ 2 ≤ t ^ 2 := by
    intro t ht
    have h1 := Real.sin_le ht
    by_cases hp : t ≤ Real.pi
    · have h2 := Real.sin_nonneg_of_nonneg_of_le_pi ht hp
      nlinarith
    · push_neg at hp
      nlinarith [Real.sin_sq_le_one t, Real.pi_gt_three]
  have h : Real.sin x ^ 2 ≤ x ^ 2 := by
    rcases le_total 0 x with hx | hx
    · exact key x hx
    · have := key (-x) (by linarith)
      rw [Real.sin_neg] at this
      nlinarith
  nlinarith [Real.sin_sq_add_cos_sq x, h]

theorem abs_sin_mul_cos_le_half (x : ℝ) : |Real.sin x * Real.cos x| ≤ 1 / 2 := by
  have h := Real.sin_sq_add_cos_sq x
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (Real.sin x + Real.cos x)]
  · nlinarith [sq_nonneg (Real.sin x - Real.cos x)]

theorem sin_pow_four_add_cos_pow_four_le_one (x : ℝ) : Real.sin x ^ 4 + Real.cos x ^ 4 ≤ 1 := by
  have h : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  have h2 : (Real.sin x ^ 2 + Real.cos x ^ 2) ^ 2 = 1 := by rw [h]; norm_num
  nlinarith [sq_nonneg (Real.sin x * Real.cos x)]

theorem nat_choose_le_factorial (n k : ℕ) : n.choose k ≤ n.factorial := by
  by_cases h : k ≤ n
  · have h0 := Nat.choose_mul_factorial_mul_factorial h
    have h1 : 0 < k.factorial := Nat.factorial_pos k
    have h2 : 0 < (n-k).factorial := Nat.factorial_pos _
    have e1 : n.choose k ≤ n.choose k * k.factorial := Nat.le_mul_of_pos_right _ h1
    have e2 : n.choose k * k.factorial ≤ n.choose k * k.factorial * (n-k).factorial :=
      Nat.le_mul_of_pos_right _ h2
    rw [h0] at e2
    exact e1.trans e2
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp h)]
    exact Nat.zero_le _

theorem nat_two_pow_add_two_pow_le (a b : ℕ) : 2 ^ a + 2 ^ b ≤ 2 ^ (a + b) + 1 := by
  have hx : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hy : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  rw [pow_add]
  generalize 2 ^ a = x at *
  generalize 2 ^ b = y at *
  nlinarith [hx, hy]

theorem nat_sum_sq_le_sq_sum (a : ℕ → ℕ) (n : ℕ) : ∑ i ∈ Finset.range n, (a i) ^ 2 ≤ (∑ i ∈ Finset.range n, a i) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    set S := ∑ i ∈ Finset.range n, a i with hS
    have h2 : (S + a n) ^ 2 = S ^ 2 + 2 * S * a n + (a n) ^ 2 := by ring
    rw [h2]
    have := Nat.zero_le (2 * S * a n)
    omega

theorem exp_neg_le_one_sub_half (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp (-x) ≤ 1 - x / 2 := by
  have hq := Real.quadratic_le_exp_of_nonneg h0
  have hp := Real.exp_pos x
  have hm : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add]; simp
  have key : Real.exp (-x) * Real.exp x ≤ (1 - x/2) * Real.exp x := by
    rw [hm]
    have h2 : 0 ≤ 1 - x/2 := by linarith
    have h4 : 0 ≤ x * ((1 - x) * (1 + x)) :=
      mul_nonneg h0 (mul_nonneg (by linarith) (by linarith))
    have h3 : 1 ≤ (1 - x/2) * (1 + x + x^2/2) := by
      nlinarith [h4]
    calc (1:ℝ) ≤ (1 - x/2) * (1 + x + x^2/2) := h3
      _ ≤ (1 - x/2) * Real.exp x := mul_le_mul_of_nonneg_left hq h2
  exact le_of_mul_le_mul_right key hp

theorem half_mul_le_log_one_add (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x / 2 ≤ Real.log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hpos
  have hy : (1 + x)⁻¹ * (1 + x) = 1 := inv_mul_cancel₀ hpos.ne'
  have hy0 : 0 < (1 + x)⁻¹ := inv_pos.mpr hpos
  have key : (1 + x)⁻¹ ≤ 1 - x / 2 := by
    by_contra hc
    push_neg at hc
    have h2 : 0 < ((1 + x)⁻¹ - (1 - x / 2)) * (1 + x) := mul_pos (by linarith) hpos
    have h3 : 0 ≤ x * (1 - x) := mul_nonneg h0 (by linarith)
    nlinarith
  linarith

theorem log_add_log_le_add_sub_two (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : Real.log a + Real.log b ≤ a + b - 2 := by
  have h1 := Real.log_le_sub_one_of_pos ha
  have h2 := Real.log_le_sub_one_of_pos hb
  linarith

theorem mul_div_add_le_quarter_add (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a * b / (a + b) ≤ (a + b) / 4 := by
  have hpos : 0 < a + b := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith [sq_nonneg (a - b)]

theorem nine_le_sum_mul_sum_inv (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 9 ≤ (a + b + c) * (1 / a + 1 / b + 1 / c) := by
  have h : (a+b+c)*(1/a+1/b+1/c) = (a+b+c)*(b*c+a*c+a*b)/(a*b*c) := by
    field_simp <;> ring
  rw [h, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg ha.le (sq_nonneg (b-c)), mul_nonneg hb.le (sq_nonneg (a-c)), mul_nonneg hc.le (sq_nonneg (a-b))]

theorem mul_le_one_and_add_le_two_of_sq_add_sq_eq_two (x y : ℝ) (h : x ^ 2 + y ^ 2 = 2) : x * y ≤ 1 ∧ x + y ≤ 2 := by
  constructor
  · nlinarith [sq_nonneg (x - y)]
  · nlinarith [sq_nonneg (x - y), sq_nonneg (x + y - 2)]

theorem prod_le_one_twenty_seventh_of_sum_eq_one (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) : a * b * c ≤ 1 / 27 := by
  have hc' : c = 1 - a - b := by linarith
  subst hc'
  nlinarith [mul_nonneg ha (sq_nonneg (b - (1 - a - b))), mul_nonneg hb (sq_nonneg ((1 - a - b) - a)), mul_nonneg hc (sq_nonneg (a - b)),
    mul_nonneg ha (sq_nonneg (a - b)), mul_nonneg ha (sq_nonneg ((1 - a - b) - a)),
    mul_nonneg hb (sq_nonneg (a - b)), mul_nonneg hb (sq_nonneg (b - (1 - a - b))),
    mul_nonneg hc (sq_nonneg (b - (1 - a - b))), mul_nonneg hc (sq_nonneg ((1 - a - b) - a))]

theorem three_le_sum_of_sum_mul_eq_three (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a * b + b * c + c * a = 3) : 3 ≤ a + b + c := by
  by_contra hlt
  push_neg at hlt
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a), mul_pos (sub_pos.2 hlt) (show 0 < 3 + (a+b+c) by linarith)]

theorem mul_le_eighth_of_add_two_mul_eq_one (x y : ℝ) (h : x + 2 * y = 1) : x * y ≤ 1 / 8 := by
  have hx : x = 1 - 2 * y := by linarith
  subst hx
  nlinarith [sq_nonneg (y - 1/4)]

theorem abs_add_le_one_add_mul_of_abs_le_one (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a + b| ≤ 1 + a * b := by
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  apply abs_le.mpr
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha2) (sub_nonneg.mpr hb2)]

theorem abs_sq_sub_sq_le (a b : ℝ) : |a ^ 2 - b ^ 2| ≤ |a - b| * (|a| + |b|) := by
  have h : a^2 - b^2 = (a - b) * (a + b) := by ring
  rw [h, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_add_le a b) (abs_nonneg _)

theorem sqrt_three_bounds : 3 / 2 < Real.sqrt 3 ∧ Real.sqrt 3 < 7 / 4 := by
  have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have h1 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · by_contra h
    push_neg at h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg h0 (by norm_num : (0:ℝ) ≤ 3/2))]
  · by_contra h
    push_neg at h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg h0 (by norm_num : (0:ℝ) ≤ 7/4))]

theorem one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h := Real.exp_one_lt_d9
  exact lt_trans h (by norm_num)

theorem half_add_le_sq_add_sq_div_add (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : (a + b) / 2 ≤ (a ^ 2 + b ^ 2) / (a + b) := by
  have h : 0 < a + b := by linarith
  rw [le_div_iff₀ h]
  nlinarith [sq_nonneg (a - b)]

theorem add_inv_le_div_sq_add_div_sq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 1 / a + 1 / b ≤ a / b ^ 2 + b / a ^ 2 := by
  have h : a / b ^ 2 + b / a ^ 2 - (1 / a + 1 / b) = (a + b) * (a - b) ^ 2 / (a ^ 2 * b ^ 2) := by
    field_simp
    ring
  have h2 : 0 ≤ (a + b) * (a - b) ^ 2 / (a ^ 2 * b ^ 2) := by positivity
  linarith

theorem sqrt_sq_add_sq_le_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a ^ 2 + b ^ 2) ≤ a + b := by
  rw [Real.sqrt_le_iff]
  constructor
  · linarith
  · nlinarith [mul_nonneg ha hb]

theorem abs_max_le_max_abs (a b : ℝ) : |max a b| ≤ max |a| |b| := by
  rcases max_choice a b with h | h
  · rw [h]; exact le_max_left _ _
  · rw [h]; exact le_max_right _ _

theorem min_mul_min_le_min_mul (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) : min a b * min c d ≤ min (a * c) (b * d) := by
  apply le_min
  · exact mul_le_mul (min_le_left a b) (min_le_left c d) (le_min hc hd) ha
  · exact mul_le_mul (min_le_right a b) (min_le_right c d) (le_min hc hd) hb

theorem nat_two_mul_le_two_pow (n : ℕ) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have h2 : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      rw [pow_succ]
      omega

theorem sin_sq_le_two_mul_one_sub_cos (x : ℝ) : Real.sin x ^ 2 ≤ 2 * (1 - Real.cos x) := by
  nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (1 - Real.cos x)]

theorem abs_abs_sub_abs_le_abs_add (a b : ℝ) : |(|a| - |b|)| ≤ |a + b| := by
  have h := abs_abs_sub_abs_le_abs_sub a (-b)
  rwa [abs_neg, sub_neg_eq_add] at h

theorem add_sq_le_mul_add_inv_mul (a b t : ℝ) (ht : 0 < t) : (a + b) ^ 2 ≤ (1 + t) * a ^ 2 + (1 + 1 / t) * b ^ 2 := by
  have h : (1 + t) * a ^ 2 + (1 + 1 / t) * b ^ 2 - (a + b) ^ 2 = (t * a - b) ^ 2 / t := by
    field_simp
    ring
  have h2 : 0 ≤ (t * a - b) ^ 2 / t := by positivity
  linarith

theorem sq_sum_four_le (a b c d : ℝ) : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

theorem cube_add_le_four_mul_cube_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

theorem two_div_mul_le_inv_sq_add_inv_sq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 / (a * b) ≤ 1 / a ^ 2 + 1 / b ^ 2 := by
  have h1 : 2 / (a * b) = 2 * (1 / a) * (1 / b) := by
    field_simp
  have h2 : 1 / a ^ 2 = (1 / a) ^ 2 := by
    field_simp
  have h3 : 1 / b ^ 2 = (1 / b) ^ 2 := by
    field_simp
  rw [h1, h2, h3]
  nlinarith [sq_nonneg (1 / a - 1 / b)]

theorem le_exp_sub_one (x : ℝ) : x ≤ Real.exp (x - 1) := by
  have h := Real.add_one_le_exp (x - 1)
  linarith

theorem log_div_le_inv_exp_one (x : ℝ) (hx : 0 < x) : Real.log x / x ≤ 1 / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx (Real.exp_pos 1))
  rw [Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  have h2 : Real.log x ≤ x / Real.exp 1 := by linarith
  rw [div_le_iff₀ hx]
  calc Real.log x ≤ x / Real.exp 1 := h2
    _ = 1 / Real.exp 1 * x := by ring

theorem sq_mul_sq_le_half_fourth_add (a b : ℝ) : a ^ 2 * b ^ 2 ≤ (a ^ 4 + b ^ 4) / 2 := by
  nlinarith [sq_nonneg (a^2 - b^2)]

theorem quarter_le_sum_sq_four_of_sum_eq_one (a b c d : ℝ) (h : a + b + c + d = 1) : 1 / 4 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  nlinarith [sq_nonneg (a - 1/4), sq_nonneg (b - 1/4), sq_nonneg (c - 1/4), sq_nonneg (d - 1/4)]

theorem sum_mul_le_three_of_sum_eq_three (a b c : ℝ) (h : a + b + c = 3) : a * b + b * c + c * a ≤ 3 := by
  have hc : c = 3 - a - b := by linarith
  subst hc
  nlinarith [sq_nonneg (a-1), sq_nonneg (b-1), sq_nonneg (a+b-2)]

theorem nat_sum_succ_le_sq (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) ≤ n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem one_sub_inv_succ_le_sum_inv_sq (n : ℕ) : 1 - 1 / ((n : ℝ) + 1) ≤ ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have hx : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    have key : 1/((n:ℝ)+1) - 1/((n:ℝ)+1+1) ≤ 1/((n:ℝ)+1)^2 := by
      have h1 : 1/((n:ℝ)+1) - 1/((n:ℝ)+1+1) = 1/(((n:ℝ)+1)*((n:ℝ)+1+1)) := by
        field_simp
        ring
      rw [h1]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    linarith

theorem cube_div_three_sub_sq_div_two_le_sum_sq (n : ℕ) : (n : ℝ) ^ 3 / 3 - (n : ℝ) ^ 2 / 2 ≤ ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, (i:ℝ)^2 = (m:ℝ)*((m:ℝ)-1)*(2*(m:ℝ)-1)/6 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [h n]
  have hn : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  nlinarith [hn]

theorem int_floor_sub_bounds (x y : ℝ) : ⌊x⌋ - ⌊y⌋ - 1 ≤ ⌊x - y⌋ ∧ ⌊x - y⌋ ≤ ⌊x⌋ - ⌊y⌋ := by
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  have h3 := Int.floor_le y
  have h4 := Int.lt_floor_add_one y
  constructor
  · rw [Int.le_floor]
    push_cast
    linarith
  · have : ⌊x - y⌋ < ⌊x⌋ - ⌊y⌋ + 1 := by
      rw [Int.floor_lt]
      push_cast
      linarith
    omega

theorem abs_min_sub_min_le_max_abs_sub (a b c d : ℝ) : |min a b - min c d| ≤ max |a - c| |b - d| := by
  have h1 : |a - c| ≤ max |a - c| |b - d| := le_max_left _ _
  have h2 : |b - d| ≤ max |a - c| |b - d| := le_max_right _ _
  obtain ⟨h1a, h1b⟩ := abs_le.mp h1
  obtain ⟨h2a, h2b⟩ := abs_le.mp h2
  have m1 : min a b ≤ a := min_le_left _ _
  have m2 : min a b ≤ b := min_le_right _ _
  have m3 : min c d ≤ c := min_le_left _ _
  have m4 : min c d ≤ d := min_le_right _ _
  rw [abs_le]
  constructor
  · rcases le_total a b with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      linarith
  · rcases le_total c d with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      linarith

theorem min_sq_le_mul_le_max_sq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : min a b ^ 2 ≤ a * b ∧ a * b ≤ max a b ^ 2 := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor
    · nlinarith [mul_nonneg ha (sub_nonneg.2 h)]
    · nlinarith [mul_nonneg hb (sub_nonneg.2 h)]
  · rw [min_eq_right h, max_eq_left h]
    constructor
    · nlinarith [mul_nonneg hb (sub_nonneg.2 h)]
    · nlinarith [mul_nonneg ha (sub_nonneg.2 h)]

theorem one_le_abs_sin_add_abs_cos (x : ℝ) : 1 ≤ |Real.sin x| + |Real.cos x| := by
  have ha : 0 ≤ |Real.sin x| := abs_nonneg _
  have hb : 0 ≤ |Real.cos x| := abs_nonneg _
  have h1 : |Real.sin x|^2 + |Real.cos x|^2 = 1 := by
    rw [sq_abs, sq_abs]
    exact Real.sin_sq_add_cos_sq x
  by_contra h
  push_neg at h
  have h2 : 0 < 1 - (|Real.sin x| + |Real.cos x|) := by linarith
  have h3 : 0 < 1 + (|Real.sin x| + |Real.cos x|) := by linarith
  nlinarith [mul_pos h2 h3, mul_nonneg ha hb]

theorem abs_sin_add_abs_cos_le_sqrt_two (x : ℝ) : |Real.sin x| + |Real.cos x| ≤ Real.sqrt 2 := by
  have h1 : |Real.sin x| ^ 2 = Real.sin x ^ 2 := sq_abs _
  have h2 : |Real.cos x| ^ 2 = Real.cos x ^ 2 := sq_abs _
  have h3 := Real.sin_sq_add_cos_sq x
  have h : (|Real.sin x| + |Real.cos x|) ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (|Real.sin x| - |Real.cos x|)]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt h)

theorem sqrt_add_sqrt_add_sqrt_le (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : Real.sqrt a + Real.sqrt b + Real.sqrt c ≤ Real.sqrt (3 * (a + b + c)) := by
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  have h3 := Real.sq_sqrt hc
  have key : (Real.sqrt a + Real.sqrt b + Real.sqrt c)^2 ≤ 3 * (a + b + c) := by
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b), sq_nonneg (Real.sqrt b - Real.sqrt c), sq_nonneg (Real.sqrt a - Real.sqrt c)]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt key)

theorem two_sqrt_le_div_add_self (x t : ℝ) (hx : 0 ≤ x) (ht : 0 < t) : 2 * Real.sqrt x ≤ x / t + t := by
  have hs : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx
  have h : x / t + t = (x + t * t) / t := by
    field_simp
  rw [h, le_div_iff₀ ht]
  nlinarith [sq_nonneg (Real.sqrt x - t), hs]

theorem sqrt_sq_add_sq_le_abs_add_abs (a b : ℝ) : Real.sqrt (a ^ 2 + b ^ 2) ≤ |a| + |b| := by
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith [abs_nonneg a, abs_nonneg b, sq_abs a, sq_abs b, mul_nonneg (abs_nonneg a) (abs_nonneg b)]

theorem inv_one_add_le_one_sub_add_sq (x : ℝ) (hx : 0 ≤ x) : 1 / (1 + x) ≤ 1 - x + x ^ 2 := by
  have h : 0 < 1 + x := by linarith
  rw [div_le_iff₀ h]
  nlinarith [pow_nonneg hx 3]

theorem four_div_sq_add_le_inv_mul (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 / (a + b) ^ 2 ≤ 1 / (a * b) := by
  have h1 : 0 < (a+b)^2 := by positivity
  have h2 : 0 < a*b := by positivity
  rw [div_le_iff₀ h1]
  have : 1/(a*b) * (a+b)^2 = (a+b)^2/(a*b) := by ring
  rw [this, le_div_iff₀ h2]
  nlinarith [sq_nonneg (a-b)]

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

theorem abs_sub_le_abs_sub_add_abs_sub_add_abs_sub (a b c d : ℝ) : |a - b| ≤ |a - c| + |c - d| + |d - b| := by
  have h1 := abs_sub_le a c d
  have h2 := abs_sub_le a d b
  linarith

theorem abs_sub_le_one_sub_mul_of_abs_le_one (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a - b| ≤ 1 - a * b := by
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 + a) (by linarith : (0:ℝ) ≤ 1 - b)]
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - a) (by linarith : (0:ℝ) ≤ 1 + b)]

theorem two_mul_lt_sq_add_sq_of_ne (a b : ℝ) (h : a ≠ b) : 2 * a * b < a ^ 2 + b ^ 2 := by
  have hne : a - b ≠ 0 := sub_ne_zero.mpr h
  have h2 : 0 < (a - b) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
  nlinarith [h2]

theorem two_lt_add_inv_of_ne_one (a : ℝ) (ha : 0 < a) (h : a ≠ 1) : 2 < a + 1 / a := by
  have hne : a - 1 ≠ 0 := sub_ne_zero.mpr h
  have h1 : 0 < (a - 1) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
  have key : a + 1 / a - 2 = (a - 1) ^ 2 / a := by
    first
      | (field_simp; ring)
      | field_simp
  have h2 : 0 < (a - 1) ^ 2 / a := div_pos h1 ha
  linarith

theorem two_mul_cube_le_fourth_add_sq (x : ℝ) : 2 * x ^ 3 ≤ x ^ 4 + x ^ 2 := by
  nlinarith [sq_nonneg (x^2 - x)]

theorem four_mul_le_pow_four_add_three (x : ℝ) : 4 * x ≤ x ^ 4 + 3 := by
  nlinarith [mul_nonneg (sq_nonneg (x-1)) (add_nonneg (sq_nonneg (x+1)) (by norm_num : (0:ℝ) ≤ 2))]

theorem sq_mul_add_one_le_sq_add_one_mul (a b : ℝ) : (a * b + 1) ^ 2 ≤ (a ^ 2 + 1) * (b ^ 2 + 1) := by
  nlinarith [sq_nonneg (a - b)]

theorem sum_pairs_four_le_three_halves_sum_sq (a b c d : ℝ) : a * b + a * c + a * d + b * c + b * d + c * d ≤ 3 / 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

theorem nine_mul_prod_le_sum_mul_sum_sq (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 9 * (a * b * c) ≤ (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [mul_nonneg hb (sq_nonneg (a-c)), mul_nonneg ha (sq_nonneg (b-c)), mul_nonneg hc (sq_nonneg (a-b)), mul_nonneg ha (sq_nonneg (a-b)), mul_nonneg hb (sq_nonneg (a-b)), mul_nonneg ha (sq_nonneg (b-c)), mul_nonneg hb (sq_nonneg (b-c)), mul_nonneg hc (sq_nonneg (b-c)), mul_nonneg ha (sq_nonneg (c-a)), mul_nonneg hb (sq_nonneg (c-a)), mul_nonneg hc (sq_nonneg (c-a)), mul_nonneg hc (sq_nonneg (a-b))]

theorem sum_le_sq_div_add_sq_div_add_sq_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a + b + c ≤ a ^ 2 / b + b ^ 2 / c + c ^ 2 / a := by
  have h1 : 2*a - b ≤ a^2/b := by
    rw [le_div_iff₀ hb]; nlinarith [sq_nonneg (a-b)]
  have h2 : 2*b - c ≤ b^2/c := by
    rw [le_div_iff₀ hc]; nlinarith [sq_nonneg (b-c)]
  have h3 : 2*c - a ≤ c^2/a := by
    rw [le_div_iff₀ ha]; nlinarith [sq_nonneg (c-a)]
  linarith

theorem one_add_add_sq_add_cube_le_exp (x : ℝ) (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  have e : ∑ i ∈ Finset.range 4, x ^ i / (i.factorial : ℝ) = 1 + x + x^2/2 + x^3/6 := by
    simp [Finset.sum_range_succ, Nat.factorial] <;> ring
  linarith [h, e]

theorem log_two_bounds : 69 / 100 < Real.log 2 ∧ Real.log 2 < 7 / 10 := by
  constructor
  · have := Real.log_two_gt_d9
    linarith
  · have := Real.log_two_lt_d9
    linarith

theorem exp_one_bounds : 2 < Real.exp 1 ∧ Real.exp 1 < 3 := by
  constructor
  · have h := Real.exp_one_gt_d9
    linarith
  · have h := Real.exp_one_lt_d9
    linarith

theorem abs_le_half_sq_add_one (x : ℝ) : |x| ≤ (x ^ 2 + 1) / 2 := by
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

theorem self_le_sq_add_quarter (x : ℝ) : x ≤ x ^ 2 + 1 / 4 := by
  nlinarith [sq_nonneg (x - 1/2)]

theorem sq_le_abs_of_abs_le_one (x : ℝ) (hx : |x| ≤ 1) : x ^ 2 ≤ |x| := by
  have h := mul_nonneg (abs_nonneg x) (sub_nonneg.mpr hx)
  have h2 := sq_abs x
  nlinarith [h, h2]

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

theorem nat_gcd_sq_le_mul (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : Nat.gcd a b ^ 2 ≤ a * b := by
  rw [pow_two]
  exact Nat.mul_le_mul (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b))

theorem nat_add_le_mul_add_one (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ a * b + 1 := by
  obtain ⟨x, rfl⟩ : ∃ x, a = x + 1 := ⟨a - 1, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = y + 1 := ⟨b - 1, by omega⟩
  nlinarith [Nat.zero_le (x*y)]

theorem nat_two_pow_lt_factorial (n : ℕ) (h : 4 ≤ n) : 2 ^ n < n.factorial := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ, Nat.factorial_succ]
    have h2 : 2 * n.factorial ≤ (n+1) * n.factorial :=
      Nat.mul_le_mul_right (n.factorial) (by omega)
    nlinarith

theorem nat_three_pow_le_factorial (n : ℕ) (h : 7 ≤ n) : 3 ^ n ≤ n.factorial := by
  induction n, h using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ n hn ih =>
    rw [pow_succ, Nat.factorial_succ]
    calc 3 ^ n * 3 ≤ n.factorial * 3 := Nat.mul_le_mul_right 3 ih
      _ ≤ n.factorial * (n + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (n + 1) * n.factorial := by ring

theorem sum_le_sqrt_card_mul_sum_sq (a : ℕ → ℝ) (n : ℕ) : ∑ i ∈ Finset.range n, a i ≤ Real.sqrt ((n : ℝ) * ∑ i ∈ Finset.range n, (a i) ^ 2) := by
  have h : (∑ i ∈ Finset.range n, a i)^2 ≤ (n:ℝ) * ∑ i ∈ Finset.range n, a i ^ 2 := by
    first
      | (have := sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := a)
         simpa using this)
      | (have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1:ℝ)) a
         simpa [mul_comm] using this)
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt h)

theorem nat_fib_add_two_le_two_mul_fib_succ (n : ℕ) : Nat.fib (n + 2) ≤ 2 * Nat.fib (n + 1) := by
  rw [Nat.fib_add_two]
  have h : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_mono (Nat.le_succ n)
  omega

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

theorem abs_cos_sub_one_le_half_sq (x : ℝ) : |Real.cos x - 1| ≤ x ^ 2 / 2 := by
  have h1 : Real.cos x ≤ 1 := Real.cos_le_one x
  have h2 : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos (x := x)
  rw [abs_of_nonpos (by linarith)]
  linarith

theorem max_le_sqrt_sq_add_sq (a b : ℝ) : max a b ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  apply max_le
  · exact le_trans (le_abs_self a) (Real.abs_le_sqrt (by nlinarith [sq_nonneg b]))
  · exact le_trans (le_abs_self b) (Real.abs_le_sqrt (by nlinarith [sq_nonneg a]))

end Inequalities
