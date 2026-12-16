import Mathlib

namespace Inequalities

theorem two_mul_le_sq_add_sq (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem sqrt_mul_le_half_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a * b) ≤ (a + b) / 2 := by
  rw [Real.sqrt_le_iff]
  constructor
  · linarith
  · nlinarith [sq_nonneg (a - b)]

theorem abs_mul_le_half_sq_add_sq (a b : ℝ) : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (a + b)]
  · nlinarith [sq_nonneg (a - b)]

theorem cauchy_schwarz_two_pairs (a b c d : ℝ) : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a * d - b * c)]

theorem mul_sum_le_sq_sum_three (a b c : ℝ) : a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem sq_sum_three_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

theorem nesbitt_inequality (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 / 2 ≤ a / (b + c) + b / (c + a) + c / (a + b) := by
  have h1 : 0 < b + c := by linarith
  have h2 : 0 < c + a := by linarith
  have h3 : 0 < a + b := by linarith
  have key : a / (b + c) + b / (c + a) + c / (a + b) - 3 / 2
      = (2 * (a * (c + a) * (a + b) + b * (b + c) * (a + b) + c * (b + c) * (c + a)) - 3 * ((a + b) * (b + c) * (c + a))) / (2 * ((b + c) * (c + a) * (a + b))) := by
    field_simp
  have hN : 0 ≤ 2 * (a * (c + a) * (a + b) + b * (b + c) * (a + b) + c * (b + c) * (c + a)) - 3 * ((a + b) * (b + c) * (c + a)) := by
    nlinarith [mul_nonneg h3.le (sq_nonneg (a - b)), mul_nonneg h1.le (sq_nonneg (b - c)), mul_nonneg h2.le (sq_nonneg (c - a))]
  have hD : 0 < 2 * ((b + c) * (c + a) * (a + b)) := by positivity
  have := div_nonneg hN hD.le
  linarith

theorem add_inv_ge_two (a : ℝ) (ha : 0 < a) : 2 ≤ a + 1 / a := by
  rw [add_div' _ _ _ ha.ne', le_div_iff₀ ha]
  nlinarith [sq_nonneg (a - 1)]

theorem cube_sum_ge_mixed (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b + a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

theorem sq_lt_two_pow_of_five_le (n : ℕ) (h : 5 ≤ n) : n ^ 2 < 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    rw [h2]
    have h3 : 5 * n ≤ n * n := Nat.mul_le_mul_right n hn
    nlinarith [hn, ih, h3]

theorem sum_inv_sq_le_two_sub_inv (n : ℕ) (hn : 1 ≤ n) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.sum_range_succ]
    have hx : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpos : (0 : ℝ) < (n : ℝ) := by linarith
    have key : 1 / ((n : ℝ) + 1) ^ 2 + 1 / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hpos]
    push_cast
    linarith

theorem two_pow_pred_le_factorial (n : ℕ) : 2 ^ (n - 1) ≤ n.factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [Nat.factorial_succ]
      have h : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [h]
      calc 2 * 2 ^ (k - 1) ≤ 2 * k.factorial := Nat.mul_le_mul_left 2 ih
        _ ≤ (k + 1) * k.factorial := Nat.mul_le_mul_right _ (by omega)

theorem sum_range_succ_le_sq (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i ≤ n ^ 2 + n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem sqrt_le_sum_inv_sqrt (n : ℕ) : Real.sqrt (n : ℝ) ≤ ∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hs : 0 < Real.sqrt ((k:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
    have ht : 0 ≤ Real.sqrt (k:ℝ) := Real.sqrt_nonneg _
    have h1 : Real.sqrt ((k:ℝ)+1)^2 = (k:ℝ)+1 := Real.sq_sqrt (by positivity)
    have h2 : Real.sqrt (k:ℝ)^2 = (k:ℝ) := Real.sq_sqrt (by positivity)
    have h3 : Real.sqrt (k:ℝ) ≤ Real.sqrt ((k:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
    have key : Real.sqrt ((k:ℝ)+1) ≤ Real.sqrt (k:ℝ) + 1 / Real.sqrt ((k:ℝ)+1) := by
      rw [show Real.sqrt (k:ℝ) + 1 / Real.sqrt ((k:ℝ)+1)
          = (Real.sqrt (k:ℝ) * Real.sqrt ((k:ℝ)+1) + 1) / Real.sqrt ((k:ℝ)+1) by
            field_simp]
      rw [le_div_iff₀ hs]
      nlinarith
    push_cast
    linarith

theorem sq_avg_le_avg_sq (a b : ℝ) : ((a + b) / 2) ^ 2 ≤ (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem convex_combination_sq_le (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t * a + (1 - t) * b) ^ 2 ≤ t * a ^ 2 + (1 - t) * b ^ 2 := by
  have h2 : 0 ≤ t * (1 - t) * (a - b) ^ 2 :=
    mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (a - b))
  nlinarith [h2]

theorem div_one_add_mono (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : a / (1 + a) ≤ b / (1 + b) := by
  have h1 : 0 < 1 + a := by linarith
  have h2 : 0 < 1 + b := by linarith
  first
    | (rw [div_le_div_iff₀ h1 h2]; nlinarith)
    | (rw [div_le_div_iff h1 h2]; nlinarith)
    | (rw [div_le_iff₀ h1]
       have : b / (1 + b) * (1 + a) = b * (1 + a) / (1 + b) := by ring
       rw [this, le_div_iff₀ h2]
       nlinarith)

theorem abs_div_one_add_abs_subadditive (a b : ℝ) : |a + b| / (1 + |a + b|) ≤ |a| / (1 + |a|) + |b| / (1 + |b|) := by
  have hx := abs_nonneg a
  have hy := abs_nonneg b
  have hs0 := abs_nonneg (a + b)
  have hs : |a+b| ≤ |a|+|b| := by
    rcases abs_cases (a+b) with ⟨h1,_⟩|⟨h1,_⟩ <;> rcases abs_cases a with ⟨h2,_⟩|⟨h2,_⟩ <;> rcases abs_cases b with ⟨h3,_⟩|⟨h3,_⟩ <;> linarith
  generalize |a+b| = s at *
  generalize |a| = x at *
  generalize |b| = y at *
  have h1 : (0:ℝ) < 1 + x := by linarith
  have h2 : (0:ℝ) < 1 + y := by linarith
  have h3 : (0:ℝ) < 1 + s := by linarith
  rw [div_add_div _ _ h1.ne' h2.ne', div_le_div_iff₀ h3 (mul_pos h1 h2)]
  nlinarith [mul_nonneg hx hy, mul_nonneg (mul_nonneg hx hy) hs0]

theorem one_sub_inv_le_log (x : ℝ) (hx : 0 < x) : 1 - 1 / x ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  rw [one_div]
  linarith

theorem four_mul_le_sq_add_nat (a b : ℕ) : 4 * a * b ≤ (a + b) ^ 2 := by
  have h : (4 * (a:ℤ) * b) ≤ ((a:ℤ) + b) ^ 2 := by
    nlinarith [sq_nonneg ((a:ℤ) - (b:ℤ))]
  exact_mod_cast h

theorem two_pow_le_factorial_succ (n : ℕ) : 2 ^ n ≤ (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.factorial_succ (k+1)]
    nlinarith [ih, Nat.factorial_pos (k+1), Nat.zero_le (k * (k+1).factorial)]

theorem fib_le_two_pow (n : ℕ) : Nat.fib n ≤ 2 ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp
    | 1, _ => simp
    | n+2, ih =>
      rw [Nat.fib_add_two]
      have h1 := ih n (by omega)
      have h2 := ih (n+1) (by omega)
      have e1 : 2^(n+2) = 2^n*4 := by ring
      have e2 : 2^(n+1) = 2^n*2 := by ring
      omega

theorem one_add_mul_add_quad_le_pow (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : 1 + (n : ℝ) * x + (n : ℝ) * ((n : ℝ) - 1) / 2 * x ^ 2 ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk : (0:ℝ) ≤ (k:ℝ)*((k:ℝ)-1) := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp
      · have : (1:ℝ) ≤ k := by exact_mod_cast h
        nlinarith
    push_cast
    have h1 : 0 ≤ (1+x) := by linarith
    have h2 := mul_le_mul_of_nonneg_left ih h1
    have h3 : 0 ≤ (k:ℝ)*((k:ℝ)-1)/2 * x^3 :=
      mul_nonneg (div_nonneg hk (by norm_num)) (pow_nonneg hx 3)
    have h4 : (1+x)^(k+1) = (1+x) * (1+x)^k := by ring
    nlinarith [h2, h3, h4]

theorem sum_sq_le_cube_nat (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih, sq_nonneg n, Nat.zero_le n, Nat.zero_le (n^2), Nat.zero_le (n^3)]

theorem am_gm_three_cube (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  nlinarith [mul_nonneg ha (sq_nonneg (b-c)), mul_nonneg hb (sq_nonneg (a-c)), mul_nonneg hc (sq_nonneg (a-b)),
    mul_nonneg ha (sq_nonneg (a-b)), mul_nonneg ha (sq_nonneg (a-c)),
    mul_nonneg hb (sq_nonneg (a-b)), mul_nonneg hb (sq_nonneg (b-c)),
    mul_nonneg hc (sq_nonneg (a-c)), mul_nonneg hc (sq_nonneg (b-c))]

theorem fourth_powers_ge_abc_sum (a b c : ℝ) : a * b * c * (a + b + c) ≤ a ^ 4 + b ^ 4 + c ^ 4 := by
  nlinarith [sq_nonneg (a^2-b^2), sq_nonneg (b^2-c^2), sq_nonneg (c^2-a^2), sq_nonneg (a*b-b*c), sq_nonneg (b*c-c*a), sq_nonneg (c*a-a*b)]

theorem sq_sq_one_ge_sum_add_mul (x y : ℝ) : x + y + x * y ≤ x ^ 2 + y ^ 2 + 1 := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x - 1), sq_nonneg (y - 1)]

theorem div_one_add_sq_le_half (x : ℝ) (hx : 0 ≤ x) : x / (1 + x ^ 2) ≤ 1 / 2 := by
  have h : (0:ℝ) < 1 + x ^ 2 := by positivity
  rw [div_le_iff₀ h]
  nlinarith [sq_nonneg (x - 1)]

theorem add_mul_inv_add_ge_four (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 ≤ (a + b) * (1 / a + 1 / b) := by
  have hab : 0 < a * b := mul_pos ha hb
  have h : (a + b) * (1 / a + 1 / b) = (a + b)^2 / (a * b) := by
    field_simp <;> ring_nf
  rw [h, le_div_iff₀ hab]
  nlinarith [sq_nonneg (a - b)]

theorem add_three_mul_inv_add_ge_nine (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 9 ≤ (a + b + c) * (1 / a + 1 / b + 1 / c) := by
  have h : (a+b+c)*(1/a+1/b+1/c) - 9 = (c*(a-b)^2 + b*(a-c)^2 + a*(b-c)^2)/(a*b*c) := by
    field_simp
    ring
  have h2 : 0 ≤ (c*(a-b)^2 + b*(a-c)^2 + a*(b-c)^2)/(a*b*c) := by positivity
  linarith

theorem sq_add_le_two_mul_nat (a b : ℕ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  have h : ((a : ℤ) + b) ^ 2 ≤ 2 * ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) := by
    nlinarith [sq_nonneg ((a : ℤ) - b)]
  exact_mod_cast h

theorem rearrangement_two_terms (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : a * d + b * c ≤ a * c + b * d := by
  have h := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)
  nlinarith [h]

theorem sum_inv_mul_succ_lt_one (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) < 1 := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = 1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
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
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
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

theorem abs_sq_sub_one_lt_three (x : ℝ) (h : |x - 1| < 1) : |x ^ 2 - 1| < 3 := by
  rw [abs_lt] at h ⊢
  obtain ⟨h1, h2⟩ := h
  constructor
  · nlinarith [sq_nonneg x]
  · nlinarith [mul_pos (by linarith : (0:ℝ) < 2 - x) (by linarith : (0:ℝ) < 2 + x)]

theorem one_div_succ_lt_one_div (n : ℕ) (hn : 0 < n) : 1 / ((n : ℝ) + 1) < 1 / (n : ℝ) := by
  have h : (0:ℝ) < n := Nat.cast_pos.mpr hn
  exact one_div_lt_one_div_of_lt h (by linarith)

theorem min_le_avg_le_max (a b : ℝ) : min a b ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ max a b := by
  constructor
  · rcases le_total a b with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  · rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith

theorem harmonic_mean_le_geometric_mean (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 * a * b / (a + b) ≤ Real.sqrt (a * b) := by
  have hab : 0 < a * b := mul_pos ha hb
  have hs : Real.sqrt (a * b) * Real.sqrt (a * b) = a * b := Real.mul_self_sqrt hab.le
  have hpos : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr hab
  set s := Real.sqrt (a * b) with hsdef
  have h : 2 * s ≤ a + b := by
    by_contra hc
    push_neg at hc
    nlinarith [sq_nonneg (a - b), mul_pos hpos hpos]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr h)]

theorem mul_one_sub_le_quarter (x : ℝ) : x * (1 - x) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (x - 1/2)]

theorem card_le_sum_succ (n : ℕ) : n ≤ ∑ i ∈ Finset.range n, (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    omega

theorem one_add_sum_le_prod_one_add (a : ℕ → ℝ) (h : ∀ i, 0 ≤ a i) (n : ℕ) : 1 + ∑ i ∈ Finset.range n, a i ≤ ∏ i ∈ Finset.range n, (1 + a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hS : 0 ≤ ∑ i ∈ Finset.range n, a i := Finset.sum_nonneg (fun i _ => h i)
    have h1 := mul_le_mul_of_nonneg_right ih (by linarith [h n] : (0:ℝ) ≤ 1 + a n)
    have h2 := mul_nonneg hS (h n)
    nlinarith [h1, h2]

theorem sqrt_add_le_sqrt_add_sqrt (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b), ?_⟩
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

theorem quad_ge_three_quarters (x : ℝ) : 3 / 4 ≤ x ^ 2 - x + 1 := by
  nlinarith [sq_nonneg (x - 1/2)]

theorem three_mul_sum_pairs_le_sq_sum (a b c : ℝ) : 3 * (a * b + b * c + c * a) ≤ (a + b + c) ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem div_add_div_ge_two (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 ≤ a / b + b / a := by
  rw [div_add_div _ _ hb.ne' ha.ne', le_div_iff₀ (mul_pos hb ha)]
  nlinarith [sq_nonneg (a - b)]

theorem geom_sum_le_inv_one_sub (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ 1 / (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  rw [le_div_iff₀ hpos]
  rw [geom_sum_mul_neg]
  have := pow_nonneg h0 n
  linarith

theorem div_le_succ_div_succ (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) : a / b ≤ (a + 1) / (b + 1) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hb1 : 0 < b + 1 := by linarith
  first
    | (rw [div_le_div_iff hb hb1]; nlinarith)
    | (rw [div_le_div_iff_of_pos hb hb1]; nlinarith)
    | (have h : (a + 1) / (b + 1) - a / b = (b - a) / (b * (b + 1)) := by
         field_simp
         ring
       have h2 : 0 ≤ (b - a) / (b * (b + 1)) := by
         apply div_nonneg
         · linarith
         · positivity
       linarith)

theorem four_div_add_le_inv_add_inv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 / (a + b) ≤ 1 / a + 1 / b := by
  rw [div_add_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (a - b)]

theorem sum_cubes_ge_three_mul (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 3 * (a * b * c) ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  have h : 0 ≤ (a+b+c) * ((a-b)^2+(b-c)^2+(c-a)^2) := by positivity
  nlinarith [h]

theorem sq_sum_four_le (a b c d : ℝ) : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

theorem log_le_div_exp_one (x : ℝ) (hx : 0 < x) : Real.log x ≤ x / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx (Real.exp_pos 1))
  rw [Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  linarith

theorem abs_add_abs_le_sqrt_two_mul_sq_add_sq (a b : ℝ) : |a| + |b| ≤ Real.sqrt (2 * (a ^ 2 + b ^ 2)) := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]

theorem sq_div_add_sq_div_ge_add (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a + b ≤ a ^ 2 / b + b ^ 2 / a := by
  rw [div_add_div _ _ hb.ne' ha.ne', le_div_iff₀ (mul_pos hb ha)]
  nlinarith [mul_nonneg (add_pos ha hb).le (sq_nonneg (a - b))]

theorem two_mul_sub_le_sq_div (a b : ℝ) (hb : 0 < b) : 2 * a - b ≤ a ^ 2 / b := by
  rw [le_div_iff₀ hb]
  nlinarith [sq_nonneg (a - b)]

theorem titu_two_terms (a b x y : ℝ) (hx : 0 < x) (hy : 0 < y) : (a + b) ^ 2 / (x + y) ≤ a ^ 2 / x + b ^ 2 / y := by
  have h : a ^ 2 / x + b ^ 2 / y - (a + b) ^ 2 / (x + y) = (a*y - b*x)^2 / (x*y*(x+y)) := by
    field_simp
    ring
  have h2 : 0 ≤ (a*y - b*x)^2 / (x*y*(x+y)) := by positivity
  linarith

theorem sum_range_cast_le_sq_half (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, (i : ℝ) ≤ (m : ℝ) ^ 2 / 2 - (m : ℝ) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      push_cast
      nlinarith [ih]
  have := h n
  have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

theorem sum_inv_sqrt_le_two_sqrt (n : ℕ) : ∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have ha : 0 ≤ Real.sqrt (k:ℝ) := Real.sqrt_nonneg _
    have hb : 0 < Real.sqrt ((k:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
    have ha2 := Real.sq_sqrt (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    have hb2 := Real.sq_sqrt (by positivity : (0:ℝ) ≤ (k:ℝ)+1)
    have key : 1 / Real.sqrt ((k:ℝ)+1) ≤ 2*Real.sqrt ((k:ℝ)+1) - 2*Real.sqrt (k:ℝ) := by
      rw [div_le_iff₀ hb]
      nlinarith [sq_nonneg (Real.sqrt (k:ℝ) - Real.sqrt ((k:ℝ)+1))]
    linarith

theorem two_pow_lt_factorial_of_four_le (n : ℕ) (h : 4 ≤ n) : 2 ^ n < n.factorial := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ, pow_succ]
    have h2 : 2 ≤ n + 1 := by omega
    have h3 : 2 * n.factorial ≤ (n + 1) * n.factorial := Nat.mul_le_mul_right _ h2
    omega

theorem sum_cube_le_pow_four_nat (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 3 ≤ n ^ 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : (n+1)^4 = n^4 + 4*n^3 + 6*n^2 + 4*n + 1 := by ring
    rw [h1]
    nlinarith [Nat.zero_le (n^3), Nat.zero_le (n^2), Nat.zero_le n]

theorem one_add_inv_pow_le_exp_one (n : ℕ) : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero]
    exact Real.one_le_exp zero_le_one
  · have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have h : 0 ≤ 1 + 1/(n:ℝ) := by positivity
    calc (1+1/(n:ℝ))^n ≤ (Real.exp (1/(n:ℝ)))^n := by
          apply pow_le_pow_left₀ h
          linarith [Real.add_one_le_exp (1/(n:ℝ))]
      _ = Real.exp 1 := by
          rw [← Real.exp_nat_mul]
          congr 1
          exact mul_one_div_cancel hn'

theorem add_pow_succ_le_two_pow_mul_add_pow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : (a + b) ^ (n + 1) ≤ 2 ^ n * (a ^ (n + 1) + b ^ (n + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have key : (a^(k+1)+b^(k+1))*(a+b) ≤ 2*(a^(k+1+1)+b^(k+1+1)) := by
      have h : 0 ≤ (a^(k+1)-b^(k+1))*(a-b) := by
        rcases le_total a b with h|h
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (pow_le_pow_left₀ ha h _)) (sub_nonpos.2 h)
        · exact mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hb h _)) (sub_nonneg.2 h)
      have e1 : a^(k+1+1) = a^(k+1)*a := pow_succ a (k+1)
      have e2 : b^(k+1+1) = b^(k+1)*b := pow_succ b (k+1)
      rw [e1, e2]
      nlinarith [h]
    calc (a+b)^(k+1+1) = (a+b)^(k+1)*(a+b) := pow_succ _ _
      _ ≤ 2^k*(a^(k+1)+b^(k+1))*(a+b) := mul_le_mul_of_nonneg_right ih (by positivity)
      _ = 2^k*((a^(k+1)+b^(k+1))*(a+b)) := by ring
      _ ≤ 2^k*(2*(a^(k+1+1)+b^(k+1+1))) := mul_le_mul_of_nonneg_left key (by positivity)
      _ = 2^(k+1)*(a^(k+1+1)+b^(k+1+1)) := by ring

theorem abs_max_sub_max_le (a b c d : ℝ) : |max a b - max c d| ≤ max |a - c| |b - d| := by
  have h1 : |a - c| ≤ max |a - c| |b - d| := le_max_left _ _
  have h2 : |b - d| ≤ max |a - c| |b - d| := le_max_right _ _
  obtain ⟨h1a, h1b⟩ := abs_le.mp h1
  obtain ⟨h2a, h2b⟩ := abs_le.mp h2
  have hc := le_max_left c d
  have hd := le_max_right c d
  have ha := le_max_left a b
  have hb := le_max_right a b
  rw [abs_sub_le_iff]
  constructor
  · have : max a b ≤ max c d + max |a - c| |b - d| := by
      apply max_le
      · linarith
      · linarith
    linarith
  · have : max c d ≤ max a b + max |a - c| |b - d| := by
      apply max_le
      · linarith
      · linarith
    linarith

theorem eight_mul_prod_le_prod_add (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 8 * (a * b * c) ≤ (a + b) * (b + c) * (c + a) := by
  nlinarith [mul_nonneg ha (sq_nonneg (b-c)), mul_nonneg hb (sq_nonneg (c-a)), mul_nonneg hc (sq_nonneg (a-b))]

theorem mixed_fourth_le_sum_fourth (a b : ℝ) : a ^ 3 * b + a * b ^ 3 ≤ a ^ 4 + b ^ 4 := by
  have h : 0 ≤ a^2 + a*b + b^2 := by
    nlinarith [sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
  have h2 := mul_nonneg (sq_nonneg (a-b)) h
  nlinarith [h2]

theorem neg_half_sum_sq_le_sum_pairs (a b c : ℝ) : -((a ^ 2 + b ^ 2 + c ^ 2) / 2) ≤ a * b + b * c + c * a := by
  nlinarith [sq_nonneg (a + b + c)]

theorem mul_div_add_le_quarter_add (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a * b / (a + b) ≤ (a + b) / 4 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a - b)]

theorem four_div_sq_le_inv_mul (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 / (a + b) ^ 2 ≤ 1 / (a * b) := by
  have hab : 0 < a * b := mul_pos ha hb
  have hs : 0 < (a + b) ^ 2 := by positivity
  have h : 1 / (a * b) - 4 / (a + b) ^ 2 = (a - b) ^ 2 / (a * b * (a + b) ^ 2) := by
    field_simp
    ring
  have h2 : 0 ≤ (a - b) ^ 2 / (a * b * (a + b) ^ 2) := by positivity
  linarith

theorem sqrt_add_sqrt_le_sqrt_two_mul_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt a + Real.sqrt b ≤ Real.sqrt (2 * (a + b)) := by
  have hx : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have hy : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  have h : (Real.sqrt a + Real.sqrt b) ^ 2 ≤ 2 * (a + b) := by
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt h)

theorem avg_le_sqrt_avg_sq (a b : ℝ) : (a + b) / 2 ≤ Real.sqrt ((a ^ 2 + b ^ 2) / 2) := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (a - b)]

theorem sqrt_le_half_add_one (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ≤ (x + 1) / 2 := by
  nlinarith [sq_nonneg (Real.sqrt x - 1), Real.sq_sqrt hx]

theorem inv_two_sqrt_succ_le_sqrt_sub_sqrt (x : ℝ) (hx : 0 ≤ x) : 1 / (2 * Real.sqrt (x + 1)) ≤ Real.sqrt (x + 1) - Real.sqrt x := by
  have ha : 0 < Real.sqrt (x + 1) := Real.sqrt_pos.mpr (by linarith)
  have ha2 : Real.sqrt (x + 1) ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
  have hb2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt (x + 1) - Real.sqrt x)]

theorem abs_sqrt_sub_sqrt_le_sqrt_abs_sub (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  apply Real.abs_le_sqrt
  have hx := Real.sq_sqrt ha
  have hy := Real.sq_sqrt hb
  have hx0 := Real.sqrt_nonneg a
  have hy0 := Real.sqrt_nonneg b
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.2 h)]
    have h2 := Real.sqrt_le_sqrt h
    nlinarith [mul_nonneg hx0 (sub_nonneg.2 h2)]
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    have h2 := Real.sqrt_le_sqrt h
    nlinarith [mul_nonneg hy0 (sub_nonneg.2 h2)]

theorem exp_le_inv_one_sub (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (by linarith)]
  have h := Real.add_one_le_exp (-x)
  have h2 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 := mul_le_mul_of_nonneg_left h (Real.exp_pos x).le
  nlinarith [h3, h2]

theorem sub_one_le_mul_log (x : ℝ) (hx : 0 < x) : x - 1 ≤ x * Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  have h2 := mul_le_mul_of_nonneg_left h hx.le
  have h3 : x * (x⁻¹ - 1) = 1 - x := by
    rw [mul_sub, mul_inv_cancel₀ hx.ne', mul_one]
  rw [h3] at h2
  linarith

theorem div_one_add_le_log_one_add (x : ℝ) (hx : 0 ≤ x) : x / (1 + x) ≤ Real.log (1 + x) := by
  have hpos : (0:ℝ) < 1 + x := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hpos
  have hne : (1 + x) ≠ 0 := ne_of_gt hpos
  have e : x / (1 + x) = 1 - (1 + x)⁻¹ := by
    field_simp
    try ring
  rw [e]
  exact h

theorem sq_avg_three_le (a b c : ℝ) : ((a + b + c) / 3) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) / 3 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem prod_one_add_le_exp_sum (a : ℕ → ℝ) (h : ∀ i, 0 ≤ a i) (n : ℕ) : ∏ i ∈ Finset.range n, (1 + a i) ≤ Real.exp (∑ i ∈ Finset.range n, a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
    have hx : 1 + a n ≤ Real.exp (a n) := by
      have := Real.add_one_le_exp (a n)
      linarith
    exact mul_le_mul ih hx (by linarith [h n]) (Real.exp_pos _).le

theorem one_sub_sum_le_prod_one_sub (a : ℕ → ℝ) (h : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (n : ℕ) : 1 - ∑ i ∈ Finset.range n, a i ≤ ∏ i ∈ Finset.range n, (1 - a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hS : 0 ≤ ∑ i ∈ Finset.range n, a i := Finset.sum_nonneg (fun i _ => (h i).1)
    have h1 : 0 ≤ 1 - a n := by linarith [(h n).2]
    have h2 := mul_le_mul_of_nonneg_right ih h1
    have h3 := mul_nonneg hS (h n).1
    nlinarith

theorem choose_two_mul_two_le_sq (n : ℕ) : n.choose 2 * 2 ≤ n ^ 2 := by
  rw [Nat.choose_two_right]
  calc n * (n - 1) / 2 * 2 ≤ n * (n - 1) := Nat.div_mul_le_self _ _
    _ ≤ n * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = n ^ 2 := (sq n).symm

theorem cube_lt_two_pow_of_ten_le (n : ℕ) (h : 10 ≤ n) : n ^ 3 < 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have a : 10 * n^2 ≤ n^3 := by
      have : 10 * n^2 ≤ n * n^2 := Nat.mul_le_mul_right (n^2) hn
      calc 10 * n^2 ≤ n * n^2 := this
        _ = n^3 := by ring
    have b : 10 * n ≤ n^2 := by
      have : 10 * n ≤ n * n := Nat.mul_le_mul_right n hn
      calc 10 * n ≤ n * n := this
        _ = n^2 := by ring
    have h1 : (n+1)^3 ≤ 2 * n^3 := by
      nlinarith [a, b, hn]
    calc (n+1)^3 ≤ 2 * n^3 := h1
      _ < 2 * 2^n := by omega
      _ = 2^(n+1) := by ring

theorem three_pow_le_factorial_of_seven_le (n : ℕ) (h : 7 ≤ n) : 3 ^ n ≤ n.factorial := by
  induction n, h using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ n hn ih =>
    rw [pow_succ, Nat.factorial_succ]
    calc 3 ^ n * 3 = 3 * 3 ^ n := by ring
      _ ≤ (n+1) * n.factorial := Nat.mul_le_mul (by omega) ih

theorem one_sub_pow_le_inv_one_add_mul (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : (1 - x) ^ n ≤ 1 / (1 + (n : ℝ) * x) := by
  have hb : 1 + (n:ℝ)*x ≤ (1+x)^n := one_add_mul_le_pow (by linarith) n
  have hpos : 0 < 1 + (n:ℝ)*x := by
    have := mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) h0
    linarith
  rw [le_div_iff₀ hpos]
  calc (1-x)^n * (1+(n:ℝ)*x) ≤ (1-x)^n * (1+x)^n :=
        mul_le_mul_of_nonneg_left hb (pow_nonneg (by linarith) n)
    _ = ((1-x)*(1+x))^n := (mul_pow _ _ _).symm
    _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)

theorem add_inv_le_neg_two (x : ℝ) (hx : x < 0) : x + 1 / x ≤ -2 := by
  have hne : x ≠ 0 := ne_of_lt hx
  have h : x + 1/x + 2 = (x+1)^2 / x := by
    first
      | (field_simp; ring)
      | field_simp
  have h2 : (x+1)^2 / x ≤ 0 := div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hx.le
  linarith

theorem two_le_abs_add_inv (x : ℝ) (hx : x ≠ 0) : 2 ≤ |x + 1 / x| := by
  have h1 : x * (1 / x) = 1 := by field_simp
  rcases lt_or_gt_of_ne hx with h | h
  · have hy : 1 / x < 0 := by
      rw [one_div]; exact inv_lt_zero.mpr h
    have key : (-(1 / x)) * (x + 1) ^ 2 = -(x + 1 / x) - 2 := by
      linear_combination (-(x + 2)) * h1
    have hnn : 0 ≤ (-(1 / x)) * (x + 1) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have : 2 ≤ -(x + 1 / x) := by linarith
    exact le_trans this (neg_le_abs _)
  · have hy : 0 < 1 / x := by positivity
    have key : (1 / x) * (x - 1) ^ 2 = x + 1 / x - 2 := by
      linear_combination (x - 2) * h1
    have hnn : 0 ≤ (1 / x) * (x - 1) ^ 2 :=
      mul_nonneg hy.le (sq_nonneg _)
    have : 2 ≤ x + 1 / x := by linarith
    exact le_trans this (le_abs_self _)

theorem mul_add_le_sqrt_mul_sqrt (a b c d : ℝ) : a * c + b * d ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (a*d - b*c)]

theorem avg_le_sum_sq_div_sum (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : (a + b + c) / 3 ≤ (a ^ 2 + b ^ 2 + c ^ 2) / (a + b + c) := by
  have hs : 0 < a + b + c := by positivity
  rw [le_div_iff₀ hs]
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (a-c)]

theorem mul_le_sq_avg (a b : ℝ) : a * b ≤ ((a + b) / 2) ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem sum_sqrt_le_sqrt_three_mul (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : Real.sqrt a + Real.sqrt b + Real.sqrt c ≤ Real.sqrt (3 * (a + b + c)) := by
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  have h3 := Real.sq_sqrt hc
  have key : (Real.sqrt a + Real.sqrt b + Real.sqrt c) ^ 2 ≤ 3 * (a + b + c) := by
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b), sq_nonneg (Real.sqrt b - Real.sqrt c), sq_nonneg (Real.sqrt a - Real.sqrt c)]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt key)

theorem three_mul_sub_two_le_cube (a : ℝ) (ha : -2 ≤ a) : 3 * a - 2 ≤ a ^ 3 := by
  nlinarith [mul_nonneg (sq_nonneg (a-1)) (by linarith : (0:ℝ) ≤ a + 2)]

theorem succ_le_fib_add_two (n : ℕ) : n + 1 ≤ Nat.fib (n + 2) := by
  have key : ∀ n, n + 1 ≤ Nat.fib (n + 2) ∧ n + 2 ≤ Nat.fib (n + 3) := by
    intro n
    induction n with
    | zero =>
      first
        | exact ⟨by decide, by decide⟩
        | (constructor <;> simp [Nat.fib_add_two])
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      constructor
      · have e : k + 1 + 2 = k + 3 := rfl
        rw [e]
        omega
      · have e : k + 1 + 3 = k + 4 := rfl
        rw [e]
        have h : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
        omega
  exact (key n).1

theorem two_mul_mul_le_sq_add_sq_nat (a b : ℕ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  have h : (2 * (a:ℤ) * b) ≤ (a:ℤ)^2 + (b:ℤ)^2 := by
    nlinarith [sq_nonneg ((a:ℤ) - b)]
  exact_mod_cast h

theorem two_mul_le_sq_add_one_nat (n : ℕ) : 2 * n ≤ n ^ 2 + 1 := by
  have h : (2 * (n:ℤ)) ≤ (n:ℤ)^2 + 1 := by
    nlinarith [sq_nonneg ((n:ℤ) - 1)]
  exact_mod_cast h

theorem div_succ_lt_succ_div_succ (n : ℕ) : (n : ℝ) / ((n : ℝ) + 1) < ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
  have h1 : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have h2 : (0:ℝ) < (n:ℝ) + 2 := by positivity
  have key : ((n:ℝ) + 1) / ((n:ℝ) + 2) - (n:ℝ) / ((n:ℝ) + 1) = 1 / (((n:ℝ) + 1) * ((n:ℝ) + 2)) := by
    first
      | (field_simp; ring)
      | field_simp
  have h3 : (0:ℝ) < 1 / (((n:ℝ) + 1) * ((n:ℝ) + 2)) := by positivity
  linarith

theorem two_mul_abs_le_one_add_sq (x : ℝ) : 2 * |x| ≤ 1 + x ^ 2 := by
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

theorem abs_cube_le_sq_of_abs_le_one (x : ℝ) (h : |x| ≤ 1) : |x ^ 3| ≤ x ^ 2 := by
  rw [abs_pow]
  have h0 : 0 ≤ |x| := abs_nonneg x
  have h2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  rw [h2]
  have : 0 ≤ |x| ^ 2 * (1 - |x|) := mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith

theorem exp_neg_le_inv_one_add (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  have h1 : 0 < 1 + x := by linarith
  have h2 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ h1 h2

theorem sum_half_pow_lt_two (n : ℕ) : ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ i < 2 := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ i = 2 - 2 * ((1 : ℝ) / 2) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [h n]
  have : (0 : ℝ) < ((1 : ℝ) / 2) ^ n := by positivity
  linarith

theorem one_div_sq_succ_lt_sub (n : ℕ) (hn : 0 < n) : 1 / ((n : ℝ) + 1) ^ 2 < 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
  have hn' : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  have hne : (n:ℝ) ≠ 0 := ne_of_gt hn'
  have hne1 : (n:ℝ) + 1 ≠ 0 := by positivity
  have h : 1/(n:ℝ) - 1/((n:ℝ)+1) = 1/((n:ℝ)*((n:ℝ)+1)) := by
    field_simp <;> ring_nf
  rw [h]
  apply one_div_lt_one_div_of_lt
  · positivity
  · nlinarith

theorem am_gm_four_vars_nonneg (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) : 256 * (a * b * c * d) ≤ (a + b + c + d) ^ 4 := by
  have h1 : 4*(a*b) ≤ (a+b)^2 := by nlinarith [sq_nonneg (a-b)]
  have h2 : 4*(c*d) ≤ (c+d)^2 := by nlinarith [sq_nonneg (c-d)]
  have h3 : 4*((a+b)*(c+d)) ≤ (a+b+c+d)^2 := by nlinarith [sq_nonneg (a+b-c-d)]
  have h4 : (4*((a+b)*(c+d)))^2 ≤ ((a+b+c+d)^2)^2 :=
    pow_le_pow_left₀ (by positivity) h3 2
  have h5 := mul_le_mul h1 h2 (by positivity) (by positivity)
  nlinarith [h4, h5]

theorem mul_add_add_le_sq_add_sq_add_one (a b : ℝ) : a * b + a + b ≤ a ^ 2 + b ^ 2 + 1 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - 1), sq_nonneg (b - 1)]

theorem sum_sq_mul_sq_le_sum_fourth (a b c : ℝ) : a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2 ≤ a ^ 4 + b ^ 4 + c ^ 4 := by
  nlinarith [sq_nonneg (a^2 - b^2), sq_nonneg (b^2 - c^2), sq_nonneg (c^2 - a^2)]

theorem sq_add_sq_sq_le_two_mul_fourth (a b : ℝ) : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by
  nlinarith [sq_nonneg (a^2 - b^2)]

theorem add_cube_le_four_mul_cube_sum (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

theorem add_fourth_le_eight_mul_fourth_sum (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (a - b)]
  have h2 : ((a + b) ^ 2) ^ 2 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h1 2
  have h3 : (2 * (a ^ 2 + b ^ 2)) ^ 2 ≤ 8 * (a ^ 4 + b ^ 4) := by
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  calc (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
    _ ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 := h2
    _ ≤ 8 * (a ^ 4 + b ^ 4) := h3

theorem log_succ_le_sum_inv_succ (n : ℕ) : Real.log ((n : ℝ) + 1) ≤ ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h : Real.log ((k:ℝ)+1+1) - Real.log ((k:ℝ)+1) ≤ 1/((k:ℝ)+1) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have := Real.log_le_sub_one_of_pos (x := ((k:ℝ)+1+1)/((k:ℝ)+1)) (by positivity)
      have e : ((k:ℝ)+1+1)/((k:ℝ)+1) - 1 = 1/((k:ℝ)+1) := by
        rw [div_sub_one (by positivity)]
        ring
      linarith
    push_cast
    linarith

theorem sqrt_le_self_of_one_le (x : ℝ) (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  rw [Real.sqrt_le_iff]
  constructor
  · linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hx)]

theorem sqrt_succ_sub_sqrt_le_inv_two_sqrt (x : ℝ) (hx : 0 < x) : Real.sqrt (x + 1) - Real.sqrt x ≤ 1 / (2 * Real.sqrt x) := by
  have ha : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have ha2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have hb2 : Real.sqrt (x + 1) * Real.sqrt (x + 1) = x + 1 := Real.mul_self_sqrt (by linarith)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt (x + 1) - Real.sqrt x)]

theorem log_le_two_mul_sqrt_sub_one (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * (Real.sqrt x - 1) := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h2 := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hx.le] at h2
  linarith

theorem sin_add_cos_le_sqrt_two (x : ℝ) : Real.sin x + Real.cos x ≤ Real.sqrt 2 := by
  have h : (Real.sin x + Real.cos x)^2 ≤ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x - Real.cos x)]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt h)

theorem sin_mul_cos_le_half (x : ℝ) : Real.sin x * Real.cos x ≤ 1 / 2 := by
  nlinarith [sq_nonneg (Real.sin x - Real.cos x), Real.sin_sq_add_cos_sq x]

theorem mul_le_weighted_sq_add (a b t : ℝ) (ht : 0 < t) : a * b ≤ t / 2 * a ^ 2 + b ^ 2 / (2 * t) := by
  have ht' : t ≠ 0 := ht.ne'
  have h : t/2*a^2 + b^2/(2*t) - a*b = (t*a-b)^2/(2*t) := by
    field_simp
    ring
  have h2 : 0 ≤ (t*a-b)^2/(2*t) := by positivity
  linarith

theorem sum_inv_factorial_le_two_sub (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((Nat.factorial (i + 1) : ℕ) : ℝ) ≤ 2 - 2 / (2 : ℝ) ^ n := by
  have h : ∀ k : ℕ, 2 ^ k ≤ Nat.factorial (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ m ihm =>
      rw [Nat.factorial_succ (m + 1), pow_succ]
      have h2 : 2 ≤ m + 1 + 1 := by omega
      have := Nat.mul_le_mul h2 ihm
      linarith
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hr : (2:ℝ) ^ k ≤ ((Nat.factorial (k + 1) : ℕ) : ℝ) := by exact_mod_cast h k
    have hpos : (0:ℝ) < (2:ℝ) ^ k := by positivity
    have h1 : (1:ℝ) / ((Nat.factorial (k + 1) : ℕ) : ℝ) ≤ 1 / (2:ℝ) ^ k :=
      one_div_le_one_div_of_le hpos hr
    have e : 2 - 2 / (2:ℝ) ^ (k + 1) = (2 - 2 / (2:ℝ) ^ k) + 1 / (2:ℝ) ^ k := by
      rw [pow_succ]
      first
        | (field_simp; ring)
        | field_simp
    rw [e]
    linarith

theorem mul_succ_le_two_pow_succ (n : ℕ) : n * (n + 1) ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k <;> norm_num
    · rw [pow_succ]
      nlinarith [Nat.mul_le_mul_right (k+1) h]

theorem sq_le_three_pow (n : ℕ) : n ^ 2 ≤ 3 ^ n := by
  have key : ∀ n : ℕ, 2 ≤ n → n ^ 2 ≤ 3 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ 3 k]
      have h1 : (k + 1) ^ 2 ≤ 3 * k ^ 2 := by nlinarith
      linarith
  by_cases h : 2 ≤ n
  · exact key n h
  · have h2 : n < 2 := by omega
    interval_cases n <;> norm_num

theorem sq_add_three_le_nat (a b c : ℕ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  zify
  nlinarith [sq_nonneg ((a:ℤ) - b), sq_nonneg ((b:ℤ) - c), sq_nonneg ((a:ℤ) - c)]

theorem fib_add_two_le_two_mul_fib_succ (n : ℕ) : Nat.fib (n + 2) ≤ 2 * Nat.fib (n + 1) := by
  have h : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_mono (Nat.le_succ n)
  rw [Nat.fib_add_two]
  omega

theorem three_halves_pow_le_fib_add_two (n : ℕ) : ((3 : ℝ) / 2) ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  have h : ∀ n : ℕ, ((3 : ℝ) / 2) ^ n ≤ (Nat.fib (n + 2) : ℝ) ∧ ((3 : ℝ) / 2) ^ (n + 1) ≤ (Nat.fib (n + 3) : ℝ) := by
    intro n
    induction n with
    | zero =>
      have e2 : Nat.fib 2 = 1 := by decide
      have e3 : Nat.fib 3 = 2 := by decide
      simp only [zero_add, pow_zero, pow_one]
      rw [e2, e3]
      norm_num
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨h2, ?_⟩
      have hf : Nat.fib (n + 1 + 3) = Nat.fib (n + 2) + Nat.fib (n + 3) := by
        have := Nat.fib_add_two (n := n + 2)
        exact this
      rw [hf]
      push_cast
      have hp : (0 : ℝ) ≤ ((3 : ℝ) / 2) ^ n := by positivity
      have a : ((3 : ℝ) / 2) ^ (n + 1) = ((3 : ℝ) / 2) ^ n * (3 / 2) := by ring
      have b : ((3 : ℝ) / 2) ^ (n + 1 + 1) = ((3 : ℝ) / 2) ^ n * (9 / 4) := by ring
      rw [b]
      rw [a] at h2
      linarith
  exact (h n).1

theorem one_add_inv_pow_lt_three (n : ℕ) : (1 + 1 / (n : ℝ)) ^ n < 3 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · have hpos : (0:ℝ) < n := by exact_mod_cast hn
    have h1 : 1/(n:ℝ) ≠ 0 := one_div_ne_zero hpos.ne'
    have h2 := Real.add_one_lt_exp h1
    have h3 : (1 + 1/(n:ℝ))^n < (Real.exp (1/(n:ℝ)))^n := by
      apply pow_lt_pow_left₀ (by linarith) (by positivity) hn.ne'
    have h4 : (Real.exp (1/(n:ℝ)))^n = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
    have h5 := Real.exp_one_lt_d9
    norm_num at h5
    linarith

theorem two_le_one_add_inv_pow (n : ℕ) (hn : 1 ≤ n) : 2 ≤ (1 + 1 / (n : ℝ)) ^ n := by
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  have h0 : (0:ℝ) ≤ 1 / (n:ℝ) := by positivity
  have h2 : (-2:ℝ) ≤ 1 / (n:ℝ) := by linarith
  have h := one_add_mul_le_pow h2 n
  have h3 : (n:ℝ) * (1 / (n:ℝ)) = 1 := by field_simp
  linarith

theorem floor_add_le_floor_add_floor_add_one (x y : ℝ) : Int.floor (x + y) ≤ Int.floor x + Int.floor y + 1 := by
  have h1 := Int.floor_le (x + y)
  have h2 := Int.lt_floor_add_one x
  have h3 := Int.lt_floor_add_one y
  have h : ((Int.floor (x + y) : ℤ) : ℝ) < ((Int.floor x + Int.floor y + 2 : ℤ) : ℝ) := by
    push_cast
    linarith
  have h4 : Int.floor (x + y) < Int.floor x + Int.floor y + 2 := by
    exact_mod_cast h
  omega

theorem max_add_zero_le_add_max_zero (a b : ℝ) : max (a + b) 0 ≤ max a 0 + max b 0 := by
  rw [max_le_iff]
  constructor
  · linarith [le_max_left a 0, le_max_left b 0, le_max_right a 0, le_max_right b 0]
  · linarith [le_max_right a 0, le_max_right b 0]

theorem abs_min_sub_min_le_max (a b c d : ℝ) : |min a b - min c d| ≤ max |a - c| |b - d| := by
  have h1 : |a - c| ≤ max |a - c| |b - d| := le_max_left _ _
  have h2 : |b - d| ≤ max |a - c| |b - d| := le_max_right _ _
  obtain ⟨h1a, h1b⟩ := abs_le.mp h1
  obtain ⟨h2a, h2b⟩ := abs_le.mp h2
  have m1 := min_le_left a b
  have m2 := min_le_right a b
  have m3 := min_le_left c d
  have m4 := min_le_right c d
  rw [abs_le]
  constructor
  · rcases min_cases a b with ⟨ha, _⟩ | ⟨ha, _⟩
    · rw [ha]; linarith
    · rw [ha]; linarith
  · rcases min_cases c d with ⟨hc, _⟩ | ⟨hc, _⟩
    · rw [hc]; linarith
    · rw [hc]; linarith

theorem one_div_lt_two_of_abs_sub_one_lt_half (x : ℝ) (h : |x - 1| < 1 / 2) : 1 / x < 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have hx : 0 < x := by linarith
  rw [div_lt_iff₀ hx]
  linarith

theorem half_sq_add_sq_le_sq_sub_mul_add_sq (x y : ℝ) : (x ^ 2 + y ^ 2) / 2 ≤ x ^ 2 - x * y + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

theorem three_quarters_sq_add_le_sq_add_mul_add_sq (x y : ℝ) : 3 / 4 * (x + y) ^ 2 ≤ x ^ 2 + x * y + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

theorem two_le_sq_add_inv_sq (x : ℝ) (hx : x ≠ 0) : 2 ≤ x ^ 2 + 1 / x ^ 2 := by
  have hy : 0 < x ^ 2 := by positivity
  rw [add_div' _ _ _ hy.ne', le_div_iff₀ hy]
  nlinarith [sq_nonneg (x ^ 2 - 1)]

theorem abs_div_one_add_sq_le_half (x : ℝ) : |x / (1 + x ^ 2)| ≤ 1 / 2 := by
  have h : (0:ℝ) < 1 + x ^ 2 := by positivity
  rw [abs_div, abs_of_pos h, div_le_iff₀ h]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

theorem sq_div_one_add_fourth_le_half (x : ℝ) : x ^ 2 / (1 + x ^ 4) ≤ 1 / 2 := by
  have h : (0:ℝ) < 1 + x ^ 4 := by positivity
  rw [div_le_iff₀ h]
  nlinarith [sq_nonneg (x ^ 2 - 1)]

theorem abs_one_sub_sq_div_one_add_sq_le_one (x : ℝ) : |(1 - x ^ 2) / (1 + x ^ 2)| ≤ 1 := by
  have h : 0 < 1 + x ^ 2 := by positivity
  rw [abs_div, abs_of_pos h, div_le_one h]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg x]

theorem one_lt_cyclic_sum_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 1 < a / (a + b) + b / (b + c) + c / (c + a) := by
  have h1 : a / (a + b + c) < a / (a + b) :=
    div_lt_div_of_pos_left ha (by positivity) (by linarith)
  have h2 : b / (a + b + c) < b / (b + c) :=
    div_lt_div_of_pos_left hb (by positivity) (by linarith)
  have h3 : c / (a + b + c) < c / (c + a) :=
    div_lt_div_of_pos_left hc (by positivity) (by linarith)
  have h4 : a / (a + b + c) + b / (a + b + c) + c / (a + b + c) = 1 := by
    field_simp
  linarith

theorem mediant_le_right (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) (h : a / b ≤ c / d) : (a + c) / (b + d) ≤ c / d := by
  have h1 : a ≤ c / d * b := (div_le_iff₀ hb).mp h
  have hbd : 0 < b + d := by linarith
  rw [div_le_iff₀ hbd]
  have h2 : c / d * d = c := by field_simp
  have h3 : c / d * (b + d) = c / d * b + c := by
    rw [mul_add, h2]
  rw [h3]
  linarith

theorem abs_lt_sqrt_sq_add_one (x : ℝ) : |x| < Real.sqrt (x ^ 2 + 1) := by
  apply Real.lt_sqrt_of_sq_lt
  rw [sq_abs]
  linarith

theorem sqrt_sq_add_sq_le_abs_add_abs (a b : ℝ) : Real.sqrt (a ^ 2 + b ^ 2) ≤ |a| + |b| := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · exact add_nonneg (abs_nonneg a) (abs_nonneg b)
  · nlinarith [sq_abs a, sq_abs b, mul_nonneg (abs_nonneg a) (abs_nonneg b)]

theorem sqrt_add_sq_add_sq_le_add_sqrt (a b c d : ℝ) : Real.sqrt ((a + c) ^ 2 + (b + d) ^ 2) ≤ Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (c ^ 2 + d ^ 2) := by
  have hx0 : 0 ≤ Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_nonneg _
  have hy0 : 0 ≤ Real.sqrt (c ^ 2 + d ^ 2) := Real.sqrt_nonneg _
  have hx : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hy : Real.sqrt (c ^ 2 + d ^ 2) ^ 2 = c ^ 2 + d ^ 2 := Real.sq_sqrt (by positivity)
  set x := Real.sqrt (a ^ 2 + b ^ 2) with hxdef
  set y := Real.sqrt (c ^ 2 + d ^ 2) with hydef
  have hxy : 0 ≤ x * y := mul_nonneg hx0 hy0
  have hxy2 : (x * y) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
    rw [mul_pow, hx, hy]
  have key : a * c + b * d ≤ x * y := by
    by_contra h
    push_neg at h
    nlinarith [sq_nonneg (a * d - b * c), mul_pos (by linarith : (0:ℝ) < a * c + b * d - x * y) (by linarith : (0:ℝ) < a * c + b * d + x * y)]
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith [key, hx, hy]

theorem avg_log_le_log_avg (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : (Real.log a + Real.log b) / 2 ≤ Real.log ((a + b) / 2) := by
  have hm : 0 < (a + b) / 2 := by positivity
  have h1 : a * b ≤ ((a + b) / 2) ^ 2 := by
    nlinarith [sq_nonneg (a - b)]
  have h2 : Real.log (a * b) ≤ Real.log (((a + b) / 2) ^ 2) :=
    Real.log_le_log (mul_pos ha hb) h1
  rw [Real.log_mul ha.ne' hb.ne', Real.log_pow] at h2
  push_cast at h2
  linarith

theorem two_mul_exp_half_le_exp_add_exp (a b : ℝ) : 2 * Real.exp ((a + b) / 2) ≤ Real.exp a + Real.exp b := by
  have e1 : Real.exp ((a + b) / 2) = Real.exp (a/2) * Real.exp (b/2) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp a = Real.exp (a/2) * Real.exp (a/2) := by
    rw [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp b = Real.exp (b/2) * Real.exp (b/2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2, e3]
  nlinarith [sq_nonneg (Real.exp (a/2) - Real.exp (b/2))]

theorem one_add_div_pow_le_exp (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : (1 + x / (n : ℝ)) ^ n ≤ Real.exp x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero]
    exact Real.one_le_exp hx
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have h1 : 1 + x / (n : ℝ) ≤ Real.exp (x / (n : ℝ)) := by
      have := Real.add_one_le_exp (x / (n : ℝ))
      linarith
    have h0 : 0 ≤ 1 + x / (n : ℝ) := by positivity
    calc (1 + x / (n : ℝ)) ^ n ≤ (Real.exp (x / (n : ℝ))) ^ n := pow_le_pow_left₀ h0 h1 n
      _ = Real.exp x := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp

theorem cauchy_schwarz_three_pairs (a b c d e f : ℝ) : (a * d + b * e + c * f) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) * (d ^ 2 + e ^ 2 + f ^ 2) := by
  nlinarith [sq_nonneg (a * e - b * d), sq_nonneg (a * f - c * d), sq_nonneg (b * f - c * e)]

theorem schur_inequality_degree_one (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ a * (a - b) * (a - c) + b * (b - a) * (b - c) + c * (c - a) * (c - b) := by
  have key : ∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x →
      0 ≤ x * (x - y) * (x - z) + y * (y - x) * (y - z) + z * (z - x) * (z - y) := by
    intro x y z hz hzy hyx
    nlinarith [mul_nonneg (mul_nonneg hz (sub_nonneg.2 (hzy.trans hyx))) (sub_nonneg.2 hzy),
      mul_nonneg (sq_nonneg (x - y)) (by linarith : 0 ≤ x + y - z)]
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3 <;>
    first
    | linarith [key a b c hc (by assumption) (by assumption)]
    | linarith [key a c b hb (by assumption) (by assumption)]
    | linarith [key b a c hc (by assumption) (by assumption)]
    | linarith [key b c a ha (by assumption) (by assumption)]
    | linarith [key c a b hb (by assumption) (by assumption)]
    | linarith [key c b a ha (by assumption) (by assumption)]

theorem cyclic_sq_mul_le_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : a ^ 2 * b + b ^ 2 * c + c ^ 2 * a ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  have h1 : 0 ≤ (a - b) ^ 2 * (2 * a + b) := mul_nonneg (sq_nonneg _) (by linarith)
  have h2 : 0 ≤ (b - c) ^ 2 * (2 * b + c) := mul_nonneg (sq_nonneg _) (by linarith)
  have h3 : 0 ≤ (c - a) ^ 2 * (2 * c + a) := mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith [h1, h2, h3]

theorem four_mul_cyclic_pairs_le_sq_sum_four (a b c d : ℝ) : 4 * (a * b + b * c + c * d + d * a) ≤ (a + b + c + d) ^ 2 := by
  nlinarith [sq_nonneg (a + c - b - d)]

theorem sum_sq_le_cube_div_three (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 / 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have hk : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
    nlinarith [ih, hk]

theorem cube_div_three_le_sum_succ_sq (n : ℕ) : (n : ℝ) ^ 3 / 3 ≤ ∑ i ∈ Finset.range n, ((i : ℝ) + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have h : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    nlinarith [ih, h]

theorem sum_inv_triple_prod_le_quarter (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2) * ((i : ℝ) + 3)) ≤ 1 / 4 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, (1:ℝ)/(((i:ℝ)+1)*((i:ℝ)+2)*((i:ℝ)+3)) = 1/4 - 1/(2*((m:ℝ)+1)*((m:ℝ)+2)) := by
    intro m
    induction m with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
      have h1 : (k:ℝ) + 1 ≠ 0 := by positivity
      have h2 : (k:ℝ) + 2 ≠ 0 := by positivity
      have h3 : (k:ℝ) + 3 ≠ 0 := by positivity
      have h4 : (k:ℝ) + 1 + 1 ≠ 0 := by positivity
      have h5 : (k:ℝ) + 1 + 2 ≠ 0 := by positivity
      field_simp
      ring
  rw [h n]
  have : 0 ≤ 1/(2*((n:ℝ)+1)*((n:ℝ)+2)) := by positivity
  linarith

theorem sum_cube_le_pow_four_div_four (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 / 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have h0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    nlinarith [sq_nonneg (n:ℝ), h0, ih]

theorem mul_le_sq_add_div_four_nat (a b : ℕ) : a * b ≤ (a + b) ^ 2 / 4 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h : ((a:ℤ) * b * 4) ≤ ((a:ℤ) + b)^2 := by nlinarith [sq_nonneg ((a:ℤ) - b)]
  exact_mod_cast h

theorem factorial_mul_factorial_le_factorial_add (n m : ℕ) : n.factorial * m.factorial ≤ (n + m).factorial := by
  exact Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add n m)

theorem one_sub_le_one_div_one_add (x : ℝ) (hx : 0 ≤ x) : 1 - x ≤ 1 / (1 + x) := by
  have h : 0 < 1 + x := by linarith
  rw [le_div_iff₀ h]
  nlinarith [sq_nonneg x]

theorem cyclic_div_ge_three (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 ≤ a / b + b / c + c / a := by
  have key : 3*a*b*c ≤ a^2*c + a*b^2 + b*c^2 := by
    rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
      rcases le_total a c with h3 | h3 <;>
    first
    | (have p : 0 ≤ a - c := by linarith
       have q : 0 ≤ b - c := by linarith
       nlinarith [mul_nonneg hc.le (sq_nonneg (a-b)), mul_nonneg hc.le (mul_nonneg p q),
         mul_nonneg p (sq_nonneg (b-c))])
    | (have p : 0 ≤ b - a := by linarith
       have q : 0 ≤ c - a := by linarith
       nlinarith [mul_nonneg ha.le (sq_nonneg (b-c)), mul_nonneg ha.le (mul_nonneg p q),
         mul_nonneg p (sq_nonneg (c-a))])
    | (have p : 0 ≤ c - b := by linarith
       have q : 0 ≤ a - b := by linarith
       nlinarith [mul_nonneg hb.le (sq_nonneg (c-a)), mul_nonneg hb.le (mul_nonneg p q),
         mul_nonneg p (sq_nonneg (a-b))])
  rw [div_add_div _ _ hb.ne' hc.ne', div_add_div _ _ (mul_pos hb hc).ne' ha.ne', le_div_iff₀ (by positivity)]
  nlinarith [key]

theorem four_mul_prod_le_sum_fourth (a b c d : ℝ) : 4 * (a * b * c * d) ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 := by
  nlinarith [sq_nonneg (a^2 - b^2), sq_nonneg (c^2 - d^2), sq_nonneg (a*b - c*d)]

theorem cyclic_pairs_le_sum_sq_four (a b c d : ℝ) : a * b + b * c + c * d + d * a ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - d), sq_nonneg (d - a)]

theorem two_mul_alt_sum_le_sum_sq_three (x y z : ℝ) : 2 * x * y + 2 * y * z - 2 * x * z ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
  nlinarith [sq_nonneg (x - y + z)]

theorem sq_mul_sq_mul_add_le_sum_fifth (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b ^ 2 * (a + b) ≤ a ^ 5 + b ^ 5 := by
  have h : a^5 + b^5 - a^2 * b^2 * (a + b) = (a - b)^2 * (a^2 + a*b + b^2) * (a + b) := by ring
  have h2 : 0 ≤ (a - b)^2 * (a^2 + a*b + b^2) * (a + b) := by positivity
  linarith

theorem six_mul_prod_le_sum_sq_mul (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 6 * (a * b * c) ≤ a ^ 2 * b + a ^ 2 * c + b ^ 2 * a + b ^ 2 * c + c ^ 2 * a + c ^ 2 * b := by
  nlinarith [mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (c - a)), mul_nonneg hc (sq_nonneg (a - b))]

theorem chebyshev_three_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) ≤ 3 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a-b)), mul_nonneg (add_nonneg ha hc) (sq_nonneg (a-c)), mul_nonneg (add_nonneg hb hc) (sq_nonneg (b-c))]

theorem four_mul_sub_three_le_fourth_pow (x : ℝ) : 4 * x - 3 ≤ x ^ 4 := by
  nlinarith [mul_nonneg (sq_nonneg (x-1)) (add_nonneg (sq_nonneg (x+1)) (by norm_num : (0:ℝ) ≤ 2))]

theorem abs_mul_sin_add_mul_cos_le_sqrt (a b x : ℝ) : |a * Real.sin x + b * Real.cos x| ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  apply Real.abs_le_sqrt
  have h := Real.sin_sq_add_cos_sq x
  have key : (a * Real.sin x + b * Real.cos x)^2 = a^2 + b^2 - (a * Real.cos x - b * Real.sin x)^2 := by
    linear_combination (a^2 + b^2) * h
  rw [key]
  nlinarith [sq_nonneg (a * Real.cos x - b * Real.sin x)]

theorem two_le_exp_add_exp_neg (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by
  have ha : 0 < Real.exp x := Real.exp_pos x
  have hb : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hab : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]; simp
  by_contra h
  push_neg at h
  nlinarith [sq_nonneg (Real.exp x - Real.exp (-x)), mul_pos ha hb, mul_pos (by linarith : 0 < 2 - (Real.exp x + Real.exp (-x))) (by linarith : 0 < 2 + (Real.exp x + Real.exp (-x)))]

theorem one_add_le_inv_one_sub (x : ℝ) (hx : x < 1) : 1 + x ≤ 1 / (1 - x) := by
  have h : 0 < 1 - x := by linarith
  rw [le_div_iff₀ h]
  nlinarith [sq_nonneg x]

theorem le_sqrt_of_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ≤ Real.sqrt x := by
  have h : x ^ 2 ≤ x := by nlinarith
  exact le_trans (le_abs_self x) (Real.abs_le_sqrt h)

theorem sqrt_one_add_le_one_add_half (x : ℝ) (hx : -1 ≤ x) : Real.sqrt (1 + x) ≤ 1 + x / 2 := by
  rw [Real.sqrt_le_iff]
  constructor
  · linarith
  · nlinarith [sq_nonneg x]

theorem log_succ_sub_log_le_inv (n : ℕ) (hn : 0 < n) : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : Real.log (((n:ℝ)+1)/n) = Real.log ((n:ℝ)+1) - Real.log n :=
    Real.log_div (by positivity) hn'.ne'
  have h2 := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
  have h3 : ((n:ℝ)+1)/n - 1 = 1/n := by
    first
      | (rw [div_sub_one hn'.ne']; simp)
      | (field_simp <;> ring_nf)
  linarith

theorem inv_succ_le_log_succ_sub_log (n : ℕ) (hn : 0 < n) : 1 / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h := Real.log_le_sub_one_of_pos (x := (n:ℝ)/((n:ℝ)+1)) (by positivity)
  rw [Real.log_div hn'.ne' (by positivity)] at h
  have h2 : (n:ℝ)/((n:ℝ)+1) - 1 = -(1/((n:ℝ)+1)) := by
    field_simp <;> ring
  linarith

theorem abs_sq_sub_four_lt_five (x : ℝ) (h : |x - 2| < 1) : |x ^ 2 - 4| < 5 := by
  rw [abs_lt] at h ⊢
  obtain ⟨h1, h2⟩ := h
  constructor
  · nlinarith [sq_nonneg x]
  · nlinarith

theorem abs_cube_sub_three_mul_le_two (x : ℝ) (h : |x| ≤ 1) : |x ^ 3 - 3 * x| ≤ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (sq_nonneg (x-1)) (by linarith : (0:ℝ) ≤ x + 2)]
  · nlinarith [mul_nonneg (sq_nonneg (x+1)) (by linarith : (0:ℝ) ≤ 2 - x)]

theorem abs_max_le_max_abs (a b : ℝ) : |max a b| ≤ max |a| |b| := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    exact le_max_right _ _
  · rw [max_eq_left h]
    exact le_max_left _ _

theorem min_add_min_le_min_add (a b c d : ℝ) : min a c + min b d ≤ min (a + b) (c + d) := by
  apply le_min
  · exact add_le_add (min_le_left _ _) (min_le_left _ _)
  · exact add_le_add (min_le_right _ _) (min_le_right _ _)

theorem max_add_le_max_add_max (a b c d : ℝ) : max (a + b) (c + d) ≤ max a c + max b d := by
  apply max_le
  · exact add_le_add (le_max_left _ _) (le_max_left _ _)
  · exact add_le_add (le_max_right _ _) (le_max_right _ _)

theorem cube_le_sq_le_self_of_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ^ 3 ≤ x ^ 2 ∧ x ^ 2 ≤ x := by
  constructor
  · nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h1)]
  · nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]

theorem self_le_sq_le_cube_of_one_le (x : ℝ) (h : 1 ≤ x) : x ≤ x ^ 2 ∧ x ^ 2 ≤ x ^ 3 := by
  constructor <;> nlinarith [sq_nonneg x, sq_nonneg (x - 1), mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h)]

theorem inv_one_add_le_one_sub_add_sq (x : ℝ) (hx : 0 ≤ x) : 1 / (1 + x) ≤ 1 - x + x ^ 2 := by
  have h : (0:ℝ) < 1 + x := by linarith
  rw [div_le_iff₀ h]
  nlinarith [pow_nonneg hx 3]

theorem one_sub_mul_le_one_sub_pow (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : 1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -x by linarith) n
  have e : (1 + -x) = 1 - x := by ring
  rw [e] at h
  nlinarith [h]

theorem one_add_pow_le_exp_mul (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : (1 + x) ^ n ≤ Real.exp ((n : ℝ) * x) := by
  have h1 : 1 + x ≤ Real.exp x := by
    have := Real.add_one_le_exp x
    linarith
  have h0 : (0:ℝ) ≤ 1 + x := by linarith
  have h2 : (1 + x)^n ≤ (Real.exp x)^n := by
    first
      | exact pow_le_pow_left₀ h0 h1 n
      | exact pow_le_pow_left h0 h1 n
  rw [Real.exp_nat_mul]
  exact h2

theorem three_mul_mul_sq_le_cube_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 3 * (a * b ^ 2) ≤ a ^ 3 + 2 * b ^ 3 := by
  nlinarith [mul_nonneg (sq_nonneg (a-b)) (by linarith : (0:ℝ) ≤ a + 2*b)]

theorem add_mul_add_le_two_mul_add_of_le (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : (a + b) * (c + d) ≤ 2 * (a * c + b * d) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hcd)]

theorem two_div_mul_le_inv_sq_add_inv_sq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 / (a * b) ≤ 1 / a ^ 2 + 1 / b ^ 2 := by
  have h1 : 2 / (a * b) = 2 * (1 / a) * (1 / b) := by
    field_simp
  have h2 : 1 / a ^ 2 = (1 / a) ^ 2 := by
    field_simp
  have h3 : 1 / b ^ 2 = (1 / b) ^ 2 := by
    field_simp
  rw [h1, h2, h3]
  nlinarith [sq_nonneg (1 / a - 1 / b)]

theorem div_one_add_add_le_sum (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) / (1 + a + b) ≤ a / (1 + a) + b / (1 + b) := by
  have h1 : (0:ℝ) < 1 + a := by linarith
  have h2 : (0:ℝ) < 1 + b := by linarith
  have h3 : (0:ℝ) < 1 + a + b := by linarith
  rw [div_add_div _ _ h1.ne' h2.ne', div_le_div_iff₀ h3 (mul_pos h1 h2)]
  nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) ha, mul_nonneg (mul_nonneg ha hb) hb]

theorem prod_sub_le_prod (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b - c) * (b + c - a) * (c + a - b) ≤ a * b * c := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;> rcases le_total a c with h3 | h3 <;>
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
    mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3),
    ha, hb, hc, mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg ha hc]

theorem left_le_mediant (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) (h : a / b ≤ c / d) : a / b ≤ (a + c) / (b + d) := by
  have h1 : a * d ≤ c * b := (div_le_div_iff₀ hb hd).mp h
  rw [div_le_div_iff₀ hb (by positivity)]
  nlinarith

theorem sqrt_le_half_div_add_self (a t : ℝ) (ha : 0 ≤ a) (ht : 0 < t) : Real.sqrt a ≤ (a / t + t) / 2 := by
  have hs : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have h : (a / t + t) / 2 = (a + t ^ 2) / (2 * t) := by
    field_simp <;> ring
  rw [h, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt a - t)]

theorem sin_fourth_add_cos_fourth_ge_half (x : ℝ) : 1 / 2 ≤ Real.sin x ^ 4 + Real.cos x ^ 4 := by
  have h : (Real.sin x ^ 2 + Real.cos x ^ 2) ^ 2 = 1 := by
    rw [Real.sin_sq_add_cos_sq]; norm_num
  nlinarith [sq_nonneg (Real.sin x ^ 2 - Real.cos x ^ 2), h]

theorem two_mul_one_sub_inv_sqrt_le_log (x : ℝ) (hx : 0 < x) : 2 * (1 - 1 / Real.sqrt x) ≤ Real.log x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (1 / Real.sqrt x) ≤ 1 / Real.sqrt x - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (1 / Real.sqrt x) = -Real.log (Real.sqrt x) := by
    rw [one_div, Real.log_inv]
  have h3 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt hx.le]
    rw [Real.log_pow]
    norm_num
  linarith

theorem exp_one_mul_le_exp (x : ℝ) : Real.exp 1 * x ≤ Real.exp x := by
  have h := Real.add_one_le_exp (x - 1)
  have h2 : x ≤ Real.exp (x - 1) := by linarith
  have h3 : Real.exp 1 * x ≤ Real.exp 1 * Real.exp (x - 1) :=
    mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le
  have h4 : Real.exp 1 * Real.exp (x - 1) = Real.exp x := by
    rw [← Real.exp_add]
    congr 1
    ring
  linarith

theorem sq_card_le_sum_mul_sum_inv (a : ℕ → ℝ) (h : ∀ i, 0 < a i) (n : ℕ) : (n : ℝ) ^ 2 ≤ (∑ i ∈ Finset.range n, a i) * (∑ i ∈ Finset.range n, 1 / a i) := by
  have key := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun i => Real.sqrt (a i)) (fun i => 1 / Real.sqrt (a i))
  have h1 : ∀ i, Real.sqrt (a i) * (1 / Real.sqrt (a i)) = 1 := by
    intro i
    have := Real.sqrt_pos.2 (h i)
    field_simp
  have h2 : ∀ i, Real.sqrt (a i) ^ 2 = a i := fun i => Real.sq_sqrt (h i).le
  have h3 : ∀ i, (1 / Real.sqrt (a i)) ^ 2 = 1 / a i := by
    intro i
    rw [div_pow, h2]
    simp
  simp only [h1, h2, h3] at key
  simpa using key

theorem cube_le_three_pow (n : ℕ) : n ^ 3 ≤ 3 ^ n := by
  have h2 : ∀ k : ℕ, 3 ≤ k → (k+1)^3 ≤ 3 * k^3 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have a := Nat.zero_le (m^3)
    have b := Nat.zero_le (m^2)
    have c := Nat.zero_le m
    ring_nf
    nlinarith [a, b, c]
  have key : ∀ n : ℕ, 3 ≤ n → n^3 ≤ 3^n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      calc (k+1)^3 ≤ 3 * k^3 := h2 k hk
        _ ≤ 3 * 3^k := by omega
        _ = 3^(k+1) := by ring
  by_cases h : 3 ≤ n
  · exact key n h
  · push_neg at h
    interval_cases n <;> norm_num

theorem central_binom_le_four_pow (n : ℕ) : (2 * n).choose n ≤ 4 ^ n := by
  have h := Nat.sum_range_choose (2 * n)
  have h2 : (2 * n).choose n ≤ ∑ i ∈ Finset.range (2 * n + 1), (2 * n).choose i :=
    Finset.single_le_sum (f := fun i => (2 * n).choose i) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  rw [h] at h2
  calc (2 * n).choose n ≤ 2 ^ (2 * n) := h2
    _ = 4 ^ n := by rw [pow_mul]; norm_num

theorem sum_two_pow_lt_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem cube_sum_mixed_le_nat (a b : ℕ) : a ^ 2 * b + a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by
  have h : ((a:ℤ)^2*b + a*b^2 ≤ a^3 + b^3) := by
    nlinarith [mul_nonneg (add_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b) : (0:ℤ) ≤ a + b) (sq_nonneg ((a:ℤ) - b))]
  exact_mod_cast h

theorem add_cube_le_four_mul_nat (a b : ℕ) : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  have ha : (0:ℤ) ≤ (a:ℤ) := by positivity
  have hb : (0:ℤ) ≤ (b:ℤ) := by positivity
  zify
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg ((a:ℤ)-b))]

theorem add_le_mul_add_one_nat (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ a * b + 1 := by
  obtain ⟨x, rfl⟩ : ∃ x, a = x + 1 := ⟨a - 1, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = y + 1 := ⟨b - 1, by omega⟩
  nlinarith [Nat.zero_le (x * y)]

theorem sum_mixed_cubes_le_two_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : a * b * (a + b) + b * c * (b + c) + c * a * (c + a) ≤ 2 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a-b)), mul_nonneg (add_nonneg hb hc) (sq_nonneg (b-c)), mul_nonneg (add_nonneg hc ha) (sq_nonneg (c-a))]

theorem three_le_sum_of_prod_eq_one (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a * b * c = 1) : 3 ≤ a + b + c := by
  have h1 : (a+b+c)^3 ≥ 27*(a*b*c) := by
    nlinarith [mul_nonneg ha.le (sq_nonneg (b-c)), mul_nonneg hb.le (sq_nonneg (a-c)), mul_nonneg hc.le (sq_nonneg (a-b)), mul_nonneg ha.le (sq_nonneg (a-b)), mul_nonneg ha.le (sq_nonneg (a-c)), mul_nonneg hb.le (sq_nonneg (a-b)), mul_nonneg hb.le (sq_nonneg (b-c)), mul_nonneg hc.le (sq_nonneg (a-c)), mul_nonneg hc.le (sq_nonneg (b-c))]
  rw [h] at h1
  by_contra hlt
  push_neg at hlt
  have hs : 0 < a + b + c := by linarith
  have h2 : (a+b+c)^2 < 9 := by nlinarith
  have h3 : (a+b+c)^3 < 27 := by
    have : (a+b+c)^3 = (a+b+c)^2 * (a+b+c) := by ring
    rw [this]
    nlinarith [mul_pos hs hs]
  linarith

theorem two_pow_mul_factorial_le_factorial_two_mul (n : ℕ) : 2 ^ n * n.factorial ≤ (2 * n).factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : (2*(k+1)).factorial = (2*k+1+1)*((2*k+1)*(2*k).factorial) := by
      rw [show 2*(k+1) = 2*k+1+1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    rw [h, pow_succ, Nat.factorial_succ]
    have h1 : (2*k+1+1) * (2^k*k.factorial) ≤ (2*k+1+1)*(2*k).factorial :=
      Nat.mul_le_mul_left _ ih
    have h2 : (2*k).factorial ≤ (2*k+1)*(2*k).factorial :=
      Nat.le_mul_of_pos_left _ (by omega)
    have h3 := Nat.mul_le_mul_left (2*k+1+1) h2
    nlinarith [h1, h3]

theorem one_sub_inv_succ_le_sum_inv_sq (n : ℕ) : 1 - 1 / ((n : ℝ) + 1) ≤ ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have hx : (0:ℝ) < (n:ℝ) + 1 := by positivity
    have key : 1 / ((n:ℝ) + 1) - 1 / ((n:ℝ) + 1 + 1) ≤ 1 / ((n:ℝ) + 1) ^ 2 := by
      have h1 : 1 / ((n:ℝ) + 1) - 1 / ((n:ℝ) + 1 + 1) = 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1 + 1)) := by
        field_simp
        ring
      rw [h1]
      apply one_div_le_one_div_of_le
      · positivity
      · nlinarith
    linarith

theorem cyclic_sum_div_lt_two (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a / (a + b) + b / (b + c) + c / (c + a) < 2 := by
  have h1 : a + b ≠ 0 := by positivity
  have h2 : b + c ≠ 0 := by positivity
  have h3 : c + a ≠ 0 := by positivity
  rw [div_add_div _ _ h1 h2, div_add_div _ _ (mul_ne_zero h1 h2) h3,
    div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos (mul_pos ha ha) hc, mul_pos (mul_pos ha hb) hb,
    mul_pos (mul_pos hb hc) hc, mul_pos (mul_pos ha hb) hc]

theorem sq_mul_one_sub_le_four_div_27 (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ^ 2 * (1 - x) ≤ 4 / 27 := by
  nlinarith [mul_nonneg (sq_nonneg (x - 2/3)) (by linarith : (0:ℝ) ≤ x + 1/3)]

theorem abs_sub_le_four_point (a b c d : ℝ) : |a - b| ≤ |a - c| + |c - d| + |d - b| := by
  have h : a - b = (a - c + (c - d)) + (d - b) := by ring
  rw [h]
  have h1 := abs_add_le (a - c + (c - d)) (d - b)
  have h2 := abs_add_le (a - c) (c - d)
  linarith

theorem floor_two_mul_le (x : ℝ) : Int.floor (2 * x) ≤ 2 * Int.floor x + 1 := by
  rw [Int.floor_le_iff]
  have h := Int.lt_floor_add_one x
  push_cast
  linarith

theorem sum_sq_le_sq_sum_of_nonneg (a : ℕ → ℝ) (h : ∀ i, 0 ≤ a i) (n : ℕ) : ∑ i ∈ Finset.range n, a i ^ 2 ≤ (∑ i ∈ Finset.range n, a i) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hS : 0 ≤ ∑ i ∈ Finset.range n, a i := Finset.sum_nonneg (fun i _ => h i)
    have hn := h n
    have := mul_nonneg hS hn
    nlinarith

theorem abs_sq_sub_nine_lt_seven (x : ℝ) (h : |x - 3| < 1) : |x ^ 2 - 9| < 7 := by
  rw [abs_lt] at h ⊢
  obtain ⟨h1, h2⟩ := h
  constructor
  · nlinarith [mul_pos (show (0:ℝ) < x - 2 by linarith) (show (0:ℝ) < x + 2 by linarith)]
  · nlinarith [mul_pos (show (0:ℝ) < 4 - x by linarith) (show (0:ℝ) < 4 + x by linarith)]

theorem one_div_sub_one_le_two_div_of_two_le (x : ℝ) (hx : 2 ≤ x) : 1 / (x - 1) ≤ 2 / x := by
  have h1 : 0 < x - 1 := by linarith
  have h2 : 0 < x := by linarith
  have h3 : 2 / x - 1 / (x - 1) = (x - 2) / (x * (x - 1)) := by
    field_simp <;> ring_nf
  have h4 : 0 ≤ (x - 2) / (x * (x - 1)) := by
    apply div_nonneg
    · linarith
    · positivity
  linarith

theorem two_pow_le_central_binom (n : ℕ) : 2 ^ n ≤ (2 * n).choose n := by
  have h : ∀ n : ℕ, 2 ^ n ≤ n.centralBinom := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have h1 : (k+1) * (k+1).centralBinom = 2*(2*k+1)*k.centralBinom :=
        Nat.succ_mul_centralBinom_succ k
      have h3 := Nat.mul_le_mul_left (2*(2*k+1)) ih
      have h4 := Nat.zero_le (k * 2 ^ k)
      have h2 : (k+1) * 2^(k+1) ≤ (k+1) * (k+1).centralBinom := by
        rw [h1, pow_succ]
        nlinarith [h3, h4]
      exact Nat.le_of_mul_le_mul_left h2 (Nat.succ_pos k)
  rw [← Nat.centralBinom_eq_two_mul_choose]
  exact h n

theorem sum_sqrt_le_card_mul_sqrt (n : ℕ) : ∑ i ∈ Finset.range n, Real.sqrt (i : ℝ) ≤ (n : ℝ) * Real.sqrt (n : ℝ) := by
  have h := Finset.sum_le_card_nsmul (Finset.range n) (fun i : ℕ => Real.sqrt (i : ℝ)) (Real.sqrt (n : ℝ)) (by
    intro i hi
    have : (i : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.mem_range.mp hi).le
    exact Real.sqrt_le_sqrt this)
  simpa [nsmul_eq_mul] using h

theorem three_mul_prod_sum_le_sq_sum_pairs (a b c : ℝ) : 3 * (a * b * c * (a + b + c)) ≤ (a * b + b * c + c * a) ^ 2 := by
  nlinarith [sq_nonneg (a*b - b*c), sq_nonneg (b*c - c*a), sq_nonneg (c*a - a*b)]

theorem sq_add_le_weighted_sq_add_sq (a b t : ℝ) (ht : 0 < t) : (a + b) ^ 2 ≤ (1 + t) * a ^ 2 + (1 + 1 / t) * b ^ 2 := by
  have key : 0 ≤ (t*a - b)^2 / t := by positivity
  have h : (1 + t) * a ^ 2 + (1 + 1 / t) * b ^ 2 - (a + b) ^ 2 = (t*a - b)^2 / t := by
    field_simp
    ring
  linarith

theorem sq_sum_sq_three_le_three_mul_fourth (a b c : ℝ) : (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 ≤ 3 * (a ^ 4 + b ^ 4 + c ^ 4) := by
  nlinarith [sq_nonneg (a^2 - b^2), sq_nonneg (b^2 - c^2), sq_nonneg (c^2 - a^2)]

theorem pow_succ_add_pow_succ_le_add_pow_succ (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : a ^ (n + 1) + b ^ (n + 1) ≤ (a + b) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : 0 ≤ a^(k+1)*b := by positivity
    have h2 : 0 ≤ b^(k+1)*a := by positivity
    calc a^(k+1+1)+b^(k+1+1) ≤ (a^(k+1)+b^(k+1))*(a+b) := by
          rw [pow_succ a (k+1), pow_succ b (k+1)]
          nlinarith [h1, h2]
      _ ≤ (a+b)^(k+1)*(a+b) := by
          apply mul_le_mul_of_nonneg_right ih (by positivity)
      _ = (a+b)^(k+1+1) := (pow_succ _ _).symm

theorem succ_sq_le_two_mul_sq_of_three_le (n : ℕ) (h : 3 ≤ n) : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by
  have h1 : 3 * n ≤ n * n := Nat.mul_le_mul_right n h
  nlinarith [h1]

theorem sq_le_two_pow_of_four_le (n : ℕ) (h : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : 4 * n ≤ n * n := Nat.mul_le_mul_right n hn
    have h2 : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
    rw [h2]
    nlinarith [h1, ih, hn]

theorem sqrt_two_bounds : (7 : ℝ) / 5 < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 := by
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · by_contra h
    push_neg at h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : (0:ℝ) ≤ 7/5 + Real.sqrt 2)]
  · by_contra h
    push_neg at h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : (0:ℝ) ≤ 3/2 + Real.sqrt 2)]

theorem exp_one_lt_three : Real.exp 1 < 3 := by
  have h := Real.exp_one_lt_d9
  linarith

theorem log_two_bounds : (1 : ℝ) / 2 < Real.log 2 ∧ Real.log 2 < 1 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor
  · norm_num at h1 ⊢
    linarith
  · norm_num at h2 ⊢
    linarith

theorem ceil_two_mul_le_two_mul_ceil (x : ℝ) : Int.ceil (2 * x) ≤ 2 * Int.ceil x := by
  rw [Int.ceil_le]
  have h := Int.le_ceil x
  push_cast
  linarith

theorem floor_mul_floor_le_floor_mul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : Int.floor x * Int.floor y ≤ Int.floor (x * y) := by
  have h : (0:ℝ) ≤ (⌊y⌋ : ℝ) := by
    exact_mod_cast Int.floor_nonneg.mpr hy
  rw [Int.le_floor]
  push_cast
  exact mul_le_mul (Int.floor_le x) (Int.floor_le y) h hx

theorem abs_inv_sub_one_lt_one_of_abs_sub_one_lt_half (x : ℝ) (h : |x - 1| < 1 / 2) : |1 / x - 1| < 1 := by
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have hx : 0 < x := by linarith
  have h3 : 1 / x < 2 := by
    rw [div_lt_iff₀ hx]
    linarith
  have h4 : 0 < 1 / x := one_div_pos.mpr hx
  rw [abs_lt]
  constructor <;> linarith

theorem abs_sq_sub_sq_le_mul_abs_sub (a b : ℝ) : |a ^ 2 - b ^ 2| ≤ (|a| + |b|) * |a - b| := by
  have h : a^2 - b^2 = (a+b)*(a-b) := by ring
  rw [h, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  first
    | exact abs_add_le a b
    | exact abs_add a b

theorem abs_mul_sub_mul_le_abs_mul_add (a b c d : ℝ) : |a * b - c * d| ≤ |a| * |b - d| + |d| * |a - c| := by
  have h : a*b - c*d = a*(b-d) + d*(a-c) := by ring
  rw [h]
  have h2 : |a*(b-d) + d*(a-c)| ≤ |a*(b-d)| + |d*(a-c)| := by
    first
      | exact abs_add_le _ _
      | exact abs_add _ _
  rw [abs_mul, abs_mul] at h2
  exact h2

theorem min_le_sqrt_mul_le_max (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : min a b ≤ Real.sqrt (a * b) ∧ Real.sqrt (a * b) ≤ max a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor
    · calc a = Real.sqrt (a*a) := (Real.sqrt_mul_self ha).symm
        _ ≤ Real.sqrt (a*b) := Real.sqrt_le_sqrt (by nlinarith)
    · calc Real.sqrt (a*b) ≤ Real.sqrt (b*b) := Real.sqrt_le_sqrt (by nlinarith)
        _ = b := Real.sqrt_mul_self hb
  · rw [min_eq_right h, max_eq_left h]
    constructor
    · calc b = Real.sqrt (b*b) := (Real.sqrt_mul_self hb).symm
        _ ≤ Real.sqrt (a*b) := Real.sqrt_le_sqrt (by nlinarith)
    · calc Real.sqrt (a*b) ≤ Real.sqrt (a*a) := Real.sqrt_le_sqrt (by nlinarith)
        _ = a := Real.sqrt_mul_self ha

theorem convex_combination_between_min_max (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : min a b ≤ t * a + (1 - t) * b ∧ t * a + (1 - t) * b ≤ max a b := by
  have ht : 0 ≤ 1 - t := by linarith
  have h1a : min a b ≤ a := min_le_left a b
  have h1b : min a b ≤ b := min_le_right a b
  have h2a : a ≤ max a b := le_max_left a b
  have h2b : b ≤ max a b := le_max_right a b
  have p1 := mul_le_mul_of_nonneg_left h1a h0
  have p2 := mul_le_mul_of_nonneg_left h1b ht
  have p3 := mul_le_mul_of_nonneg_left h2a h0
  have p4 := mul_le_mul_of_nonneg_left h2b ht
  constructor
  · nlinarith
  · nlinarith

theorem sq_le_four_mul_mul_of_nonneg_quadratic (a b c : ℝ) (ha : 0 < a) (h : ∀ x : ℝ, 0 ≤ a * x ^ 2 + b * x + c) : b ^ 2 ≤ 4 * a * c := by
  have ha' : a ≠ 0 := ne_of_gt ha
  have h1 := h (-b/(2*a))
  have h2 : a * (-b/(2*a))^2 + b * (-b/(2*a)) + c = (4*a*c - b^2)/(4*a) := by
    field_simp <;> ring
  rw [h2] at h1
  have h3 : 0 ≤ 4*a*c - b^2 := by
    by_contra hn
    push_neg at hn
    have : (4*a*c - b^2)/(4*a) < 0 := div_neg_of_neg_of_pos hn (by linarith)
    linarith
  linarith

theorem four_mul_mul_le_sq_of_quadratic_root (a b c x : ℝ) (h : a * x ^ 2 + b * x + c = 0) : 4 * a * c ≤ b ^ 2 := by
  have h2 : a * (a * x ^ 2 + b * x + c) = 0 := by rw [h]; ring
  nlinarith [sq_nonneg (2 * a * x + b), h2]

theorem two_mul_sum_le_sum_sq_add_three (a b c : ℝ) : 2 * (a + b + c) ≤ a ^ 2 + b ^ 2 + c ^ 2 + 3 := by
  nlinarith [sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg (c - 1)]

theorem one_le_sq_add_inv_sq_add_one (x : ℝ) : 1 ≤ x ^ 2 + 1 / (x ^ 2 + 1) := by
  have h : 0 < x^2 + 1 := by positivity
  have h2 : 1 - x^2 ≤ 1/(x^2+1) := by
    rw [le_div_iff₀ h]
    nlinarith [sq_nonneg (x^2)]
  linarith

theorem mul_mul_sum_le_sum_sq_mul_sq (a b c : ℝ) : a * b * c * (a + b + c) ≤ a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2 := by
  nlinarith [sq_nonneg (a*b - b*c), sq_nonneg (b*c - c*a), sq_nonneg (c*a - a*b)]

theorem eight_mul_sum_mul_pairs_le_nine_mul_prod_add (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 8 * (a + b + c) * (a * b + b * c + c * a) ≤ 9 * ((a + b) * (b + c) * (c + a)) := by
  nlinarith [mul_nonneg ha (sq_nonneg (b-c)), mul_nonneg hb (sq_nonneg (c-a)), mul_nonneg hc (sq_nonneg (a-b))]

theorem div_le_add_div_add_of_le (a b c : ℝ) (ha : 0 < a) (hab : a ≤ b) (hc : 0 ≤ c) : a / b ≤ (a + c) / (b + c) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hbc : 0 < b + c := by linarith
  rw [div_le_div_iff₀ hb hbc]
  nlinarith [mul_nonneg hc (sub_nonneg.2 hab)]

theorem geom_sum_le_card_mul_pow_of_one_le (x : ℝ) (hx : 1 ≤ x) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ (n : ℝ) * x ^ n := by
  have h : ∑ i ∈ Finset.range n, x ^ i ≤ (Finset.range n).card • (x ^ n) := by
    apply Finset.sum_le_card_nsmul
    intro i hi
    exact pow_le_pow_right₀ hx (Finset.mem_range.mp hi).le
  rw [Finset.card_range, nsmul_eq_mul] at h
  exact h

theorem gcd_sq_le_mul_nat (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : (Nat.gcd a b) ^ 2 ≤ a * b := by
  have h1 : Nat.gcd a b ≤ a := Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)
  have h2 : Nat.gcd a b ≤ b := Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)
  calc (Nat.gcd a b) ^ 2 = Nat.gcd a b * Nat.gcd a b := by ring
    _ ≤ a * b := Nat.mul_le_mul h1 h2

theorem sqrt_three_mul_pairs_le_sum (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : Real.sqrt (3 * (a * b + b * c + c * a)) ≤ a + b + c := by
  rw [Real.sqrt_le_iff]
  constructor
  · linarith
  · nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]

theorem sin_sq_mul_cos_sq_le_quarter (x : ℝ) : Real.sin x ^ 2 * Real.cos x ^ 2 ≤ 1 / 4 := by
  have h := Real.sin_sq_add_cos_sq x
  have h2 : (Real.sin x ^ 2 + Real.cos x ^ 2) ^ 2 = 1 := by
    rw [h]; norm_num
  nlinarith [sq_nonneg (Real.sin x ^ 2 - Real.cos x ^ 2), h2]

theorem cos_mul_cos_add_sin_mul_sin_le_one (x y : ℝ) : Real.cos x * Real.cos y + Real.sin x * Real.sin y ≤ 1 := by
  rw [← Real.cos_sub]
  exact Real.cos_le_one _

theorem wallis_product_sq_le_inv (n : ℕ) : (∏ i ∈ Finset.range n, ((2 * (i : ℝ) + 1) / (2 * (i : ℝ) + 2))) ^ 2 ≤ 1 / (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_pow]
    have h1 : (0:ℝ) < 2*(k:ℝ)+1 := by positivity
    have h2 : (0:ℝ) < 2*(k:ℝ)+2 := by positivity
    have step : (∏ i ∈ Finset.range k, ((2 * (i : ℝ) + 1) / (2 * (i : ℝ) + 2))) ^ 2 * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 ≤ 1 / (2 * (k : ℝ) + 1) * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 :=
      mul_le_mul_of_nonneg_right ih (sq_nonneg _)
    have eq : 1 / (2 * (k : ℝ) + 1) * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 = (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) ^ 2 := by
      field_simp <;> ring_nf
    have key : (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) ^ 2 ≤ 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc _ ≤ _ := step
      _ = _ := eq
      _ ≤ _ := key

theorem abs_mul_sub_two_lt_one (x y : ℝ) (hx : |x - 1| < 1 / 4) (hy : |y - 2| < 1 / 4) : |x * y - 2| < 1 := by
  rw [abs_lt] at hx hy
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  rw [abs_lt]
  constructor
  · nlinarith [mul_pos (by linarith : (0:ℝ) < x - 1 + 1/4) (by linarith : (0:ℝ) < y - 2 + 1/4)]
  · nlinarith [mul_pos (by linarith : (0:ℝ) < 1/4 - (x - 1)) (by linarith : (0:ℝ) < y - 2 + 1/4)]

theorem one_sub_exp_neg_le_self (x : ℝ) : 1 - Real.exp (-x) ≤ x := by
  have h := Real.add_one_le_exp (-x)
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

theorem log_add_le_log_add_log_of_two_le (a b : ℝ) (ha : 2 ≤ a) (hb : 2 ≤ b) : Real.log (a + b) ≤ Real.log a + Real.log b := by
  have ha0 : a ≠ 0 := by intro h; rw [h] at ha; norm_num at ha
  have hb0 : b ≠ 0 := by intro h; rw [h] at hb; norm_num at hb
  rw [← Real.log_mul ha0 hb0]
  apply Real.log_le_log
  · linarith
  · nlinarith

theorem sq_le_factorial_of_four_le (n : ℕ) (h : 4 ≤ n) : n ^ 2 ≤ n.factorial := by
  induction n, h using Nat.le_induction with
  | base => first | decide | norm_num [Nat.factorial]
  | succ n hn ih =>
    rw [Nat.factorial_succ]
    have h1 : n + 1 ≤ n ^ 2 := by nlinarith
    have h2 : n + 1 ≤ n.factorial := le_trans h1 ih
    calc (n+1)^2 = (n+1)*(n+1) := by ring
      _ ≤ (n+1) * n.factorial := Nat.mul_le_mul_left _ h2

theorem mul_two_pow_le_four_pow (n : ℕ) : n * 2 ^ n ≤ 4 ^ n := by
  have h : ∀ m : ℕ, m ≤ 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have : 0 < 2 ^ k := by positivity
      linarith
  calc n * 2 ^ n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ (h n)
    _ = 4 ^ n := by rw [← mul_pow]; norm_num

theorem half_le_div_succ_of_one_le (n : ℕ) (hn : 1 ≤ n) : (1 : ℝ) / 2 ≤ (n : ℝ) / ((n : ℝ) + 1) := by
  have h : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  rw [le_div_iff₀ hpos]
  linarith

theorem sum_inv_odd_prod_le_half (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 3)) ≤ 1 / 2 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, (1 : ℝ) / ((2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 3)) = (m : ℝ) / (2 * m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h1 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h2 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      have h3 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
      have h4 : (2 * ((k : ℝ) + 1) + 1) ≠ 0 := by positivity
      field_simp
      ring
  rw [h n]
  have h1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem sum_mul_succ_le_cube_div_three (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) * ((i : ℝ) + 1) ≤ (n : ℝ) ^ 3 / 3 := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, (i:ℝ)*((i:ℝ)+1) = ((n:ℝ)^3 - n)/3 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [h]
  have : (0:ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem abs_sum_sub_sum_le_sum_abs_sub (a b : ℕ → ℝ) (n : ℕ) : |∑ i ∈ Finset.range n, a i - ∑ i ∈ Finset.range n, b i| ≤ ∑ i ∈ Finset.range n, |a i - b i| := by
  have h : ∑ i ∈ Finset.range n, a i - ∑ i ∈ Finset.range n, b i = ∑ i ∈ Finset.range n, (a i - b i) := by
    rw [Finset.sum_sub_distrib]
  rw [h]
  exact Finset.abs_sum_le_sum_abs _ _

theorem max_sq_le_sq_add_sq (a b : ℝ) : max a b ^ 2 ≤ a ^ 2 + b ^ 2 := by
  rcases max_choice a b with h | h <;> rw [h] <;> nlinarith [sq_nonneg a, sq_nonneg b]

theorem pow_four_le_sq_of_abs_le_one (x : ℝ) (h : |x| ≤ 1) : x ^ 4 ≤ x ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have h4 : x ^ 2 ≤ 1 := by nlinarith
  have h3 : 0 ≤ x ^ 2 * (1 - x ^ 2) := mul_nonneg (sq_nonneg x) (by linarith)
  nlinarith [h3]

theorem sq_mul_one_sub_sq_le_quarter (x : ℝ) : x ^ 2 * (1 - x ^ 2) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (x^2 - 1/2)]

theorem sq_mul_sub_mul_le_sum_sq_mul_sum_sq (a b c d : ℝ) : (a * c - b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a * d + b * c)]

theorem sum_le_cyclic_sq_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a + b + c ≤ a ^ 2 / b + b ^ 2 / c + c ^ 2 / a := by
  have h1 : ∀ x y : ℝ, 0 < y → 2*x - y ≤ x^2/y := by
    intro x y hy
    rw [le_div_iff₀ hy]
    nlinarith [sq_nonneg (x-y)]
  linarith [h1 a b hb, h1 b c hc, h1 c a ha]

theorem sq_sub_le_two_mul_sq_add_sq (a b : ℝ) : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a + b)]

theorem sq_sub_mul_add_sq_nonneg (a b : ℝ) : 0 ≤ a ^ 2 - a * b + b ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]

theorem add_sq_le_sq_add_one_mul_sq_add_one (a b : ℝ) : (a + b) ^ 2 ≤ (a ^ 2 + 1) * (b ^ 2 + 1) := by
  nlinarith [sq_nonneg (a*b - 1)]

theorem nine_mul_prod_le_sum_mul_pairs (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 9 * (a * b * c) ≤ (a + b + c) * (a * b + b * c + c * a) := by
  nlinarith [mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (c - a)), mul_nonneg hc (sq_nonneg (a - b))]

theorem nine_div_sum_le_sum_inv (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 9 / (a + b + c) ≤ 1 / a + 1 / b + 1 / c := by
  have key : 1 / a + 1 / b + 1 / c - 9 / (a + b + c)
      = (a * (b - c)^2 + b * (a - c)^2 + c * (a - b)^2) / (a * b * c * (a + b + c)) := by
    field_simp
    ring
  have h : 0 ≤ (a * (b - c)^2 + b * (a - c)^2 + c * (a - b)^2) / (a * b * c * (a + b + c)) := by
    positivity
  linarith

theorem two_le_add_of_mul_eq_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a * b = 1) : 2 ≤ a + b := by
  by_contra hlt
  push_neg at hlt
  nlinarith [sq_nonneg (a - b), mul_pos (sub_pos.mpr hlt) (add_pos ha hb)]

theorem mul_sum_le_third_of_sum_eq_one (a b c : ℝ) (h : a + b + c = 1) : a * b + b * c + c * a ≤ 1 / 3 := by
  have hc : c = 1 - a - b := by linarith
  subst hc
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + 2*b - 1), sq_nonneg (2*a + b - 1)]

theorem half_le_sq_add_sq_of_add_eq_one (a b : ℝ) (h : a + b = 1) : 1 / 2 ≤ a ^ 2 + b ^ 2 := by
  have hb : b = 1 - a := by linarith
  rw [hb]
  nlinarith [sq_nonneg (a - 1/2)]

theorem add_le_sqrt_two_of_sq_add_sq_eq_one (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : x + y ≤ Real.sqrt 2 := by
  have h2 : (x + y) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (x - y)]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt h2)

theorem cube_mul_one_sub_le (x : ℝ) : x ^ 3 * (1 - x) ≤ 27 / 256 := by
  have h : 0 ≤ x^2 + x/2 + 3/16 := by nlinarith [sq_nonneg (x + 1/4)]
  nlinarith [mul_nonneg (sq_nonneg (x - 3/4)) h]

theorem div_one_add_sq_le_quarter (x : ℝ) (hx : 0 ≤ x) : x / (1 + x) ^ 2 ≤ 1 / 4 := by
  have h : 0 < (1 + x) ^ 2 := by positivity
  rw [div_le_iff₀ h]
  nlinarith [sq_nonneg (1 - x)]

theorem sqrt_succ_le_sqrt_add_one (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (x + 1) ≤ Real.sqrt x + 1 := by
  rw [Real.sqrt_le_iff]
  have h1 := Real.sq_sqrt hx
  have h2 := Real.sqrt_nonneg x
  constructor
  · linarith
  · nlinarith

theorem log_succ_le_self_nat (n : ℕ) : Real.log ((n : ℝ) + 1) ≤ (n : ℝ) := by
  have h : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have := Real.log_le_sub_one_of_pos h
  linarith

theorem log_factorial_le_mul_log (n : ℕ) : Real.log ((n.factorial : ℕ) : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp
  · have h : ((n.factorial : ℕ) : ℝ) ≤ (n : ℝ) ^ n := by
      exact_mod_cast Nat.factorial_le_pow n
    have hp : (0 : ℝ) < ((n.factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_pos n
    calc Real.log ((n.factorial : ℕ) : ℝ) ≤ Real.log ((n : ℝ) ^ n) := Real.log_le_log hp h
      _ = (n : ℝ) * Real.log (n : ℝ) := by rw [Real.log_pow]

theorem one_add_mul_one_add_le_exp_add (a b : ℝ) (ha : -1 ≤ a) (hb : -1 ≤ b) : (1 + a) * (1 + b) ≤ Real.exp (a + b) := by
  rw [Real.exp_add]
  have h1 := Real.add_one_le_exp a
  have h2 := Real.add_one_le_exp b
  exact mul_le_mul (by linarith) (by linarith) (by linarith) (Real.exp_pos a).le

theorem two_mul_fib_le_fib_add_two (n : ℕ) : 2 * Nat.fib n ≤ Nat.fib (n + 2) := by
  rw [Nat.fib_add_two]
  have h : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_mono (Nat.le_succ n)
  omega

theorem two_pow_add_le_three_pow (n : ℕ) : 2 ^ n + n ≤ 3 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : 0 < 2 ^ k := by positivity
    rw [pow_succ, pow_succ]
    omega

theorem mul_add_mul_sq_le_nat (a b c d : ℕ) : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  zify
  nlinarith [sq_nonneg ((a:ℤ)*d - (b:ℤ)*c)]

theorem add_four_div_ge_four (x : ℝ) (hx : 0 < x) : 4 ≤ x + 4 / x := by
  have h : 4 - x ≤ 4 / x := by
    rw [le_div_iff₀ hx]
    nlinarith [sq_nonneg (x - 2)]
  linarith

theorem sq_add_two_div_ge_three (x : ℝ) (hx : 0 < x) : 3 ≤ x ^ 2 + 2 / x := by
  have h : 3 - x ^ 2 ≤ 2 / x := by
    rw [le_div_iff₀ hx]
    nlinarith [mul_nonneg (sq_nonneg (x-1)) (by linarith : (0:ℝ) ≤ x+2)]
  linarith

theorem titu_three_terms (a b c x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (a + b + c) ^ 2 / (x + y + z) ≤ a ^ 2 / x + b ^ 2 / y + c ^ 2 / z := by
  rw [div_add_div _ _ hx.ne' hy.ne', div_add_div _ _ (by positivity) hz.ne', div_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hz.le (sq_nonneg (a*y-b*x)), mul_nonneg hx.le (sq_nonneg (b*z-c*y)), mul_nonneg hy.le (sq_nonneg (a*z-c*x))]

theorem avg_three_le_sqrt_avg_sq (a b c : ℝ) : (a + b + c) / 3 ≤ Real.sqrt ((a ^ 2 + b ^ 2 + c ^ 2) / 3) := by
  have h : ((a + b + c) / 3) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) / 3 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt h)

theorem cube_avg_le_avg_cube (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : ((a + b) / 2) ^ 3 ≤ (a ^ 3 + b ^ 3) / 2 := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a-b))]

theorem avg_log_three_le_log_avg (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : (Real.log a + Real.log b + Real.log c) / 3 ≤ Real.log ((a + b + c) / 3) := by
  have hm : 0 < (a + b + c) / 3 := by positivity
  have key : a / ((a + b + c) / 3) + b / ((a + b + c) / 3) + c / ((a + b + c) / 3) = 3 := by
    rw [← add_div, ← add_div, div_eq_iff hm.ne']
    ring
  have h1 := Real.log_le_sub_one_of_pos (div_pos ha hm)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hb hm)
  have h3 := Real.log_le_sub_one_of_pos (div_pos hc hm)
  rw [Real.log_div ha.ne' hm.ne'] at h1
  rw [Real.log_div hb.ne' hm.ne'] at h2
  rw [Real.log_div hc.ne' hm.ne'] at h3
  linarith

theorem harmonic_mean_le_arithmetic_mean (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 * a * b / (a + b) ≤ (a + b) / 2 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a - b)]

theorem left_le_harmonic_le_right (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) : a ≤ 2 * a * b / (a + b) ∧ 2 * a * b / (a + b) ≤ b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hs : 0 < a + b := by linarith
  constructor
  · rw [le_div_iff₀ hs]
    nlinarith [mul_nonneg ha.le (sub_nonneg.2 hab)]
  · rw [div_le_iff₀ hs]
    nlinarith [mul_nonneg hb.le (sub_nonneg.2 hab)]

theorem sqrt_mul_le_sqrt_avg_sq (a b : ℝ) : Real.sqrt (a * b) ≤ Real.sqrt ((a ^ 2 + b ^ 2) / 2) := by
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg (a - b)]

theorem pos_add_sqrt_sq_add_one (x : ℝ) : 0 < x + Real.sqrt (x ^ 2 + 1) := by
  have hs : Real.sqrt (x ^ 2 + 1) ^ 2 = x ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hnn : 0 ≤ Real.sqrt (x ^ 2 + 1) := Real.sqrt_nonneg _
  by_contra h
  push_neg at h
  have h1 : 0 ≤ -x - Real.sqrt (x ^ 2 + 1) := by linarith
  have h2 : 0 ≤ -x := by linarith
  nlinarith [mul_nonneg h1 hnn, mul_nonneg h1 h2]

theorem sqrt_two_add_sqrt_three_lt_sqrt_ten : Real.sqrt 2 + Real.sqrt 3 < Real.sqrt 10 := by
  have ha : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hb : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : (Real.sqrt 2 * Real.sqrt 3) ^ 2 = 6 := by
    rw [mul_pow, ha, hb]; norm_num
  have hab : Real.sqrt 2 * Real.sqrt 3 < 5 / 2 := by
    by_contra h
    push_neg at h
    nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 5/2) h]
  rw [Real.lt_sqrt (by positivity)]
  nlinarith

theorem choose_three_mul_six_le_cube (n : ℕ) : n.choose 3 * 6 ≤ n ^ 3 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  have h2 := Nat.descFactorial_le_pow n 3
  have h3 : Nat.factorial 3 = 6 := by decide
  rw [h3] at h
  omega

theorem choose_le_choose_succ (n k : ℕ) : n.choose k ≤ (n + 1).choose k := by
  cases k with
  | zero => simp
  | succ j =>
    rw [Nat.choose_succ_succ]
    exact Nat.le_add_left _ _

theorem one_add_add_choose_two_le_two_pow (n : ℕ) : 1 + n + n.choose 2 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : (k+1).choose 2 = k + k.choose 2 := by
      simpa using Nat.choose_succ_succ' k 1
    have h2 : k < 2^k := by
      first
        | exact Nat.lt_two_pow_self
        | exact Nat.lt_two_pow k
        | exact Nat.lt_pow_self (by norm_num)
    rw [h1, pow_succ]
    omega

theorem lcm_le_mul_nat (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : Nat.lcm a b ≤ a * b := by
  show a * b / Nat.gcd a b ≤ a * b
  exact Nat.div_le_self _ _

theorem div_two_add_div_three_add_div_six_le (n : ℕ) : n / 2 + n / 3 + n / 6 ≤ n := by
  omega

theorem floor_sub_le_floor_sub_floor (x y : ℝ) : Int.floor (x - y) ≤ Int.floor x - Int.floor y := by
  have h1 := Int.lt_floor_add_one x
  have h2 := Int.floor_le y
  have h3 := Int.floor_le (x - y)
  have h4 : ((Int.floor (x - y) : ℤ) : ℝ) < ((Int.floor x - Int.floor y + 1 : ℤ) : ℝ) := by
    push_cast
    linarith
  have h5 : Int.floor (x - y) < Int.floor x - Int.floor y + 1 := by
    exact_mod_cast h4
  omega

theorem floor_sub_floor_le_floor_sub_add_one (x y : ℝ) : Int.floor x - Int.floor y ≤ Int.floor (x - y) + 1 := by
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one y
  have h3 : ((⌊x⌋ - ⌊y⌋ - 1 : ℤ) : ℝ) ≤ x - y := by
    push_cast
    linarith
  have h4 := Int.le_floor.mpr h3
  omega

theorem fract_add_le_fract_add_fract (x y : ℝ) : Int.fract (x + y) ≤ Int.fract x + Int.fract y := by
  unfold Int.fract
  have h : ⌊x⌋ + ⌊y⌋ ≤ ⌊x + y⌋ := by
    apply Int.le_floor.mpr
    push_cast
    exact add_le_add (Int.floor_le x) (Int.floor_le y)
  have h2 : ((⌊x⌋ : ℝ) + (⌊y⌋ : ℝ)) ≤ (⌊x + y⌋ : ℝ) := by
    exact_mod_cast h
  linarith

theorem two_mul_floor_le_floor_two_mul (x : ℝ) : 2 * Int.floor x ≤ Int.floor (2 * x) := by
  rw [Int.le_floor]
  push_cast
  linarith [Int.floor_le x]

theorem two_mul_floor_half_le_floor (x : ℝ) : 2 * Int.floor (x / 2) ≤ Int.floor x := by
  apply Int.le_floor.mpr
  push_cast
  have := Int.floor_le (x / 2)
  linarith

theorem abs_add_abs_le_abs_add_add_abs_sub (a b : ℝ) : |a| + |b| ≤ |a + b| + |a - b| := by
  rcases abs_cases a with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
  rcases abs_cases b with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
  rcases abs_cases (a + b) with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
  rcases abs_cases (a - b) with ⟨h4, h4'⟩ | ⟨h4, h4'⟩ <;>
  linarith

theorem max_le_abs_add_abs (a b : ℝ) : max a b ≤ |a| + |b| := by
  apply max_le
  · have h1 := le_abs_self a
    have h2 := abs_nonneg b
    linarith
  · have h1 := le_abs_self b
    have h2 := abs_nonneg a
    linarith

theorem abs_cube_sub_eight_le (x : ℝ) (h : |x - 2| < 1) : |x ^ 3 - 8| ≤ 19 * |x - 2| := by
  have h1 := abs_lt.mp h
  obtain ⟨ha, hb⟩ := h1
  have hq0 : 0 ≤ x ^ 2 + 2 * x + 4 := by nlinarith [sq_nonneg x]
  have hq1 : x ^ 2 + 2 * x + 4 ≤ 19 := by nlinarith
  have e : x ^ 3 - 8 = (x - 2) * (x ^ 2 + 2 * x + 4) := by ring
  rw [e, abs_mul, abs_of_nonneg hq0]
  have := mul_le_mul_of_nonneg_left hq1 (abs_nonneg (x - 2))
  linarith

theorem abs_inv_lt_two_of_half_lt_abs (x : ℝ) (h : 1 / 2 < |x|) : |1 / x| < 2 := by
  have hpos : 0 < |x| := lt_trans (by norm_num) h
  rw [abs_div, abs_one, div_lt_iff₀ hpos]
  linarith

theorem cube_le_cube_of_le (x y : ℝ) (h : x ≤ y) : x ^ 3 ≤ y ^ 3 := by
  have h1 : 0 ≤ y - x := sub_nonneg.mpr h
  have h2 : 0 ≤ x^2 + x*y + y^2 := by
    nlinarith [sq_nonneg (x+y), sq_nonneg x, sq_nonneg y]
  have h3 := mul_nonneg h1 h2
  nlinarith [h3]

theorem sum_inv_cube_le_five_quarters (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ^ 3 ≤ 5 / 4 := by
  have key : ∀ n : ℕ, 1 ≤ n → ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ^ 3 ≤ 5 / 4 - 1 / (2 * (n:ℝ) * ((n:ℝ) + 1)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num [Finset.sum_range_succ]
    | succ n hn ih =>
      rw [Finset.sum_range_succ]
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      have hpos : (0:ℝ) < n := by linarith
      have e : 1/(2*(n:ℝ)*((n:ℝ)+1)) - 1/(2*((n:ℝ)+1)*((n:ℝ)+1+1)) = 1/((n:ℝ)*((n:ℝ)+1)*((n:ℝ)+2)) := by
        field_simp
        ring
      have h2 : 1/((n:ℝ)+1)^3 ≤ 1/((n:ℝ)*((n:ℝ)+1)*((n:ℝ)+2)) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      push_cast
      linarith
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    norm_num
  · have k := key n h
    have hp : (0:ℝ) < n := by exact_mod_cast h
    have : 0 ≤ 1 / (2 * (n:ℝ) * ((n:ℝ) + 1)) := by positivity
    linarith

theorem half_le_prod_one_sub_inv_sq (n : ℕ) : (1 : ℝ) / 2 ≤ ∏ i ∈ Finset.range n, (1 - 1 / ((i : ℝ) + 2) ^ 2) := by
  have h : ∀ n : ℕ, ∏ i ∈ Finset.range n, (1 - 1 / ((i : ℝ) + 2) ^ 2) = ((n:ℝ)+2)/(2*((n:ℝ)+1)) := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.prod_range_succ, ih]
      push_cast
      have h1 : (k:ℝ)+1 ≠ 0 := by positivity
      have h2 : (k:ℝ)+2 ≠ 0 := by positivity
      have h3 : (k:ℝ)+1+1 ≠ 0 := by positivity
      have h4 : (k:ℝ)+1+2 ≠ 0 := by positivity
      field_simp
      ring
  rw [h n]
  have hn : (0:ℝ) ≤ (n:ℝ) := n.cast_nonneg
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

theorem pow_mul_one_sub_le_inv_succ (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : x ^ n * (1 - x) ≤ 1 / ((n : ℝ) + 1) := by
  have h1x : 0 ≤ 1 - x := by linarith
  have hg := geom_sum_mul_neg x (n+1)
  have hs : ∑ i ∈ Finset.range (n+1), x^n ≤ ∑ i ∈ Finset.range (n+1), x^i :=
    Finset.sum_le_sum (fun i hi => pow_le_pow_of_le_one h0 h1 (by have := Finset.mem_range.mp hi; omega))
  have hc : ∑ i ∈ Finset.range (n+1), x^n = ((n:ℝ)+1) * x^n := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  rw [hc] at hs
  have hm := mul_le_mul_of_nonneg_right hs h1x
  have hp : 0 ≤ x^(n+1) := pow_nonneg h0 _
  rw [le_div_iff₀ (by positivity)]
  nlinarith [hm, hg, hp]

theorem abs_sum_le_card_mul (a : ℕ → ℝ) (M : ℝ) (h : ∀ i, |a i| ≤ M) (n : ℕ) : |∑ i ∈ Finset.range n, a i| ≤ (n : ℝ) * M := by
  calc |∑ i ∈ Finset.range n, a i| ≤ ∑ i ∈ Finset.range n, |a i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ (Finset.range n).card • M := Finset.sum_le_card_nsmul _ _ _ (fun i _ => h i)
    _ = (n : ℝ) * M := by simp

theorem pow_four_div_four_le_sum_cubes (n : ℕ) : (n : ℝ) ^ 4 / 4 ≤ ∑ i ∈ Finset.range (n + 1), (i : ℝ) ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hk : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
    push_cast
    nlinarith [ih, hk, sq_nonneg (k:ℝ), mul_nonneg hk hk]

theorem one_add_le_one_add_div_pow (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : 1 ≤ n) : 1 + x ≤ (1 + x / (n : ℝ)) ^ n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha : (-2 : ℝ) ≤ x / (n : ℝ) := by
    have : 0 ≤ x / (n : ℝ) := by positivity
    linarith
  have h := one_add_mul_le_pow ha n
  have e : (n : ℝ) * (x / (n : ℝ)) = x := by field_simp
  rw [e] at h
  exact h

theorem two_le_pow_add_inv_pow (x : ℝ) (hx : 0 < x) (n : ℕ) : 2 ≤ x ^ n + 1 / x ^ n := by
  have hy : 0 < x ^ n := pow_pos hx n
  generalize x ^ n = y at hy
  have ht : 0 < 1 / y := by positivity
  have h : y * (1 / y) = 1 := by field_simp
  generalize 1 / y = t at ht h
  by_contra hc
  push_neg at hc
  nlinarith [mul_self_nonneg (y - t), mul_pos hy ht]

end Inequalities
