import Mathlib

namespace Inequalities

theorem am_gm_two_sqrt (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a * b) ≤ (a + b) / 2 := by
  rw [Real.sqrt_le_iff]
  constructor
  · linarith
  · nlinarith [sq_nonneg (a - b)]

theorem sum_mul_le_sum_sq_three (a b c : ℝ) : a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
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

theorem cube_add_ge_mixed (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b + a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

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

theorem mul_one_sub_le_quarter (x : ℝ) : x * (1 - x) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (x - 1/2)]

theorem nat_factorial_le_pow_self (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, pow_succ]
    have h : m ^ m ≤ (m+1) ^ m := Nat.pow_le_pow_left (Nat.le_succ m) m
    calc (m+1) * m.factorial ≤ (m+1) * (m+1)^m := Nat.mul_le_mul_left _ (ih.trans h)
      _ = (m+1)^m * (m+1) := Nat.mul_comm _ _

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

theorem two_mul_abs_le_abs_add_add_abs_sub (a b : ℝ) : 2 * |a| ≤ |a + b| + |a - b| := by
  have h := abs_add_le (a + b) (a - b)
  have e : (a + b) + (a - b) = 2 * a := by ring
  rw [e, abs_mul, abs_two] at h
  exact h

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

theorem three_mul_prod_le_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 3 * a * b * c ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  have h : a^3+b^3+c^3 - 3*a*b*c = (a+b+c)*((a-b)^2+(b-c)^2+(c-a)^2)/2 := by ring
  have h2 : 0 ≤ (a+b+c)*((a-b)^2+(b-c)^2+(c-a)^2)/2 := by
    apply div_nonneg
    · apply mul_nonneg
      · linarith
      · positivity
    · norm_num
  linarith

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

theorem four_mul_le_sq_add_real (a b : ℝ) : 4 * a * b ≤ (a + b) ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem mul_mul_sum_le_fourth_pow_sum (a b c : ℝ) : a * b * c * (a + b + c) ≤ a ^ 4 + b ^ 4 + c ^ 4 := by
  nlinarith [sq_nonneg (a^2 - b^2), sq_nonneg (b^2 - c^2), sq_nonneg (c^2 - a^2), sq_nonneg (a*b - b*c), sq_nonneg (b*c - c*a), sq_nonneg (c*a - a*b)]

theorem eight_mul_le_prod_add_pairs (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 8 * a * b * c ≤ (a + b) * (b + c) * (c + a) := by
  nlinarith [mul_nonneg ha (sq_nonneg (b-c)), mul_nonneg hb (sq_nonneg (c-a)), mul_nonneg hc (sq_nonneg (a-b))]

theorem div_le_add_div_add_of_le (a b c : ℝ) (hb : 0 < b) (hc : 0 ≤ c) (hab : a ≤ b) : a / b ≤ (a + c) / (b + c) := by
  rw [div_le_div_iff₀ hb (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hab hc]

theorem one_sub_le_inv_one_add (x : ℝ) (hx : -1 < x) : 1 - x ≤ 1 / (1 + x) := by
  have h : 0 < 1 + x := by linarith
  rw [le_div_iff₀ h]
  nlinarith [sq_nonneg x]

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

theorem sum_mul_le_third_of_sum_eq_one (a b c : ℝ) (h : a + b + c = 1) : a * b + b * c + c * a ≤ 1 / 3 := by
  have hc : c = 1 - a - b := by linarith
  subst hc
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - (1 - a - b)), sq_nonneg ((1 - a - b) - a)]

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

theorem nat_choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases h : k ≤ n
  · have h1 := Nat.sum_range_choose n
    rw [← h1]
    exact Finset.single_le_sum (f := fun i => n.choose i) (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  · push_neg at h
    rw [Nat.choose_eq_zero_of_lt h]
    exact Nat.zero_le _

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

theorem rearrangement_two_terms (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : a * d + b * c ≤ a * c + b * d := by
  nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hcd)]

theorem sqrt_two_lt_three_halves : Real.sqrt 2 < 3 / 2 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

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

theorem eight_ninths_mul_le_prod_add_pairs (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 8 / 9 * ((a + b + c) * (a * b + b * c + c * a)) ≤ (a + b) * (b + c) * (c + a) := by
  nlinarith [mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (c - a)), mul_nonneg hc (sq_nonneg (a - b))]

theorem abs_add_abs_le_abs_add_add_abs_sub (a b : ℝ) : |a| + |b| ≤ |a + b| + |a - b| := by
  rcases abs_cases a with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
  rcases abs_cases b with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
  rcases abs_cases (a + b) with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
  rcases abs_cases (a - b) with ⟨h4, h4'⟩ | ⟨h4, h4'⟩ <;>
  linarith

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

theorem mul_exp_neg_le_exp_neg_one (x : ℝ) : x * Real.exp (-x) ≤ Real.exp (-1) := by
  have h := Real.add_one_le_exp (x - 1)
  have h2 : Real.exp (-1) = Real.exp (x - 1) * Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : x ≤ Real.exp (x - 1) := by linarith
  rw [h2]
  exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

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

theorem pow_midpoint_le_midpoint_pow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : ((a + b) / 2) ^ n ≤ (a ^ n + b ^ n) / 2 := by
  have h := (convexOn_pow n).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1/2:ℝ) + 1/2 = 1 by norm_num)
  have h2 : ((1/2:ℝ)*a + (1/2)*b)^n ≤ (1/2)*a^n + (1/2)*b^n := h
  have e1 : (1/2:ℝ)*a + 1/2*b = (a+b)/2 := by ring
  rw [e1] at h2
  linarith

theorem nat_sum_pow_le_pow_succ (n k : ℕ) : ∑ i ∈ Finset.range n, i ^ k ≤ n ^ (k + 1) := by
  have h := Finset.sum_le_card_nsmul (Finset.range n) (fun i => i ^ k) (n ^ k) (by
    intro i hi
    exact Nat.pow_le_pow_left (Finset.mem_range.mp hi).le k)
  simp only [Finset.card_range, smul_eq_mul] at h
  calc _ ≤ n * n ^ k := h
    _ = n ^ (k+1) := by rw [pow_succ, mul_comm]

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

theorem mul_div_add_le_quarter_add (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a * b / (a + b) ≤ (a + b) / 4 := by
  have hpos : 0 < a + b := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith [sq_nonneg (a - b)]

theorem prod_le_one_twenty_seventh_of_sum_eq_one (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) : a * b * c ≤ 1 / 27 := by
  have hc' : c = 1 - a - b := by linarith
  subst hc'
  nlinarith [mul_nonneg ha (sq_nonneg (b - (1 - a - b))), mul_nonneg hb (sq_nonneg ((1 - a - b) - a)), mul_nonneg hc (sq_nonneg (a - b)),
    mul_nonneg ha (sq_nonneg (a - b)), mul_nonneg ha (sq_nonneg ((1 - a - b) - a)),
    mul_nonneg hb (sq_nonneg (a - b)), mul_nonneg hb (sq_nonneg (b - (1 - a - b))),
    mul_nonneg hc (sq_nonneg (b - (1 - a - b))), mul_nonneg hc (sq_nonneg ((1 - a - b) - a))]

theorem abs_add_le_one_add_mul_of_abs_le_one (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a + b| ≤ 1 + a * b := by
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  apply abs_le.mpr
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha2) (sub_nonneg.mpr hb2)]

theorem one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h := Real.exp_one_lt_d9
  exact lt_trans h (by norm_num)

theorem add_inv_le_div_sq_add_div_sq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 1 / a + 1 / b ≤ a / b ^ 2 + b / a ^ 2 := by
  have h : a / b ^ 2 + b / a ^ 2 - (1 / a + 1 / b) = (a + b) * (a - b) ^ 2 / (a ^ 2 * b ^ 2) := by
    field_simp
    ring
  have h2 : 0 ≤ (a + b) * (a - b) ^ 2 / (a ^ 2 * b ^ 2) := by positivity
  linarith

theorem abs_abs_sub_abs_le_abs_add (a b : ℝ) : |(|a| - |b|)| ≤ |a + b| := by
  have h := abs_abs_sub_abs_le_abs_sub a (-b)
  rwa [abs_neg, sub_neg_eq_add] at h

theorem cube_add_le_four_mul_cube_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

theorem le_exp_sub_one (x : ℝ) : x ≤ Real.exp (x - 1) := by
  have h := Real.add_one_le_exp (x - 1)
  linarith

theorem quarter_le_sum_sq_four_of_sum_eq_one (a b c d : ℝ) (h : a + b + c + d = 1) : 1 / 4 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  nlinarith [sq_nonneg (a - 1/4), sq_nonneg (b - 1/4), sq_nonneg (c - 1/4), sq_nonneg (d - 1/4)]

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

theorem abs_sin_add_abs_cos_le_sqrt_two (x : ℝ) : |Real.sin x| + |Real.cos x| ≤ Real.sqrt 2 := by
  have h1 : |Real.sin x| ^ 2 = Real.sin x ^ 2 := sq_abs _
  have h2 : |Real.cos x| ^ 2 = Real.cos x ^ 2 := sq_abs _
  have h3 := Real.sin_sq_add_cos_sq x
  have h : (|Real.sin x| + |Real.cos x|) ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (|Real.sin x| - |Real.cos x|)]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt h)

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

theorem four_mul_le_pow_four_add_three (x : ℝ) : 4 * x ≤ x ^ 4 + 3 := by
  nlinarith [mul_nonneg (sq_nonneg (x-1)) (add_nonneg (sq_nonneg (x+1)) (by norm_num : (0:ℝ) ≤ 2))]

theorem sum_pairs_four_le_three_halves_sum_sq (a b c d : ℝ) : a * b + a * c + a * d + b * c + b * d + c * d ≤ 3 / 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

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

theorem max_le_sqrt_sq_add_sq (a b : ℝ) : max a b ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  apply max_le
  · exact le_trans (le_abs_self a) (Real.abs_le_sqrt (by nlinarith [sq_nonneg b]))
  · exact le_trans (le_abs_self b) (Real.abs_le_sqrt (by nlinarith [sq_nonneg a]))

end Inequalities
