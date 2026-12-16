import Mathlib

namespace Inequalities

theorem am_gm_two_sqrt (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a * b) ≤ (a + b) / 2 := by rw [Real.sqrt_le_iff]; constructor <;> nlinarith [sq_nonneg (a - b)]

theorem two_mul_le_sq_add_sq (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := two_mul_le_add_sq a b

theorem cauchy_two_dim (a b c d : ℝ) : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a * d - b * c)]

theorem sum_mul_le_sum_sq_three (a b c : ℝ) : a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg (2 * a - b - c), sq_nonneg (b - c)]

theorem sq_add_three_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem bernoulli_quadratic (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : 1 + (n : ℝ) * x + (n : ℝ) * ((n : ℝ) - 1) / 2 * x ^ 2 ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : (0:ℝ) ≤ (k:ℝ) * ((k:ℝ) - 1) := by
      rcases k with _ | k
      · simp
      · push_cast
        nlinarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
    push_cast
    rw [pow_succ (1 + x) k]
    nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : (0:ℝ) ≤ 1 + x), mul_nonneg h1 (pow_nonneg hx 3)]

theorem nat_sq_le_two_pow (n : ℕ) (h : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ 2 n]; nlinarith

theorem two_pow_pred_le_factorial (n : ℕ) : 2 ^ (n - 1) ≤ n.factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.factorial_succ (m+1), pow_succ] at ih ⊢
      nlinarith [Nat.zero_le (m * (m+1).factorial)]

theorem sum_inv_sq_le_two_sub_inv (n : ℕ) (hn : 1 ≤ n) : ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Finset.sum_range_succ]
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    have hk0 : (k:ℝ) ≠ 0 := hk'.ne'
    push_cast
    have h : 1/(k:ℝ) - 1/((k:ℝ)+1) = 1/((k:ℝ)*((k:ℝ)+1)) := by
      first
        | (field_simp; ring)
        | field_simp
    have h2 : 1/((k:ℝ)+1)^2 ≤ 1/((k:ℝ)*((k:ℝ)+1)) :=
      one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
    linarith

theorem sqrt_le_sum_inv_sqrt (n : ℕ) : Real.sqrt (n : ℝ) ≤ ∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 : Real.sqrt (k:ℝ) ≤ Real.sqrt ((k:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
    have hsq : Real.sqrt ((k:ℝ)+1) * Real.sqrt ((k:ℝ)+1) = (k:ℝ)+1 := Real.mul_self_sqrt (by positivity)
    have hk : Real.sqrt (k:ℝ) * Real.sqrt (k:ℝ) = k := Real.mul_self_sqrt (by positivity)
    push_cast
    have : Real.sqrt ((k:ℝ)+1) - Real.sqrt (k:ℝ) ≤ 1 / Real.sqrt ((k:ℝ)+1) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (Real.sqrt_nonneg (k:ℝ)) (sub_nonneg.2 h1)]
    linarith

theorem abs_add_three_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := abs_add_three a b c

theorem abs_mul_le_half_sq_add_sq (a b : ℝ) : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a + b), sq_nonneg (a - b)]

theorem div_one_add_sq_le_half (x : ℝ) : x / (1 + x ^ 2) ≤ 1 / 2 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x - 1)]

theorem div_add_div_ge_two (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 ≤ a / b + b / a := by
  rw [div_add_div _ _ hb.ne' ha.ne', le_div_iff₀ (mul_pos hb ha)]
  nlinarith [sq_nonneg (a - b)]

theorem add_mul_inv_add_inv_ge_four (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 ≤ (a + b) * (1 / a + 1 / b) := by
  rw [div_add_div _ _ ha.ne' hb.ne', mul_div_assoc', le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a - b)]

theorem nesbitt_inequality (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 / 2 ≤ a / (b + c) + b / (a + c) + c / (a + b) := by
  rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (add_pos ha hb).le (sq_nonneg (a - b)), mul_nonneg (add_pos hb hc).le (sq_nonneg (b - c)), mul_nonneg (add_pos ha hc).le (sq_nonneg (a - c))]

theorem one_sub_inv_le_log (x : ℝ) (hx : 0 < x) : 1 - 1 / x ≤ Real.log x := by simpa [one_div] using Real.one_sub_inv_le_log_of_pos hx

theorem sin_mul_cos_le_half (x : ℝ) : Real.sin x * Real.cos x ≤ 1 / 2 := by nlinarith [Real.sin_two_mul x, Real.sin_le_one (2 * x)]

theorem geom_sum_le_inv_one_sub (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) : ∑ i ∈ Finset.range n, r ^ i ≤ 1 / (1 - r) := by
  rw [le_div_iff₀ (sub_pos.2 h1), geom_sum_mul_neg]
  linarith [pow_nonneg h0 n]

theorem nat_four_mul_le_sq_add (a b : ℕ) : 4 * a * b ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg ((a:ℤ) - b)]

theorem nat_sum_sq_le_cube (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [Nat.zero_le n, Nat.zero_le (n^2)]

theorem one_add_inv_pow_le_exp_one (n : ℕ) (hn : 1 ≤ n) : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
  calc (1 + 1/(n:ℝ))^n ≤ (Real.exp (1/(n:ℝ)))^n :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1/(n:ℝ))]) n
    _ = Real.exp 1 := by
      rw [← Real.exp_nat_mul, mul_one_div_cancel (Nat.cast_ne_zero.2 (by omega))]

theorem convex_sq_combination (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t * a + (1 - t) * b) ^ 2 ≤ t * a ^ 2 + (1 - t) * b ^ 2 := by
  nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (a - b))]

theorem sq_mean_le_mean_sq (a b : ℝ) : ((a + b) / 2) ^ 2 ≤ (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem cube_add_ge_mixed (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b + a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by
  nlinarith [sq_nonneg (a - b)]

theorem fourth_pow_add_ge_mixed (a b : ℝ) : a ^ 3 * b + a * b ^ 3 ≤ a ^ 4 + b ^ 4 := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a+b)]

theorem am_gm_three (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : a * b * c ≤ ((a + b + c) / 3) ^ 3 := by
  nlinarith [mul_nonneg ha (sq_nonneg (a - b)), mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg ha (sq_nonneg (c - a)),
      mul_nonneg hb (sq_nonneg (a - b)), mul_nonneg hb (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (c - a)),
      mul_nonneg hc (sq_nonneg (a - b)), mul_nonneg hc (sq_nonneg (b - c)), mul_nonneg hc (sq_nonneg (c - a))]

theorem div_one_add_mono (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : a / (1 + a) ≤ b / (1 + b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem abs_div_one_add_abs_subadditive (a b : ℝ) : |a + b| / (1 + |a + b|) ≤ |a| / (1 + |a|) + |b| / (1 + |b|) := by
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [abs_add_le a b, abs_nonneg a, abs_nonneg b, abs_nonneg (a + b), mul_nonneg (abs_nonneg a) (abs_nonneg b), mul_nonneg (mul_nonneg (abs_nonneg a) (abs_nonneg b)) (abs_nonneg (a + b))]

theorem fib_le_two_pow (n : ℕ) : Nat.fib n ≤ 2 ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | k
    · simp
    · simp
    · show Nat.fib (k+2) ≤ 2^(k+2)
      have := ih (k+1) (by omega)
      have := @Nat.fib_le_fib_succ k
      rw [Nat.fib_add_two, pow_succ]
      omega

theorem two_pow_le_succ_factorial (n : ℕ) : 2 ^ n ≤ (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.factorial_succ, mul_comm]
    exact Nat.mul_le_mul (by omega) ih

theorem nat_two_mul_sum_range_le_sq (n : ℕ) : 2 * ∑ i ∈ Finset.range n, i ≤ n ^ 2 := by
  induction n <;> simp [Finset.sum_range_succ] <;> nlinarith

theorem div_one_add_le_log_one_add (x : ℝ) (hx : -1 < x) : x / (1 + x) ≤ Real.log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  have := hpos.ne'
  rw [show x / (1 + x) = 1 - (1 + x)⁻¹ by field_simp <;> ring]
  exact Real.one_sub_inv_le_log_of_pos hpos

theorem exp_le_inv_one_sub (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le, Real.exp_pos x, (by simp [← Real.exp_add] : Real.exp x * Real.exp (-x) = 1)]

theorem sqrt_add_le_add_sqrt (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]⟩

theorem sum_inv_mul_succ_le_one (n : ℕ) : ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) ≤ 1 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = 1 - 1 / ((m : ℝ) + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp <;> ring
  linarith [h n, show 0 ≤ 1 / ((n : ℝ) + 1) by positivity]

theorem lt_midpoint_lt (a b : ℝ) (h : a < b) : a < (a + b) / 2 ∧ (a + b) / 2 < b := by
  constructor <;> linarith

theorem mul_one_sub_le_quarter (x : ℝ) : x * (1 - x) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (x - 1/2)]

theorem one_add_sum_le_prod_one_add (a : ℕ → ℝ) (h : ∀ i, 0 ≤ a i) (n : ℕ) : 1 + ∑ i ∈ Finset.range n, a i ≤ ∏ i ∈ Finset.range n, (1 + a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (h n), mul_nonneg (Finset.sum_nonneg fun i (_ : i ∈ Finset.range n) => h i) (h n)]

theorem sq_sum_le_card_mul_sum_sq (a : ℕ → ℝ) (n : ℕ) : (∑ i ∈ Finset.range n, a i) ^ 2 ≤ (n : ℝ) * ∑ i ∈ Finset.range n, (a i) ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => 1) a

theorem nat_factorial_le_pow_self (n : ℕ) : n.factorial ≤ n ^ n := Nat.factorial_le_pow n

theorem nat_two_mul_choose_two_le_sq (n : ℕ) : 2 * n.choose 2 ≤ n ^ 2 := by
  rw [Nat.choose_two_right, sq]
  exact (Nat.mul_div_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

theorem sq_add_sq_add_one_ge (a b : ℝ) : a * b + a + b ≤ a ^ 2 + b ^ 2 + 1 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b - 2)]

theorem harmonic_mean_le_geometric_mean (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 * a * b / (a + b) ≤ Real.sqrt (a * b) := by
  have hs0 := Real.sqrt_nonneg (a * b)
  have hs := Real.mul_self_sqrt (mul_pos ha hb).le
  have key : 2 * Real.sqrt (a * b) ≤ a + b := by nlinarith [sq_nonneg (a - b)]
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left key hs0]

theorem three_mul_sum_mul_le_sq_sum (a b c : ℝ) : 3 * (a * b + b * c + c * a) ≤ (a + b + c) ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b - 2 * c)]

theorem nat_two_mul_mul_le_sq_add_sq (n m : ℕ) : 2 * n * m ≤ n ^ 2 + m ^ 2 := by nlinarith [sq_nonneg ((n:ℤ) - m)]

theorem add_inv_ge_two (a : ℝ) (ha : 0 < a) : 2 ≤ a + 1 / a := by
  rw [add_div' _ _ _ ha.ne', le_div_iff₀ ha]
  nlinarith [sq_nonneg (a - 1)]

theorem abs_pow_le_abs_of_abs_lt_one (x : ℝ) (hx : |x| < 1) (n : ℕ) (hn : 1 ≤ n) : |x ^ n| ≤ |x| := by
  rw [abs_pow]
  exact (pow_le_pow_of_le_one (abs_nonneg x) hx.le hn).trans_eq (pow_one _)

theorem pow_succ_le_pow_of_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : x ^ (n + 1) ≤ x ^ n := pow_le_pow_of_le_one h0 h1 n.le_succ

theorem sq_add_le_two_mul_sq_add_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

theorem am_gm_four (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) : a * b * c * d ≤ ((a + b + c + d) / 4) ^ 4 := by
  have h1 : a*b ≤ ((a+b)/2)^2 := by nlinarith [sq_nonneg (a-b)]
  have h2 : c*d ≤ ((c+d)/2)^2 := by nlinarith [sq_nonneg (c-d)]
  have h3 : ((a+b)/2)*((c+d)/2) ≤ ((a+b+c+d)/4)^2 := by
    nlinarith [sq_nonneg (a+b-c-d)]
  nlinarith [mul_le_mul h1 h2 (by positivity) (by positivity), pow_le_pow_left₀ (by positivity) h3 2]

theorem sum_sq_mul_sq_le_sum_fourth_pow (a b c : ℝ) : a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2 ≤ a ^ 4 + b ^ 4 + c ^ 4 := by
  nlinarith [sq_nonneg (a^2 - b^2), sq_nonneg (b^2 - c^2), sq_nonneg (c^2 - a^2)]

theorem three_mul_abc_sum_le_sq_pair_sum (a b c : ℝ) : 3 * (a * b * c * (a + b + c)) ≤ (a * b + b * c + c * a) ^ 2 := by
  nlinarith [sq_nonneg (a*b+a*b-b*c-c*a), sq_nonneg (b*c-c*a)]

theorem nat_choose_le_pow_self (n k : ℕ) : n.choose k ≤ n ^ k := (Nat.choose_le_descFactorial n k).trans (Nat.descFactorial_le_pow n k)

theorem nat_pow_three_le_three_pow (n : ℕ) : n ^ 3 ≤ 3 ^ n := by
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n <;> norm_num
  · induction n, h using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
      rw [pow_succ 3]
      nlinarith [Nat.zero_le (j ^ 3), Nat.zero_le (j ^ 2), Nat.zero_le j]

theorem nat_sum_cube_le_pow_four (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 3 ≤ n ^ 4 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [Nat.zero_le (k^3), Nat.zero_le (k^2)]

theorem sum_inv_sqrt_le_two_sqrt (n : ℕ) : ∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have ha : 0 < Real.sqrt ((k:ℝ)+1) := by positivity
    have key : 1 / Real.sqrt ((k:ℝ)+1) ≤ 2*Real.sqrt ((k:ℝ)+1) - 2*Real.sqrt (k:ℝ) := by
      rw [div_le_iff₀ ha]
      nlinarith [sq_nonneg (Real.sqrt ((k:ℝ)+1) - Real.sqrt (k:ℝ)), Real.sq_sqrt (by positivity : (0:ℝ) ≤ k+1), Real.sq_sqrt (by positivity : (0:ℝ) ≤ k)]
    push_cast
    linarith

theorem log_le_div_exp_one (x : ℝ) (hx : 0 < x) : Real.log x ≤ x / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx (Real.exp_pos 1))
  rw [Real.log_div hx.ne' (by positivity), Real.log_exp] at h
  linarith

theorem abs_sin_add_cos_le_sqrt_two (x : ℝ) : |Real.sin x + Real.cos x| ≤ Real.sqrt 2 := by
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (Real.sin x - Real.cos x), Real.sin_sq_add_cos_sq x]

theorem abs_mul_cos_add_mul_sin_le_sqrt (a b x : ℝ) : |a * Real.cos x + b * Real.sin x| ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (a * Real.sin x - b * Real.cos x), Real.cos_sq_add_sin_sq x, sq_nonneg a, sq_nonneg b]

theorem sqrt_le_half_add_one (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ≤ (x + 1) / 2 := by nlinarith [sq_nonneg (Real.sqrt x - 1), Real.sq_sqrt hx]

theorem min_le_midpoint_le_max (a b : ℝ) : min a b ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ max a b := ⟨by linarith [min_le_left a b, min_le_right a b], by linarith [le_max_left a b, le_max_right a b]⟩

theorem young_inequality_eps (a b ε : ℝ) (hε : 0 < ε) : a * b ≤ ε * a ^ 2 / 2 + b ^ 2 / (2 * ε) := by
  nlinarith [sq_nonneg (ε * a - b), div_mul_cancel₀ (b ^ 2) (by positivity : 2 * ε ≠ 0)]

theorem titu_two_terms (a b x y : ℝ) (hx : 0 < x) (hy : 0 < y) : (a + b) ^ 2 / (x + y) ≤ a ^ 2 / x + b ^ 2 / y := by
  rw [div_add_div _ _ hx.ne' hy.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (a*y - b*x)]

theorem four_div_add_le_inv_add_inv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 / (a + b) ≤ 1 / a + 1 / b := by
  rw [div_add_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (a - b)]

theorem one_add_pow_le_exp_mul (x : ℝ) (hx : -1 ≤ x) (n : ℕ) : (1 + x) ^ n ≤ Real.exp ((n : ℝ) * x) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) n

theorem nat_central_binom_le_four_pow (n : ℕ) : (2 * n).choose n ≤ 4 ^ n := by
  rw [show 4 ^ n = 2 ^ (2 * n) by norm_num [pow_mul], ← Nat.sum_range_choose]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))

theorem nat_add_sq_le_two_mul_sq_add_sq (a b : ℕ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg ((a:ℤ) - b)]

theorem two_mul_abs_le_abs_add_add_abs_sub (a b : ℝ) : 2 * |a| ≤ |a + b| + |a - b| := by
  rw [← abs_two, ← abs_mul]
  convert abs_add_le (a + b) (a - b) using 2
  ring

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
    nlinarith [mul_le_mul_of_nonneg_right ih (sub_nonneg.2 (h1 n)), mul_nonneg (Finset.sum_nonneg (s := Finset.range n) fun i _ => h0 i) (h0 n)]

theorem log_succ_le_sum_inv (n : ℕ) : Real.log ((n : ℝ) + 1) ≤ ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have := Real.log_le_sub_one_of_pos (x := ((k:ℝ)+1+1)/((k:ℝ)+1)) (by positivity)
    rw [Real.log_div (by positivity) (by positivity), div_sub_one (by positivity),
      add_sub_cancel_left] at this
    push_cast
    linarith

theorem nat_fib_succ_le_two_mul_fib (n : ℕ) (hn : 1 ≤ n) : Nat.fib (n + 1) ≤ 2 * Nat.fib n := by
  obtain _ | m := n
  · omega
  rw [Nat.fib_add_two]
  have : Nat.fib m ≤ Nat.fib (m + 1) := Nat.fib_mono (by omega)
  omega

theorem exp_neg_le_inv_one_add (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp x])

theorem log_le_two_mul_sqrt_sub_one (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * (Real.sqrt x - 1) := by linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx), Real.log_sqrt hx.le]

theorem mediant_between (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) (h : a / b < c / d) : a / b < (a + c) / (b + d) ∧ (a + c) / (b + d) < c / d := by
  rw [div_lt_div_iff₀ hb hd] at h
  rw [div_lt_div_iff₀ hb (add_pos hb hd), div_lt_div_iff₀ (add_pos hb hd) hd]
  constructor <;> nlinarith

theorem mul_le_sq_midpoint (a b : ℝ) : a * b ≤ ((a + b) / 2) ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem three_mul_prod_le_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 3 * a * b * c ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (add_nonneg (add_nonneg (sq_nonneg (a-b)) (sq_nonneg (b-c))) (sq_nonneg (c-a)))]

theorem schur_degree_one (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ a * (a - b) * (a - c) + b * (b - a) * (b - c) + c * (c - a) * (c - b) := by
  have key : ∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x →
      0 ≤ x * (x - y) * (x - z) + y * (y - x) * (y - z) + z * (z - x) * (z - y) := by
    intro x y z hz hzy hyx
    nlinarith [mul_nonneg (sq_nonneg (x-y)) (by linarith : (0:ℝ) ≤ x+y-z), mul_nonneg (mul_nonneg hz (sub_nonneg.2 (hzy.trans hyx))) (sub_nonneg.2 hzy)]
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3 <;>
  first
  | linarith [key a b c hc (by linarith) (by linarith)]
  | linarith [key a c b hb (by linarith) (by linarith)]
  | linarith [key b a c hc (by linarith) (by linarith)]
  | linarith [key b c a ha (by linarith) (by linarith)]
  | linarith [key c a b hb (by linarith) (by linarith)]
  | linarith [key c b a ha (by linarith) (by linarith)]

theorem cauchy_three_dim (a b c d e f : ℝ) : (a * d + b * e + c * f) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) * (d ^ 2 + e ^ 2 + f ^ 2) := by
  nlinarith [sq_nonneg (a * e - b * d), sq_nonneg (a * f - c * d), sq_nonneg (b * f - c * e)]

theorem nat_factorial_mul_factorial_le (m n : ℕ) : m.factorial * n.factorial ≤ (m + n).factorial := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

theorem nat_sum_two_pow_lt (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := by
  induction n <;> simp_all [Finset.sum_range_succ, pow_succ] <;> omega

theorem sqrt_succ_sub_sqrt_le (x : ℝ) (hx : 0 < x) : Real.sqrt (x + 1) - Real.sqrt x ≤ 1 / (2 * Real.sqrt x) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (√(x + 1) - √x), Real.sq_sqrt hx.le, Real.sq_sqrt (by positivity : 0 ≤ x + 1)]

theorem abs_sin_add_le (x y : ℝ) : |Real.sin (x + y)| ≤ |Real.sin x| + |Real.sin y| := by
  rw [Real.sin_add]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one y))
    (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one x))

theorem quad_discriminant_le (a b c : ℝ) (ha : 0 < a) (h : ∀ x : ℝ, 0 ≤ a * x ^ 2 + b * x + c) : b ^ 2 ≤ 4 * a * c := by
  have := discrim_le_zero (a := a) (b := b) (c := c) fun x => by nlinarith [h x]
  rw [discrim] at this
  linarith

theorem cube_midpoint_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : ((a + b) / 2) ^ 3 ≤ (a ^ 3 + b ^ 3) / 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem cube_sum_three_le (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b + c) ^ 3 ≤ 9 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

theorem one_sub_pow_le_inv_one_add_mul (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : (1 - x) ^ n ≤ 1 / (1 + (n : ℝ) * x) := by
  rw [le_div_iff₀ (by positivity)]
  calc _ ≤ (1-x)^n*(1+x)^n :=
        mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith) n) (pow_nonneg (by linarith) n)
    _ = (1-x^2)^n := by
        rw [← mul_pow]
        congr 1
        ring
    _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)

theorem sqrt_add_sqrt_le_sqrt_two_mul (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt a + Real.sqrt b ≤ Real.sqrt (2 * (a + b)) := (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, sq_nonneg (Real.sqrt a - Real.sqrt b)]))

theorem cyclic_frac_sum_lt_two (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a / (a + b) + b / (b + c) + c / (c + a) < 2 := by
  rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity), div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos (mul_pos ha ha) hc, mul_pos (mul_pos ha hb) hb, mul_pos (mul_pos hb hc) hc, mul_pos (mul_pos ha hb) hc]

theorem one_lt_cyclic_frac_sum (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 1 < a / (a + b) + b / (b + c) + c / (c + a) := by
  rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity), one_lt_div (by positivity)]
  nlinarith [mul_pos (mul_pos ha hb) hc, mul_pos (mul_pos ha ha) hb, mul_pos (mul_pos ha hc) hc, mul_pos (mul_pos hb hb) hc]

theorem nat_add_one_sq_le_two_mul_sq_add_two (n : ℕ) : (n + 1) ^ 2 ≤ 2 * n ^ 2 + 2 := by
  nlinarith [sq_nonneg ((n:ℤ) - 1)]

theorem nat_mul_succ_div_two_le_sq (n : ℕ) : n * (n + 1) / 2 ≤ n ^ 2 := Nat.div_le_of_le_mul (by rcases n with _ | k; simp; nlinarith [Nat.zero_le (k * k)])

theorem nat_two_mul_add_one_le_three_pow (n : ℕ) : 2 * n + 1 ≤ 3 ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

theorem nat_sq_le_factorial (n : ℕ) (h : 4 ≤ n) : n ^ 2 ≤ n.factorial := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ]
    nlinarith [Nat.mul_le_mul_left (n+1) ((by nlinarith : n + 1 ≤ n ^ 2).trans ih)]

theorem two_le_exp_add_exp_neg (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]

theorem sub_one_le_mul_log (x : ℝ) (hx : 0 < x) : x - 1 ≤ x * Real.log x := by
  have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hx) hx.le
  rwa [mul_sub, mul_one, mul_inv_cancel₀ hx.ne'] at h

theorem sqrt_sub_sqrt_le_sqrt_sub (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) : Real.sqrt a - Real.sqrt b ≤ Real.sqrt (a - b) := by
  nlinarith [Real.sq_sqrt (sub_nonneg.2 hab), Real.sq_sqrt hb, Real.sq_sqrt (hb.trans hab), Real.sqrt_nonneg (a-b), Real.sqrt_nonneg b, Real.sqrt_nonneg a, mul_nonneg (Real.sqrt_nonneg (a-b)) (Real.sqrt_nonneg b)]

theorem add_sub_mul_le_one (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : a + b - a * b ≤ 1 := by nlinarith

theorem four_mul_le_sq_add_real (a b : ℝ) : 4 * a * b ≤ (a + b) ^ 2 := four_mul_le_sq_add a b

theorem cyclic_sq_mul_sum_le_cube_sum (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : a ^ 2 * b + b ^ 2 * c + c ^ 2 * a ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  nlinarith [mul_nonneg ha (sq_nonneg (a-b)), mul_nonneg hb (sq_nonneg (a-b)), mul_nonneg hb (sq_nonneg (b-c)), mul_nonneg hc (sq_nonneg (b-c)), mul_nonneg hc (sq_nonneg (c-a)), mul_nonneg ha (sq_nonneg (c-a))]

theorem mul_mul_sum_le_fourth_pow_sum (a b c : ℝ) : a * b * c * (a + b + c) ≤ a ^ 4 + b ^ 4 + c ^ 4 := by
  nlinarith [sq_nonneg (a^2 - b^2), sq_nonneg (b^2 - c^2), sq_nonneg (c^2 - a^2), sq_nonneg (a*b - b*c), sq_nonneg (b*c - c*a), sq_nonneg (c*a - a*b)]

theorem eight_mul_le_prod_add_pairs (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 8 * a * b * c ≤ (a + b) * (b + c) * (c + a) := by
  nlinarith [sq_nonneg (b-c), sq_nonneg (c-a), sq_nonneg (a-b)]

theorem cyclic_div_sum_ge_three (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 ≤ a / b + b / c + c / a := by
  rw [div_add_div _ _ hb.ne' hc.ne', div_add_div _ _ (by positivity) ha.ne', le_div_iff₀ (by positivity)]
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;> rcases le_total a c with h3 | h3 <;>
  nlinarith [mul_nonneg ha.le (sq_nonneg (a-b)), mul_nonneg ha.le (sq_nonneg (b-c)), mul_nonneg ha.le (sq_nonneg (a-c)),
    mul_nonneg hb.le (sq_nonneg (a-b)), mul_nonneg hb.le (sq_nonneg (b-c)), mul_nonneg hb.le (sq_nonneg (a-c)),
    mul_nonneg hc.le (sq_nonneg (a-b)), mul_nonneg hc.le (sq_nonneg (b-c)), mul_nonneg hc.le (sq_nonneg (a-c)),
    sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (a-c), mul_pos ha hb, mul_pos hb hc, mul_pos ha hc]

theorem two_le_sq_add_inv_sq (x : ℝ) (hx : x ≠ 0) : 2 ≤ x ^ 2 + 1 / x ^ 2 := by
  have hy : 0 < x ^ 2 := by positivity
  rw [add_div' _ _ _ hy.ne', le_div_iff₀ hy]
  nlinarith [sq_nonneg (x ^ 2 - 1)]

theorem add_inv_le_neg_two (x : ℝ) (hx : x < 0) : x + 1 / x ≤ -2 := by
  nlinarith [sq_nonneg (x+1), mul_one_div_cancel hx.ne]

theorem div_le_add_div_add_of_le (a b c : ℝ) (hb : 0 < b) (hc : 0 ≤ c) (hab : a ≤ b) : a / b ≤ (a + c) / (b + c) := by
  rw [div_le_div_iff₀ hb (by linarith)]
  nlinarith

theorem one_sub_le_inv_one_add (x : ℝ) (hx : -1 < x) : 1 - x ≤ 1 / (1 + x) := by
  rw [le_div_iff₀ (by linarith)]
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
  rw [div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg (a - b)]

theorem min_le_sqrt_mul_le_max (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : min a b ≤ Real.sqrt (a * b) ∧ Real.sqrt (a * b) ≤ max a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact ⟨(Real.sqrt_sq ha).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith)), (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hb)⟩
  · rw [min_eq_right h, max_eq_left h]
    exact ⟨(Real.sqrt_sq hb).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith)), (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq ha)⟩

theorem sq_div_one_add_pow_four_le_half (x : ℝ) : x ^ 2 / (1 + x ^ 4) ≤ 1 / 2 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x^2 - 1)]

theorem two_mul_sub_le_sq_div (a b : ℝ) (hb : 0 < b) : 2 * a - b ≤ a ^ 2 / b := by
  rw [le_div_iff₀ hb]
  nlinarith [sq_nonneg (a - b)]

theorem sum_mul_le_third_of_sum_eq_one (a b c : ℝ) (h : a + b + c = 1) : a * b + b * c + c * a ≤ 1 / 3 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem mul_le_quarter_of_add_eq_one (a b : ℝ) (h : a + b = 1) : a * b ≤ 1 / 4 := by nlinarith [sq_nonneg (a - b)]

theorem half_le_sq_add_sq_of_add_eq_one (a b : ℝ) (h : a + b = 1) : 1 / 2 ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]

theorem sq_det_le_mul_sq_add_sq (a b c d : ℝ) : (a * d - b * c) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a*c + b*d)]

theorem mul_add_mul_le_sqrt_mul_sq_add (a b c d : ℝ) : a * b + c * d ≤ Real.sqrt ((a ^ 2 + c ^ 2) * (b ^ 2 + d ^ 2)) := (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (a * d - b * c)]))

theorem sqrt_sq_add_sq_triangle (a b c d : ℝ) : Real.sqrt ((a + c) ^ 2 + (b + d) ^ 2) ≤ Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (c ^ 2 + d ^ 2) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h3 : a*c+b*d ≤ √(a^2+b^2) * √(c^2+d^2) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (a*d-b*c)]
  nlinarith [Real.sq_sqrt (add_nonneg (sq_nonneg a) (sq_nonneg b)), Real.sq_sqrt (add_nonneg (sq_nonneg c) (sq_nonneg d))]

theorem nat_factorial_mul_choose_le_pow (n k : ℕ) : k.factorial * n.choose k ≤ n ^ k := Nat.descFactorial_eq_factorial_mul_choose n k ▸ Nat.descFactorial_le_pow n k

theorem nat_mul_le_sq_add_div_four (a b : ℕ) : a * b ≤ (a + b) ^ 2 / 4 := by
  rw [Nat.le_div_iff_mul_le four_pos]
  nlinarith [sq_nonneg ((a:ℤ) - b)]

theorem nat_two_pow_le_central_binom (n : ℕ) : 2 ^ n ≤ (2 * n).choose n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.centralBinom_eq_two_mul_choose] at *
    have h := Nat.succ_mul_centralBinom_succ n
    have h2 : (n+1) * (2 * n.centralBinom) ≤ (n+1) * (n+1).centralBinom := by
      nlinarith
    have := Nat.le_of_mul_le_mul_left h2 n.succ_pos
    rw [pow_succ]
    omega

theorem nat_two_pow_le_factorial (n : ℕ) (h : 4 ≤ n) : 2 ^ n ≤ n.factorial := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ, pow_succ, mul_comm (n + 1)]
    exact Nat.mul_le_mul ih (by omega)

theorem nat_two_mul_fib_le_fib_add_two (n : ℕ) : 2 * Nat.fib n ≤ Nat.fib (n + 2) := by rw [Nat.fib_add_two]; have := Nat.fib_mono (n.le_add_right 1); omega

theorem nat_sum_factorial_le_factorial (n : ℕ) : ∑ i ∈ Finset.range n, i.factorial ≤ n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases n with _ | m
    · simp
    · rw [Nat.factorial_succ (m+1)]
      nlinarith [Nat.zero_le (m * (m+1).factorial)]

theorem sum_geom_half_le_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i ≤ 2 := sum_geometric_two_le n

theorem sum_sqrt_le_mul_sqrt (n : ℕ) : ∑ i ∈ Finset.range n, Real.sqrt (i : ℝ) ≤ (n : ℝ) * Real.sqrt (n : ℝ) := by
  simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul (Finset.range n) (fun i : ℕ => Real.sqrt (i : ℝ)) (Real.sqrt (n : ℝ)) fun i hi => Real.sqrt_le_sqrt (by exact_mod_cast (Finset.mem_range.mp hi).le)

theorem nat_sq_le_two_mul_sum_succ (n : ℕ) : n ^ 2 ≤ 2 * ∑ i ∈ Finset.range n, (i + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith

theorem nat_three_mul_sum_sq_le_cube (n : ℕ) : 3 * ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih, Nat.zero_le k]

theorem sq_card_le_sum_mul_sum_inv (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (n : ℕ) : (n : ℝ) ^ 2 ≤ (∑ i ∈ Finset.range n, a i) * ∑ i ∈ Finset.range n, 1 / a i := by
  have e1 : ∀ i, Real.sqrt (a i) * (1 / Real.sqrt (a i)) = 1 :=
    fun i => mul_one_div_cancel (Real.sqrt_pos.2 (ha i)).ne'
  have e2 : ∀ i, Real.sqrt (a i) ^ 2 = a i := fun i => Real.sq_sqrt (ha i).le
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun i => Real.sqrt (a i)) (fun i => 1 / Real.sqrt (a i))
  simpa only [div_pow, one_pow, e1, e2, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using h

theorem abs_sum_sub_sum_le_sum_abs_sub (a b : ℕ → ℝ) (n : ℕ) : |∑ i ∈ Finset.range n, a i - ∑ i ∈ Finset.range n, b i| ≤ ∑ i ∈ Finset.range n, |a i - b i| := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs ..

theorem pow_five_add_ge_mixed (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b ^ 3 + a ^ 3 * b ^ 2 ≤ a ^ 5 + b ^ 5 := by
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (a-b)) (add_nonneg ha hb)) (add_nonneg (add_nonneg (sq_nonneg a) (mul_nonneg ha hb)) (sq_nonneg b))]

theorem sum_mul_sum_sq_le_three_mul_sum_cube (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) ≤ 3 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (a-c)]

theorem add_pow_four_le_eight_mul (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a+b)]

theorem half_le_sin_pow_four_add_cos_pow_four (x : ℝ) : 1 / 2 ≤ Real.sin x ^ 4 + Real.cos x ^ 4 := by
  nlinarith [sq_nonneg (Real.sin x ^ 2 - Real.cos x ^ 2), Real.sin_sq_add_cos_sq x]

theorem le_sqrt_of_nonneg_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ≤ Real.sqrt x := (Real.le_sqrt h0 h0).2 (by nlinarith)

theorem sqrt_le_self_of_one_le (x : ℝ) (h : 1 ≤ x) : Real.sqrt x ≤ x := by
  rw [Real.sqrt_le_iff]
  constructor <;> nlinarith

theorem sqrt_le_half_sqrt_add_div (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) : Real.sqrt a ≤ Real.sqrt b / 2 + a / (2 * Real.sqrt b) := by
  have hs := Real.sqrt_pos.2 hb
  have h : 2 * Real.sqrt b * (a / (2 * Real.sqrt b)) = a := by field_simp
  nlinarith [sq_nonneg (Real.sqrt b - Real.sqrt a), Real.sq_sqrt ha]

theorem log_two_lt_one : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]

theorem one_sub_inv_pow_le_exp_neg_one (n : ℕ) (hn : 1 ≤ n) : (1 - 1 / (n : ℝ)) ^ n ≤ Real.exp (-1) := Real.one_sub_div_pow_le_exp_neg (by exact_mod_cast hn)

theorem two_mul_exp_midpoint_le_add_exp (x y : ℝ) : 2 * Real.exp ((x + y) / 2) ≤ Real.exp x + Real.exp y := by
  obtain ⟨a, rfl⟩ : ∃ a, x = a + a := ⟨x/2, by ring⟩
  obtain ⟨b, rfl⟩ : ∃ b, y = b + b := ⟨y/2, by ring⟩
  rw [show (a + a + (b + b)) / 2 = a + b by ring]
  simp only [Real.exp_add]
  nlinarith [sq_nonneg (Real.exp a - Real.exp b)]

theorem int_floor_add_le_add_floor_add_one (x y : ℝ) : ⌊x + y⌋ ≤ ⌊x⌋ + ⌊y⌋ + 1 := by linarith [Int.le_floor_add_floor x y]

theorem nat_min_le_add_div_two_le_max (a b : ℕ) : min a b ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ max a b := by omega

theorem harmonic_le_one_add_log (n : ℕ) (hn : 1 ≤ n) : ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ≤ 1 + Real.log (n : ℝ) := by
  simpa [harmonic] using _root_.harmonic_le_one_add_log n

theorem two_le_one_add_inv_pow (n : ℕ) (hn : 1 ≤ n) : 2 ≤ (1 + 1 / (n : ℝ)) ^ n := by
  have h0 : (0:ℝ) ≤ 1/n := by positivity
  have := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ 1/n) n
  rw [mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega))] at this
  linarith

theorem inv_two_mul_sqrt_succ_le_sqrt_succ_sub_sqrt (x : ℝ) (hx : 0 ≤ x) : 1 / (2 * Real.sqrt (x + 1)) ≤ Real.sqrt (x + 1) - Real.sqrt x := by
  rw [div_le_iff₀ (mul_pos two_pos (Real.sqrt_pos.mpr (by linarith)))]
  nlinarith [sq_nonneg (Real.sqrt (x + 1) - Real.sqrt x), Real.sq_sqrt hx, Real.sq_sqrt (by linarith : (0:ℝ) ≤ x + 1)]

theorem abs_mul_sub_mul_le (a b c d : ℝ) : |a * b - c * d| ≤ |a| * |b - d| + |d| * |a - c| := by
  rw [show a * b - c * d = a * (b - d) + d * (a - c) by ring, ← abs_mul, ← abs_mul]
  exact abs_add_le _ _

theorem abs_add_le_sqrt_two_mul_sq_add_sq (a b : ℝ) : |a + b| ≤ Real.sqrt (2 * (a ^ 2 + b ^ 2)) := by
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (a - b)]

theorem add_three_le_sqrt_three_mul_sq_sum (a b c : ℝ) : a + b + c ≤ Real.sqrt (3 * (a ^ 2 + b ^ 2 + c ^ 2)) := (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]))

theorem nat_choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2 ^ n := by exact Nat.choose_le_two_pow ..

theorem nat_mul_succ_le_two_pow_succ (n : ℕ) : n * (n + 1) ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k <;> norm_num
    · rw [pow_succ]; nlinarith

theorem nat_fib_sq_le_mul_fib_succ (n : ℕ) : Nat.fib n ^ 2 ≤ Nat.fib n * Nat.fib (n + 1) := (pow_two _).trans_le (Nat.mul_le_mul le_rfl (Nat.fib_mono n.le_succ))

theorem nat_one_add_mul_le_one_add_pow (x n : ℕ) : 1 + n * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    nlinarith [Nat.zero_le (k*x*x), Nat.zero_le x]

theorem nat_div_add_div_le_add_div (a b c : ℕ) : a / c + b / c ≤ (a + b) / c := Nat.add_div_le_add_div a b c

theorem nat_choose_le_choose_succ (n k : ℕ) : n.choose k ≤ (n + 1).choose k := Nat.choose_le_succ n k

theorem real_choose_le_pow_div_factorial (n k : ℕ) : ((n.choose k : ℕ) : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := Nat.choose_le_pow_div k n

theorem one_add_add_half_sq_le_exp (x : ℝ) (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 ≤ Real.exp x := Real.quadratic_le_exp_of_nonneg hx

theorem abs_sin_le_abs_self (x : ℝ) : |Real.sin x| ≤ |x| := Real.abs_sin_le_abs

theorem one_sub_half_sq_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos (x := x)

theorem two_div_pi_mul_le_sin (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ Real.pi / 2) : 2 / Real.pi * x ≤ Real.sin x := Real.mul_le_sin h0 h1

theorem two_div_one_add_mul_le_inv_sq_sum (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : 1 ≤ a * b) : 2 / (1 + a * b) ≤ 1 / (1 + a ^ 2) + 1 / (1 + b ^ 2) := by
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 hab) (sq_nonneg (a - b))]

theorem chebyshev_two_terms (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : (a + b) * (c + d) ≤ 2 * (a * c + b * d) := by nlinarith

theorem rearrangement_two_terms (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : a * d + b * c ≤ a * c + b * d := by nlinarith

theorem sqrt_two_lt_three_halves : Real.sqrt 2 < 3 / 2 := by
  rw [Real.sqrt_lt'] <;> norm_num

theorem half_lt_log_two : 1 / 2 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9

theorem sum_range_cast_le_half_sq (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ]; push_cast; linarith

theorem sum_inv_sq_add_two_le_one_sub_inv (n : ℕ) : ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 2) ^ 2 ≤ 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h : 1/((n:ℝ)+1) - 1/((n:ℝ)+1+1) - 1/((n:ℝ)+2)^2 = 1/(((n:ℝ)+1)*((n:ℝ)+2)^2) := by
      field_simp
      ring
    have h2 : 0 ≤ 1/(((n:ℝ)+1)*((n:ℝ)+2)^2) := by positivity
    push_cast
    linarith

theorem sum_sq_le_sq_sum_of_nonneg (a : ℕ → ℝ) (h : ∀ i, 0 ≤ a i) (n : ℕ) : ∑ i ∈ Finset.range n, (a i) ^ 2 ≤ (∑ i ∈ Finset.range n, a i) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => h i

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
  nlinarith [sq_nonneg (a + c - b - d), sq_nonneg (a - c), sq_nonneg (b - d)]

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
  nlinarith [sq_nonneg (b - c), sq_nonneg (c - a), sq_nonneg (a - b)]

theorem titu_three_terms (a b c x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (a + b + c) ^ 2 / (x + y + z) ≤ a ^ 2 / x + b ^ 2 / y + c ^ 2 / z := by
  have h : ∀ a b p q : ℝ, 0 < p → 0 < q → (a + b) ^ 2 / (p + q) ≤ a ^ 2 / p + b ^ 2 / q := by
    intro a b p q hp hq
    have h1 : a ^ 2 / p + b ^ 2 / q - (a + b) ^ 2 / (p + q) = (a * q - b * p) ^ 2 / (p * q * (p + q)) := by
      field_simp
      ring
    linarith [show 0 ≤ (a * q - b * p) ^ 2 / (p * q * (p + q)) by positivity]
  linarith [h (a + b) c (x + y) z (by positivity) hz, h a b x y hx hy]

theorem sq_div_one_add_sq_lt_one (x : ℝ) : x ^ 2 / (1 + x ^ 2) < 1 := by rw [div_lt_one (by positivity)]; linarith

theorem abs_add_abs_le_abs_add_add_abs_sub (a b : ℝ) : |a| + |b| ≤ |a + b| + |a - b| := by
  rcases abs_cases a with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases b with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  linarith [le_abs_self (a+b), neg_le_abs (a+b), le_abs_self (a-b), neg_le_abs (a-b)]

theorem min_add_min_le_min_add (a b c d : ℝ) : min a b + min c d ≤ min (a + c) (b + d) := by apply le_min <;> apply add_le_add <;> simp

theorem max_add_le_max_add_max (a b c d : ℝ) : max (a + c) (b + d) ≤ max a b + max c d := by apply max_le <;> apply add_le_add <;> simp

theorem abs_max_sub_max_le_max_abs_sub (a b c d : ℝ) : |max a b - max c d| ≤ max |a - c| |b - d| := abs_max_sub_max_le_max a b c d

theorem int_floor_add_floor_le_floor_add (x y : ℝ) : Int.floor x + Int.floor y ≤ Int.floor (x + y) := Int.le_floor_add x y

theorem int_ceil_add_le_ceil_add_ceil (x y : ℝ) : Int.ceil (x + y) ≤ Int.ceil x + Int.ceil y := Int.ceil_add_le x y

theorem nat_floor_add_floor_le_floor_add (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : Nat.floor x + Nat.floor y ≤ Nat.floor (x + y) := by
  apply Nat.le_floor
  push_cast
  exact add_le_add (Nat.floor_le hx) (Nat.floor_le hy)

theorem int_floor_mul_floor_le_floor_mul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : Int.floor x * Int.floor y ≤ Int.floor (x * y) := Int.le_floor.mpr (by push_cast; exact mul_le_mul (Int.floor_le x) (Int.floor_le y) (by exact_mod_cast Int.floor_nonneg.mpr hy) hx)

theorem abs_sin_sub_sin_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  have h1 := @Real.abs_sin_le_abs ((x - y) / 2)
  have h2 := Real.abs_cos_le_one ((x + y) / 2)
  have h3 : |(x - y) / 2| = |x - y| / 2 := by rw [abs_div, abs_two]
  rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_two]
  have h5 := mul_nonneg (sub_nonneg.mpr h2) (abs_nonneg (Real.sin ((x - y) / 2)))
  nlinarith [abs_nonneg (Real.sin ((x - y) / 2)), abs_nonneg (Real.cos ((x + y) / 2))]

theorem one_sub_mul_exp_le_one (x : ℝ) : (1 - x) * Real.exp x ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  linarith

theorem mul_exp_neg_le_exp_neg_one (x : ℝ) : x * Real.exp (-x) ≤ Real.exp (-1) := by
  rw [show (-1:ℝ) = x - 1 + -x by ring, Real.exp_add]
  gcongr
  linarith [Real.add_one_le_exp (x - 1)]

theorem log_one_add_le_self (x : ℝ) (hx : -1 < x) : Real.log (1 + x) ≤ x := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < 1 + x)]

theorem lt_thirds_lt_of_lt (a b : ℝ) (h : a < b) : a < (2 * a + b) / 3 ∧ (2 * a + b) / 3 < (a + 2 * b) / 3 ∧ (a + 2 * b) / 3 < b := by
  and_intros <;> linarith

theorem four_le_inv_add_inv_of_add_eq_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + b = 1) : 4 ≤ 1 / a + 1 / b := by
  rw [div_add_div _ _ ha.ne' hb.ne', le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a-b)]

theorem nine_le_one_add_inv_mul_of_add_eq_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + b = 1) : 9 ≤ (1 + 1 / a) * (1 + 1 / b) := by
  rw [one_add_div ha.ne', one_add_div hb.ne', div_mul_div_comm, le_div_iff₀ (mul_pos ha hb)]
  nlinarith [sq_nonneg (a - b)]

theorem third_le_sum_sq_of_sum_eq_one (a b c : ℝ) (h : a + b + c = 1) : 1 / 3 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

theorem three_le_sum_of_prod_eq_one (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a * b * c = 1) : 3 ≤ a + b + c := by
  have hs : 0 < a + b + c := by positivity
  have key : (a+b+c)^3 ≥ 27*(a*b*c) := by
    nlinarith [mul_nonneg ha.le (sq_nonneg (b-c)), mul_nonneg hb.le (sq_nonneg (a-c)),
      mul_nonneg hc.le (sq_nonneg (a-b)), mul_nonneg hs.le (sq_nonneg (a-b)),
      mul_nonneg hs.le (sq_nonneg (b-c)), mul_nonneg hs.le (sq_nonneg (a-c))]
  nlinarith [key, hs, sq_nonneg (a+b+c)]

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
    · simpa [abs_of_nonneg hz] using key z hz
    · simpa [abs_of_nonpos hz] using key (-z) (by linarith)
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
  rcases le_total a b with h | h <;> nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_le_sqrt h, Real.sqrt_nonneg a, Real.sqrt_nonneg b, le_abs_self (a-b), neg_abs_le (a-b)]

theorem nat_pow_add_pow_le_add_pow (a b n : ℕ) (hn : 1 ≤ n) : a ^ n + b ^ n ≤ (a + b) ^ n := pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) (by omega)

theorem sq_add_sq_sq_le_two_mul_fourth_add_fourth (a b : ℝ) : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by
  nlinarith [sq_nonneg (a^2 - b^2)]

theorem three_mul_sum_sq_mul_sq_le_sq_sum_sq (a b c : ℝ) : 3 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2) ≤ (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 := by
  nlinarith [sq_nonneg (2*a^2-b^2-c^2), sq_nonneg (b^2-c^2)]

theorem sq_sum_pairs_sub_one_le_prod_sq_add_one (a b c : ℝ) : (a * b + b * c + c * a - 1) ^ 2 ≤ (a ^ 2 + 1) * (b ^ 2 + 1) * (c ^ 2 + 1) := by
  nlinarith [sq_nonneg (a + b + c - a * b * c)]

theorem four_mul_prod_le_sum_pow_four (a b c d : ℝ) : 4 * a * b * c * d ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 := by
  nlinarith [sq_nonneg (a^2 - b^2), sq_nonneg (c^2 - d^2), sq_nonneg (a*b - c*d)]

theorem sq_sub_le_two_mul_sq_add_sq (a b : ℝ) : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a + b)]

theorem abs_div_one_add_sq_le_half (x : ℝ) : |x / (1 + x ^ 2)| ≤ 1 / 2 := by
  rw [abs_div, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x, le_abs_self (1 + x^2)]

theorem min_le_harmonic_mean_le_max (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : min a b ≤ 2 * a * b / (a + b) ∧ 2 * a * b / (a + b) ≤ max a b := by
  have hab : 0 < a + b := by linarith
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h, le_div_iff₀ hab, div_le_iff₀ hab]
    constructor <;> nlinarith
  · rw [min_eq_right h, max_eq_left h, le_div_iff₀ hab, div_le_iff₀ hab]
    constructor <;> nlinarith

theorem sqrt_sq_add_one_between (x : ℝ) (hx : 0 ≤ x) : x ≤ Real.sqrt (x ^ 2 + 1) ∧ Real.sqrt (x ^ 2 + 1) ≤ x + 1 := by apply_rules [And.intro, Real.le_sqrt_of_sq_le, Real.sqrt_le_iff.mpr] <;> nlinarith

theorem exp_one_mul_le_exp (x : ℝ) : Real.exp 1 * x ≤ Real.exp x := by
  have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x - 1)) (Real.exp_pos 1).le
  rwa [sub_add_cancel, ← Real.exp_add, add_sub_cancel] at this

theorem sq_le_exp_of_nonneg (x : ℝ) (hx : 0 ≤ x) : x ^ 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  nlinarith [mul_nonneg hx (sq_nonneg (x - 3/2))]

theorem exp_le_one_add_two_mul (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp x ≤ 1 + 2 * x := (Real.exp_bound_div_one_sub_of_interval h0 (by linarith)).trans (by rw [div_le_iff₀ (by linarith)]; nlinarith)

theorem log_lt_sqrt (x : ℝ) (hx : 0 < x) : Real.log x < Real.sqrt x := by
  have h1 := Real.log_sqrt hx.le
  have h2 := Real.log_le_sub_one_of_pos (half_pos (Real.sqrt_pos.mpr hx))
  have h3 := Real.log_div (Real.sqrt_pos.mpr hx).ne' two_ne_zero
  have h4 := Real.log_lt_sub_one_of_pos two_pos (by norm_num)
  linarith

theorem pow_midpoint_le_midpoint_pow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : ((a + b) / 2) ^ n ≤ (a ^ n + b ^ n) / 2 := by
  have h : ((1/2:ℝ)*a + 1/2*b)^n ≤ 1/2*a^n + 1/2*b^n :=
    (convexOn_pow n).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb) (by norm_num) (by norm_num) (by norm_num)
  rw [show (a+b)/2 = 1/2*a+1/2*b by ring]
  linarith

theorem sum_range_cast_sq_le_cube_div_three (n : ℕ) : ∑ i ∈ Finset.range n, ((i : ℝ)) ^ 2 ≤ (n : ℝ) ^ 3 / 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem sum_pow_le_card_of_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ (n : ℝ) := (Finset.sum_le_sum fun i _ => pow_le_one₀ h0 h1).trans (by simp)

theorem nat_sum_pow_le_pow_succ (n k : ℕ) : ∑ i ∈ Finset.range n, i ^ k ≤ n ^ (k + 1) := (Finset.sum_le_card_nsmul (Finset.range n) (· ^ k) (n ^ k) fun i hi => Nat.pow_le_pow_left (Finset.mem_range.mp hi).le k).trans (by simp [pow_succ'])

theorem nat_sum_fib_lt_fib_succ (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib i < Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : Nat.fib (k+1+1) = Nat.fib k + Nat.fib (k+1) := Nat.fib_add_two
    rw [Finset.sum_range_succ]
    omega

theorem nat_fib_le_factorial (n : ℕ) : Nat.fib n ≤ n.factorial := by
  have h : ∀ n : ℕ, Nat.fib n ≤ n.factorial ∧ Nat.fib (n+1) ≤ (n+1).factorial := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      show Nat.fib (k+2) ≤ (k+2).factorial
      have h1 := ih.1
      have h2 := ih.2
      rw [Nat.fib_add_two, Nat.factorial_succ (k+1)]
      rw [Nat.factorial_succ k] at h2 ⊢
      nlinarith [Nat.zero_le (k * (k+2) * k.factorial)]
  exact (h n).1

theorem nat_mul_two_pow_le_four_pow (n : ℕ) : n * 2 ^ n ≤ 4 ^ n := by
  rw [show (4:ℕ) = 2 * 2 by rfl, mul_pow]
  exact Nat.mul_le_mul_right _ (by
    first
      | exact Nat.lt_two_pow_self.le
      | exact (Nat.lt_two_pow n).le)

theorem nat_half_sq_le_sq_div_four (n : ℕ) : (n / 2) ^ 2 ≤ n ^ 2 / 4 := by
  rw [Nat.le_div_iff_mul_le four_pos]
  nlinarith [Nat.pow_le_pow_left (Nat.div_mul_le_self n 2) 2]

theorem nat_sub_le_sq_sub_sq (a b : ℕ) : a - b ≤ a ^ 2 - b ^ 2 := by
  rcases le_total a b with h | h
  · omega
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  have := Nat.le_self_pow two_ne_zero c
  have : (b + c) ^ 2 = b ^ 2 + 2 * b * c + c ^ 2 := by ring
  omega

theorem succ_pow_le_three_mul_pow (n : ℕ) (hn : 1 ≤ n) : ((n : ℝ) + 1) ^ n ≤ 3 * (n : ℝ) ^ n := by
  have hpos : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have h : (n:ℝ)+1 ≤ n * Real.exp (1/n) := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/(n:ℝ))) hpos.le
    rw [mul_add, mul_one_div_cancel hpos.ne'] at this
    linarith
  calc _ ≤ ((n:ℝ) * Real.exp (1/n))^n := pow_le_pow_left₀ (by positivity) h n
    _ = n^n * Real.exp 1 := by rw [mul_pow, ← Real.exp_nat_mul, mul_one_div_cancel hpos.ne']
    _ ≤ _ := by nlinarith [Real.exp_one_lt_d9, pow_pos hpos n]

theorem int_floor_two_mul_bounds (x : ℝ) : 2 * ⌊x⌋ ≤ ⌊2 * x⌋ ∧ ⌊2 * x⌋ ≤ 2 * ⌊x⌋ + 1 := by
  constructor
  · rw [Int.le_floor]; push_cast; linarith [Int.floor_le x]
  · rw [← Int.lt_add_one_iff, Int.floor_lt]; push_cast; linarith [Int.lt_floor_add_one x]

theorem abs_sin_two_mul_le (x : ℝ) : |Real.sin (2 * x)| ≤ 2 * |Real.sin x| := by
  rw [Real.sin_two_mul, abs_mul, abs_mul, abs_two]
  nlinarith [abs_nonneg (Real.sin x), Real.abs_cos_le_one x]

theorem one_sub_sq_le_cos_sq (x : ℝ) : 1 - x ^ 2 ≤ Real.cos x ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq x, @Real.sin_sq_le_sq x]

theorem abs_sin_mul_cos_le_half (x : ℝ) : |Real.sin x * Real.cos x| ≤ 1 / 2 := by
  rw [abs_le]
  constructor <;> nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x + Real.cos x), sq_nonneg (Real.sin x - Real.cos x)]

theorem sin_pow_four_add_cos_pow_four_le_one (x : ℝ) : Real.sin x ^ 4 + Real.cos x ^ 4 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x * Real.cos x)]

theorem nat_choose_le_factorial (n k : ℕ) : n.choose k ≤ n.factorial := by
  by_cases h : k ≤ n
  · exact Nat.le_of_dvd (Nat.factorial_pos n) ((dvd_mul_right _ _).trans (Dvd.intro _ (Nat.choose_mul_factorial_mul_factorial h)))
  · simp [Nat.choose_eq_zero_of_lt (not_le.mp h)]

theorem nat_two_pow_add_two_pow_le (a b : ℕ) : 2 ^ a + 2 ^ b ≤ 2 ^ (a + b) + 1 := by
  have hx := @Nat.one_le_two_pow a
  have hy := @Nat.one_le_two_pow b
  rw [pow_add]
  generalize 2 ^ a = x at *
  generalize 2 ^ b = y at *
  nlinarith

theorem nat_sum_sq_le_sq_sum (a : ℕ → ℕ) (n : ℕ) : ∑ i ∈ Finset.range n, (a i) ^ 2 ≤ (∑ i ∈ Finset.range n, a i) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    nlinarith [ih, Nat.zero_le ((∑ i ∈ Finset.range n, a i) * a n)]

theorem exp_neg_le_one_sub_half (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp (-x) ≤ 1 - x / 2 := by
  have hm : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add]; simp
  refine le_of_mul_le_mul_right ?_ (Real.exp_pos x)
  rw [hm]
  nlinarith [mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg h0) (by linarith : (0:ℝ) ≤ 1 - x/2), mul_nonneg h0 (mul_nonneg (sub_nonneg.2 h1) (by linarith : (0:ℝ) ≤ 1 + x))]

theorem half_mul_le_log_one_add (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x / 2 ≤ Real.log (1 + x) := by
  have hpos : (0:ℝ) < 1 + x := by linarith
  nlinarith [Real.one_sub_inv_le_log_of_pos hpos, div_le_div_of_nonneg_left h0 hpos (by linarith : 1 + x ≤ 2), inv_mul_cancel₀ hpos.ne']

theorem log_add_log_le_add_sub_two (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : Real.log a + Real.log b ≤ a + b - 2 := by linarith [Real.log_le_sub_one_of_pos ha, Real.log_le_sub_one_of_pos hb]

theorem mul_div_add_le_quarter_add (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a * b / (a + b) ≤ (a + b) / 4 := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg (a - b)]

theorem nine_le_sum_mul_sum_inv (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 9 ≤ (a + b + c) * (1 / a + 1 / b + 1 / c) := by
  have h : (a+b+c)*(1/a+1/b+1/c) = (a+b+c)*(b*c+a*c+a*b)/(a*b*c) := by
    field_simp <;> ring
  rw [h, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg ha.le (sq_nonneg (b-c)), mul_nonneg hb.le (sq_nonneg (a-c)), mul_nonneg hc.le (sq_nonneg (a-b))]

theorem mul_le_one_and_add_le_two_of_sq_add_sq_eq_two (x y : ℝ) (h : x ^ 2 + y ^ 2 = 2) : x * y ≤ 1 ∧ x + y ≤ 2 := by
  constructor <;> nlinarith [sq_nonneg (x - y), sq_nonneg (x + y - 2)]

theorem prod_le_one_twenty_seventh_of_sum_eq_one (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) : a * b * c ≤ 1 / 27 := by
  obtain rfl : c = 1 - a - b := by linarith
  nlinarith [mul_nonneg ha (sq_nonneg (b - (1 - a - b))), mul_nonneg hb (sq_nonneg (1 - a - b - a)), mul_nonneg hc (sq_nonneg (a - b)), sq_nonneg (a - b), sq_nonneg (b - (1 - a - b)), sq_nonneg (1 - a - b - a)]

theorem three_le_sum_of_sum_mul_eq_three (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a * b + b * c + c * a = 3) : 3 ≤ a + b + c := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]

theorem mul_le_eighth_of_add_two_mul_eq_one (x y : ℝ) (h : x + 2 * y = 1) : x * y ≤ 1 / 8 := by nlinarith [sq_nonneg (x - 2 * y)]

theorem abs_add_le_one_add_mul_of_abs_le_one (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a + b| ≤ 1 + a * b := by
  obtain ⟨h1, h2⟩ := abs_le.mp ha
  obtain ⟨h3, h4⟩ := abs_le.mp hb
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem abs_sq_sub_sq_le (a b : ℝ) : |a ^ 2 - b ^ 2| ≤ |a - b| * (|a| + |b|) := by
  rw [sq_sub_sq, abs_mul, mul_comm]
  gcongr
  exact abs_add_le a b

theorem sqrt_three_bounds : 3 / 2 < Real.sqrt 3 ∧ Real.sqrt 3 < 7 / 4 := by
  constructor <;> nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]

theorem one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  linarith [Real.exp_one_lt_d9]

theorem half_add_le_sq_add_sq_div_add (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : (a + b) / 2 ≤ (a ^ 2 + b ^ 2) / (a + b) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg (a - b)]

theorem add_inv_le_div_sq_add_div_sq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 1 / a + 1 / b ≤ a / b ^ 2 + b / a ^ 2 := by
  have h : a / b ^ 2 + b / a ^ 2 - (1 / a + 1 / b) = (a + b) * (a - b) ^ 2 / (a ^ 2 * b ^ 2) := by
    field_simp
    ring
  rw [← sub_nonneg, h]
  positivity

theorem sqrt_sq_add_sq_le_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a ^ 2 + b ^ 2) ≤ a + b := by
  rw [Real.sqrt_le_iff]
  constructor <;> nlinarith

theorem abs_max_le_max_abs (a b : ℝ) : |max a b| ≤ max |a| |b| := by
  rcases max_choice a b with h | h <;> simp [h]

theorem min_mul_min_le_min_mul (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) : min a b * min c d ≤ min (a * c) (b * d) := by apply le_min <;> gcongr <;> simp

theorem nat_two_mul_le_two_pow (n : ℕ) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have : 0 < 2 ^ k := by positivity
    rw [pow_succ]
    omega

theorem sin_sq_le_two_mul_one_sub_cos (x : ℝ) : Real.sin x ^ 2 ≤ 2 * (1 - Real.cos x) := by
  nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (1 - Real.cos x)]

theorem abs_abs_sub_abs_le_abs_add (a b : ℝ) : |(|a| - |b|)| ≤ |a + b| := by simpa using abs_abs_sub_abs_le_abs_sub a (-b)

theorem add_sq_le_mul_add_inv_mul (a b t : ℝ) (ht : 0 < t) : (a + b) ^ 2 ≤ (1 + t) * a ^ 2 + (1 + 1 / t) * b ^ 2 := by
  linarith [show (1 + t) * a ^ 2 + (1 + 1 / t) * b ^ 2 - (a + b) ^ 2 = (t * a - b) ^ 2 / t by
    field_simp
    ring, div_nonneg (sq_nonneg (t * a - b)) ht.le]

theorem sq_sum_four_le (a b c d : ℝ) : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a + b - c - d), sq_nonneg (a - b + c - d), sq_nonneg (a - b - c + d)]

theorem cube_add_le_four_mul_cube_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  nlinarith [sq_nonneg (a - b)]

theorem two_div_mul_le_inv_sq_add_inv_sq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 / (a * b) ≤ 1 / a ^ 2 + 1 / b ^ 2 := by
  rw [← one_div_pow, ← one_div_pow, show 2 / (a * b) = 2 * (1 / a) * (1 / b) by ring]
  nlinarith [sq_nonneg (1 / a - 1 / b)]

theorem le_exp_sub_one (x : ℝ) : x ≤ Real.exp (x - 1) := by linarith [Real.add_one_le_exp (x - 1)]

theorem log_div_le_inv_exp_one (x : ℝ) (hx : 0 < x) : Real.log x / x ≤ 1 / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx (Real.exp_pos 1))
  rw [Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  rw [div_le_iff₀ hx]
  linarith [show x / Real.exp 1 = 1 / Real.exp 1 * x by ring]

theorem sq_mul_sq_le_half_fourth_add (a b : ℝ) : a ^ 2 * b ^ 2 ≤ (a ^ 4 + b ^ 4) / 2 := by
  nlinarith [sq_nonneg (a^2 - b^2)]

theorem quarter_le_sum_sq_four_of_sum_eq_one (a b c d : ℝ) (h : a + b + c + d = 1) : 1 / 4 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (c - d), sq_nonneg (a + b - c - d)]

theorem sum_mul_le_three_of_sum_eq_three (a b c : ℝ) (h : a + b + c = 3) : a * b + b * c + c * a ≤ 3 := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]

theorem nat_sum_succ_le_sq (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) ≤ n ^ 2 := by induction n <;> simp [Finset.sum_range_succ] <;> nlinarith

theorem one_sub_inv_succ_le_sum_inv_sq (n : ℕ) : 1 - 1 / ((n : ℝ) + 1) ≤ ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have key : 1/((n:ℝ)+1) - 1/((n:ℝ)+1+1) ≤ 1/((n:ℝ)+1)^2 := by
      have h1 : 1/((n:ℝ)+1) - 1/((n:ℝ)+1+1) = 1/(((n:ℝ)+1)*((n:ℝ)+1+1)) := by
        field_simp
        ring
      rw [h1]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
    linarith

theorem cube_div_three_sub_sq_div_two_le_sum_sq (n : ℕ) : (n : ℝ) ^ 3 / 3 - (n : ℝ) ^ 2 / 2 ≤ ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith

theorem int_floor_sub_bounds (x y : ℝ) : ⌊x⌋ - ⌊y⌋ - 1 ≤ ⌊x - y⌋ ∧ ⌊x - y⌋ ≤ ⌊x⌋ - ⌊y⌋ := by
  refine ⟨Int.le_floor.2 ?_, Int.lt_add_one_iff.1 (Int.floor_lt.2 ?_)⟩ <;> push_cast <;>
    linarith [Int.floor_le x, Int.lt_floor_add_one x, Int.floor_le y, Int.lt_floor_add_one y]

theorem abs_min_sub_min_le_max_abs_sub (a b c d : ℝ) : |min a b - min c d| ≤ max |a - c| |b - d| := abs_min_sub_min_le_max a b c d

theorem min_sq_le_mul_le_max_sq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : min a b ^ 2 ≤ a * b ∧ a * b ≤ max a b ^ 2 := by
  constructor <;> nlinarith [min_le_left a b, min_le_right a b, le_max_left a b, le_max_right a b, le_min ha hb]

theorem one_le_abs_sin_add_abs_cos (x : ℝ) : 1 ≤ |Real.sin x| + |Real.cos x| := by
  nlinarith [abs_nonneg (Real.sin x), abs_nonneg (Real.cos x), sq_abs (Real.sin x), sq_abs (Real.cos x), Real.sin_sq_add_cos_sq x, mul_nonneg (abs_nonneg (Real.sin x)) (abs_nonneg (Real.cos x))]

theorem abs_sin_add_abs_cos_le_sqrt_two (x : ℝ) : |Real.sin x| + |Real.cos x| ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by nlinarith [sq_abs (Real.sin x), sq_abs (Real.cos x), Real.sin_sq_add_cos_sq x, sq_nonneg (|Real.sin x| - |Real.cos x|)])

theorem sqrt_add_sqrt_add_sqrt_le (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : Real.sqrt a + Real.sqrt b + Real.sqrt c ≤ Real.sqrt (3 * (a + b + c)) := (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc, sq_nonneg (√a - √b), sq_nonneg (√b - √c), sq_nonneg (√a - √c)]))

theorem two_sqrt_le_div_add_self (x t : ℝ) (hx : 0 ≤ x) (ht : 0 < t) : 2 * Real.sqrt x ≤ x / t + t := by
  rw [div_add' _ _ _ ht.ne', le_div_iff₀ ht]
  nlinarith [sq_nonneg (Real.sqrt x - t), Real.mul_self_sqrt hx]

theorem sqrt_sq_add_sq_le_abs_add_abs (a b : ℝ) : Real.sqrt (a ^ 2 + b ^ 2) ≤ |a| + |b| := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_abs a, sq_abs b, mul_nonneg (abs_nonneg a) (abs_nonneg b)]⟩

theorem inv_one_add_le_one_sub_add_sq (x : ℝ) (hx : 0 ≤ x) : 1 / (1 + x) ≤ 1 - x + x ^ 2 := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith [pow_nonneg hx 3]

theorem four_div_sq_add_le_inv_mul (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 / (a + b) ^ 2 ≤ 1 / (a * b) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (a-b)]

theorem cube_convex_combination (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t * a + (1 - t) * b) ^ 3 ≤ t * a ^ 3 + (1 - t) * b ^ 3 := by
  have hs : 0 ≤ 1 - t := sub_nonneg.2 h1
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg h0 hs) (sq_nonneg (a - b))) (add_nonneg (mul_nonneg h0 (by linarith : (0:ℝ) ≤ 2 * a + b)) (mul_nonneg hs (by linarith : (0:ℝ) ≤ a + 2 * b)))]

theorem abs_sub_le_abs_sub_add_abs_sub_add_abs_sub (a b c d : ℝ) : |a - b| ≤ |a - c| + |c - d| + |d - b| := by linarith [abs_sub_le a c d, abs_sub_le a d b]

theorem abs_sub_le_one_sub_mul_of_abs_le_one (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a - b| ≤ 1 - a * b := by
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

theorem two_mul_lt_sq_add_sq_of_ne (a b : ℝ) (h : a ≠ b) : 2 * a * b < a ^ 2 + b ^ 2 := by
  nlinarith [lt_of_le_of_ne (sq_nonneg (a - b)) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr h)))]

theorem two_lt_add_inv_of_ne_one (a : ℝ) (ha : 0 < a) (h : a ≠ 1) : 2 < a + 1 / a := by
  have h1 : 0 < (a - 1) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr h)))
  have key : a + 1 / a - 2 = (a - 1) ^ 2 / a := by
    first
      | (field_simp; ring)
      | field_simp
  linarith [div_pos h1 ha]

theorem two_mul_cube_le_fourth_add_sq (x : ℝ) : 2 * x ^ 3 ≤ x ^ 4 + x ^ 2 := by
  nlinarith [sq_nonneg (x^2 - x)]

theorem four_mul_le_pow_four_add_three (x : ℝ) : 4 * x ≤ x ^ 4 + 3 := by nlinarith [sq_nonneg (x^2-1), sq_nonneg (x-1)]

theorem sq_mul_add_one_le_sq_add_one_mul (a b : ℝ) : (a * b + 1) ^ 2 ≤ (a ^ 2 + 1) * (b ^ 2 + 1) := by linear_combination sq_nonneg (a - b)

theorem sum_pairs_four_le_three_halves_sum_sq (a b c d : ℝ) : a * b + a * c + a * d + b * c + b * d + c * d ≤ 3 / 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (c - d), sq_nonneg (a + b - c - d)]

theorem nine_mul_prod_le_sum_mul_sum_sq (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 9 * (a * b * c) ≤ (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [mul_nonneg ha (sq_nonneg (b-c)), mul_nonneg hb (sq_nonneg (c-a)), mul_nonneg hc (sq_nonneg (a-b)), mul_nonneg ha (sq_nonneg (a-b)), mul_nonneg hb (sq_nonneg (a-b)), mul_nonneg hb (sq_nonneg (b-c)), mul_nonneg hc (sq_nonneg (b-c)), mul_nonneg ha (sq_nonneg (c-a)), mul_nonneg hc (sq_nonneg (c-a))]

theorem sum_le_sq_div_add_sq_div_add_sq_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a + b + c ≤ a ^ 2 / b + b ^ 2 / c + c ^ 2 / a := by
  have h : ∀ x y : ℝ, 0 < y → 2*x - y ≤ x^2/y := fun x y hy => by
    rw [le_div_iff₀ hy]; nlinarith [sq_nonneg (x-y)]
  linarith [h a b hb, h b c hc, h c a ha]

theorem one_add_add_sq_add_cube_le_exp (x : ℝ) (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem log_two_bounds : 69 / 100 < Real.log 2 ∧ Real.log 2 < 7 / 10 := by constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem exp_one_bounds : 2 < Real.exp 1 ∧ Real.exp 1 < 3 := ⟨by linarith [Real.exp_one_gt_d9], by linarith [Real.exp_one_lt_d9]⟩

theorem abs_le_half_sq_add_one (x : ℝ) : |x| ≤ (x ^ 2 + 1) / 2 := by
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

theorem self_le_sq_add_quarter (x : ℝ) : x ≤ x ^ 2 + 1 / 4 := by nlinarith [sq_nonneg (x - 2⁻¹)]

theorem sq_le_abs_of_abs_le_one (x : ℝ) (hx : |x| ≤ 1) : x ^ 2 ≤ |x| := by nlinarith [abs_nonneg x, sq_abs x]

theorem one_add_inv_pow_lt_three (n : ℕ) (hn : 1 ≤ n) : (1 + 1 / (n : ℝ)) ^ n < 3 := by
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc (1 + 1/(n:ℝ))^n ≤ (Real.exp (1/(n:ℝ)))^n :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1/(n:ℝ))]) n
    _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_one_div_cancel hn']
    _ < 3 := by linarith [Real.exp_one_lt_d9]

theorem nat_gcd_sq_le_mul (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : Nat.gcd a b ^ 2 ≤ a * b := by
  rw [sq]
  exact Nat.mul_le_mul (Nat.le_of_dvd ha (Nat.gcd_dvd_left ..)) (Nat.le_of_dvd hb (Nat.gcd_dvd_right ..))

theorem nat_add_le_mul_add_one (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ a * b + 1 := by nlinarith

theorem nat_two_pow_lt_factorial (n : ℕ) (h : 4 ≤ n) : 2 ^ n < n.factorial := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ, Nat.factorial_succ]
    nlinarith [Nat.factorial_pos n]

theorem nat_three_pow_le_factorial (n : ℕ) (h : 7 ≤ n) : 3 ^ n ≤ n.factorial := by
  induction n, h using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ n hn ih =>
    rw [pow_succ, Nat.factorial_succ, mul_comm (n + 1)]
    exact Nat.mul_le_mul ih (by omega)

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
  have := Nat.fib_mono (n.le_add_right 1)
  omega

theorem nat_sum_succ_le_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have := Nat.lt_two_pow_self (n := k)
    omega

theorem abs_cos_sub_one_le_half_sq (x : ℝ) : |Real.cos x - 1| ≤ x ^ 2 / 2 := by
  rw [abs_of_nonpos] <;> linarith [Real.cos_le_one x, Real.one_sub_sq_div_two_le_cos (x := x)]

theorem max_le_sqrt_sq_add_sq (a b : ℝ) : max a b ≤ Real.sqrt (a ^ 2 + b ^ 2) := max_le ((le_abs_self a).trans (Real.abs_le_sqrt (by nlinarith))) ((le_abs_self b).trans (Real.abs_le_sqrt (by nlinarith)))

end Inequalities
