import Mathlib

namespace Inequalities

theorem two_mul_le_sq_add_sq' (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem am_gm_two_sqrt (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a * b) ≤ (a + b) / 2 := by rw [Real.sqrt_le_iff]; constructor <;> nlinarith [two_mul_le_sq_add_sq' a b]

theorem sum_mul_le_sum_sq_three (a b c : ℝ) : a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [two_mul_le_sq_add_sq' a b, two_mul_le_sq_add_sq' b c, two_mul_le_sq_add_sq' c a]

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

theorem telescope_le (f g : ℕ → ℝ) (h0 : f 0 ≤ 0) (h : ∀ k, f (k+1) - f k ≤ g k) (n : ℕ) :
    f n ≤ ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simpa using h0
  | succ k ih => rw [Finset.sum_range_succ]; linarith [h k]

theorem sqrt_le_sum_inv_sqrt (n : ℕ) : Real.sqrt (n : ℝ) ≤ ∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1) := by
  refine telescope_le (fun n : ℕ => Real.sqrt (n:ℝ)) _ (by simp) (fun k => ?_) n
  push_cast
  have h1 : Real.sqrt (k:ℝ) ≤ Real.sqrt ((k:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
  have hsq : Real.sqrt ((k:ℝ)+1) * Real.sqrt ((k:ℝ)+1) = (k:ℝ)+1 := Real.mul_self_sqrt (by positivity)
  have hk : Real.sqrt (k:ℝ) * Real.sqrt (k:ℝ) = k := Real.mul_self_sqrt (by positivity)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (Real.sqrt_nonneg (k:ℝ)) (sub_nonneg.2 h1)]

theorem abs_mul_le_half_sq_add_sq (a b : ℝ) : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by rw [abs_le]; constructor <;> nlinarith [two_mul_le_sq_add_sq' a b, two_mul_le_sq_add_sq' (-a) b]

theorem div_one_add_sq_le_half (x : ℝ) : x / (1 + x ^ 2) ≤ 1 / 2 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [two_mul_le_sq_add_sq' x 1]

theorem div_add_div_ge_two (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 ≤ a / b + b / a := by
  rw [div_add_div _ _ hb.ne' ha.ne', le_div_iff₀ (mul_pos hb ha)]
  nlinarith [two_mul_le_sq_add_sq' a b]

theorem add_mul_inv_add_inv_ge_four (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 ≤ (a + b) * (1 / a + 1 / b) := by
  rw [div_add_div _ _ ha.ne' hb.ne', mul_div_assoc', le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a - b)]

theorem weighted_sq_diff_nonneg (x y z a b c : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ x * (b - c) ^ 2 + y * (c - a) ^ 2 + z * (a - b) ^ 2 := by
  positivity

theorem nesbitt_inequality (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 / 2 ≤ a / (b + c) + b / (a + c) + c / (a + b) := by
  rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [weighted_sq_diff_nonneg (b + c) (a + c) (a + b) a b c (by positivity) (by positivity) (by positivity)]

theorem nat_four_mul_le_sq_add (a b : ℕ) : 4 * a * b ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg ((a:ℤ) - b)]

theorem nat_sum_sq_le_cube (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [Nat.zero_le n, Nat.zero_le (n^2)]

theorem cube_add_ge_mixed (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b + a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by
  nlinarith [sq_nonneg (a - b)]

theorem div_one_add_le_log_one_add (x : ℝ) (hx : -1 < x) : x / (1 + x) ≤ Real.log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  have := hpos.ne'
  rw [show x / (1 + x) = 1 - (1 + x)⁻¹ by field_simp <;> ring]
  exact Real.one_sub_inv_le_log_of_pos hpos

theorem mul_exp_le (x c : ℝ) : x * Real.exp c ≤ Real.exp (x - 1 + c) := by
  rw [Real.exp_add]; gcongr; linarith [Real.add_one_le_exp (x - 1)]

theorem exp_le_inv_one_sub (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (by linarith)]
  have := mul_exp_le (1 - x) x
  rwa [show 1 - x - 1 + x = 0 by ring, Real.exp_zero, mul_comm] at this

theorem mul_one_sub_le_quarter (x : ℝ) : x * (1 - x) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (x - 1/2)]

theorem nat_factorial_le_pow_self (n : ℕ) : n.factorial ≤ n ^ n := Nat.factorial_le_pow n

theorem abs_pow_le_abs_of_abs_lt_one (x : ℝ) (hx : |x| < 1) (n : ℕ) (hn : 1 ≤ n) : |x ^ n| ≤ |x| := by
  rw [abs_pow]
  exact (pow_le_pow_of_le_one (abs_nonneg x) hx.le hn).trans_eq (pow_one _)

theorem pow_succ_le_pow_of_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : x ^ (n + 1) ≤ x ^ n := pow_le_pow_of_le_one h0 h1 n.le_succ

theorem abs_sin_add_cos_le_sqrt_two (x : ℝ) : |Real.sin x + Real.cos x| ≤ Real.sqrt 2 := by
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (Real.sin x - Real.cos x), Real.sin_sq_add_cos_sq x]

theorem sqrt_le_half_add_one (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ≤ (x + 1) / 2 := by nlinarith [two_mul_le_sq_add_sq' (Real.sqrt x) 1, Real.sq_sqrt hx]

theorem min_le_midpoint_le_max (a b : ℝ) : min a b ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ max a b := ⟨by linarith [min_le_left a b, min_le_right a b], by linarith [le_max_left a b, le_max_right a b]⟩

theorem young_inequality_eps (a b ε : ℝ) (hε : 0 < ε) : a * b ≤ ε * a ^ 2 / 2 + b ^ 2 / (2 * ε) := by
  nlinarith [two_mul_le_sq_add_sq' (ε * a) b, div_mul_cancel₀ (b ^ 2) (by positivity : 2 * ε ≠ 0)]

theorem titu_two_terms (a b x y : ℝ) (hx : 0 < x) (hy : 0 < y) : (a + b) ^ 2 / (x + y) ≤ a ^ 2 / x + b ^ 2 / y := by
  rw [div_add_div _ _ hx.ne' hy.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (a*y - b*x)]

theorem two_mul_abs_le_abs_add_add_abs_sub (a b : ℝ) : 2 * |a| ≤ |a + b| + |a - b| := by
  rw [← abs_two, ← abs_mul]
  convert abs_add_le (a + b) (a - b) using 2
  ring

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

theorem three_mul_prod_le_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 3 * a * b * c ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  have h := weighted_sq_diff_nonneg (a+b+c) (a+b+c) (a+b+c) a b c (by positivity) (by positivity) (by positivity)
  nlinarith [h]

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

theorem four_mul_le_sq_add_real (a b : ℝ) : 4 * a * b ≤ (a + b) ^ 2 := four_mul_le_sq_add a b

theorem mul_mul_sum_le_fourth_pow_sum (a b c : ℝ) : a * b * c * (a + b + c) ≤ a ^ 4 + b ^ 4 + c ^ 4 := by
  nlinarith [sq_nonneg (a^2 - b^2), sq_nonneg (b^2 - c^2), sq_nonneg (c^2 - a^2), sq_nonneg (a*b - b*c), sq_nonneg (b*c - c*a), sq_nonneg (c*a - a*b)]

theorem eight_mul_le_prod_add_pairs (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 8 * a * b * c ≤ (a + b) * (b + c) * (c + a) := by
  nlinarith [weighted_sq_diff_nonneg a b c a b c ha hb hc]

theorem div_le_add_div_add_of_le (a b c : ℝ) (hb : 0 < b) (hc : 0 ≤ c) (hab : a ≤ b) : a / b ≤ (a + c) / (b + c) := by
  rw [div_le_div_iff₀ hb (by linarith)]
  nlinarith

theorem one_sub_le_inv_one_add (x : ℝ) (hx : -1 < x) : 1 - x ≤ 1 / (1 + x) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg x]

theorem harmonic_mean_le_arith_mean (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 * a * b / (a + b) ≤ (a + b) / 2 := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg (a - b)]

theorem min_le_sqrt_mul_le_max (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : min a b ≤ Real.sqrt (a * b) ∧ Real.sqrt (a * b) ≤ max a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact ⟨(Real.sqrt_sq ha).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith)), (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hb)⟩
  · rw [min_eq_right h, max_eq_left h]
    exact ⟨(Real.sqrt_sq hb).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith)), (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq ha)⟩

theorem L (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := two_mul_le_add_sq a b

theorem sum_mul_le_third_of_sum_eq_one (a b c : ℝ) (h : a + b + c = 1) : a * b + b * c + c * a ≤ 1 / 3 := by
  nlinarith [L a b, L b c, L c a]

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

theorem nat_two_mul_fib_le_fib_add_two (n : ℕ) : 2 * Nat.fib n ≤ Nat.fib (n + 2) := by rw [Nat.fib_add_two]; have := Nat.fib_mono (n.le_add_right 1); omega

theorem sum_geom_half_le_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i ≤ 2 := sum_geometric_two_le n

theorem sq_card_le_sum_mul_sum_inv (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (n : ℕ) : (n : ℝ) ^ 2 ≤ (∑ i ∈ Finset.range n, a i) * ∑ i ∈ Finset.range n, 1 / a i := by
  have e1 : ∀ i, Real.sqrt (a i) * (1 / Real.sqrt (a i)) = 1 :=
    fun i => mul_one_div_cancel (Real.sqrt_pos.2 (ha i)).ne'
  have e2 : ∀ i, Real.sqrt (a i) ^ 2 = a i := fun i => Real.sq_sqrt (ha i).le
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun i => Real.sqrt (a i)) (fun i => 1 / Real.sqrt (a i))
  simpa only [div_pow, one_pow, e1, e2, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using h

theorem pow_five_add_ge_mixed (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b ^ 3 + a ^ 3 * b ^ 2 ≤ a ^ 5 + b ^ 5 := by
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (a-b)) (add_nonneg ha hb)) (add_nonneg (add_nonneg (sq_nonneg a) (mul_nonneg ha hb)) (sq_nonneg b))]

theorem sum_mul_sum_sq_le_three_mul_sum_cube (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) ≤ 3 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (a-c)]

theorem sqrt_le_half_sqrt_add_div (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) : Real.sqrt a ≤ Real.sqrt b / 2 + a / (2 * Real.sqrt b) := by
  have hs := Real.sqrt_pos.2 hb
  have h : 2 * Real.sqrt b * (a / (2 * Real.sqrt b)) = a := by field_simp
  nlinarith [sq_nonneg (Real.sqrt b - Real.sqrt a), Real.sq_sqrt ha]

theorem one_sub_inv_pow_le_exp_neg_one (n : ℕ) (hn : 1 ≤ n) : (1 - 1 / (n : ℝ)) ^ n ≤ Real.exp (-1) := Real.one_sub_div_pow_le_exp_neg (by exact_mod_cast hn)

theorem midpoint_le_of_convexOn {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f) {a b : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) : 2 * f ((a + b) / 2) ≤ f a + f b := by
  have := hf.2 ha hb (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at this
  rw [show (a + b) / 2 = 1/2 * a + 1/2 * b by ring]
  linarith

theorem two_mul_exp_midpoint_le_add_exp (x y : ℝ) : 2 * Real.exp ((x + y) / 2) ≤ Real.exp x + Real.exp y := midpoint_le_of_convexOn convexOn_exp (Set.mem_univ x) (Set.mem_univ y)

theorem int_floor_add_le_add_floor_add_one (x y : ℝ) : ⌊x + y⌋ ≤ ⌊x⌋ + ⌊y⌋ + 1 := by linarith [Int.le_floor_add_floor x y]

theorem nat_min_le_add_div_two_le_max (a b : ℕ) : min a b ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ max a b := by omega

theorem nat_choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2 ^ n := by exact Nat.choose_le_two_pow ..

theorem nat_fib_sq_le_mul_fib_succ (n : ℕ) : Nat.fib n ^ 2 ≤ Nat.fib n * Nat.fib (n + 1) := (pow_two _).trans_le (Nat.mul_le_mul le_rfl (Nat.fib_mono n.le_succ))

theorem nat_one_add_mul_le_one_add_pow (x n : ℕ) : 1 + n * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    nlinarith [Nat.zero_le (k*x*x), Nat.zero_le x]

theorem one_sub_half_sq_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos (x := x)

theorem two_div_one_add_mul_le_inv_sq_sum (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : 1 ≤ a * b) : 2 / (1 + a * b) ≤ 1 / (1 + a ^ 2) + 1 / (1 + b ^ 2) := by
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 hab) (sq_nonneg (a - b))]

theorem rearrangement_two_terms (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : a * d + b * c ≤ a * c + b * d := by nlinarith

theorem sqrt_two_lt_three_halves : Real.sqrt 2 < 3 / 2 := by
  rw [Real.sqrt_lt'] <;> norm_num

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
  nlinarith [two_mul_le_sq_add_sq' a b, two_mul_le_sq_add_sq' b c, two_mul_le_sq_add_sq' c d, two_mul_le_sq_add_sq' d a]

theorem two_mul_sum_le_sum_sq_add_three (a b c : ℝ) : 2 * (a + b + c) ≤ a ^ 2 + b ^ 2 + c ^ 2 + 3 := by
  nlinarith [two_mul_le_sq_add_sq' a 1, two_mul_le_sq_add_sq' b 1, two_mul_le_sq_add_sq' c 1]

theorem eight_ninths_mul_le_prod_add_pairs (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 8 / 9 * ((a + b + c) * (a * b + b * c + c * a)) ≤ (a + b) * (b + c) * (c + a) := by
  nlinarith [weighted_sq_diff_nonneg a b c a b c ha hb hc]

theorem abs_add_abs_le_abs_add_add_abs_sub (a b : ℝ) : |a| + |b| ≤ |a + b| + |a - b| := by
  rcases abs_cases a with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases b with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  linarith [le_abs_self (a+b), neg_le_abs (a+b), le_abs_self (a-b), neg_le_abs (a-b)]

theorem abs_max_sub_max_le_max_abs_sub (a b c d : ℝ) : |max a b - max c d| ≤ max |a - c| |b - d| := abs_max_sub_max_le_max a b c d

theorem int_floor_add_floor_le_floor_add (x y : ℝ) : Int.floor x + Int.floor y ≤ Int.floor (x + y) := Int.le_floor_add x y

theorem int_ceil_add_le_ceil_add_ceil (x y : ℝ) : Int.ceil (x + y) ≤ Int.ceil x + Int.ceil y := Int.ceil_add_le x y

theorem abs_sin_sub_sin_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  have h1 := @Real.abs_sin_le_abs ((x - y) / 2)
  have h2 := Real.abs_cos_le_one ((x + y) / 2)
  have h3 : |(x - y) / 2| = |x - y| / 2 := by rw [abs_div, abs_two]
  rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_two]
  have h5 := mul_nonneg (sub_nonneg.mpr h2) (abs_nonneg (Real.sin ((x - y) / 2)))
  nlinarith [abs_nonneg (Real.sin ((x - y) / 2)), abs_nonneg (Real.cos ((x + y) / 2))]

theorem mul_exp_neg_le_exp_neg_one (x : ℝ) : x * Real.exp (-x) ≤ Real.exp (-1) := by
  convert mul_exp_le x (-x) using 2; ring

theorem four_le_inv_add_inv_of_add_eq_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + b = 1) : 4 ≤ 1 / a + 1 / b := by
  rw [div_add_div _ _ ha.ne' hb.ne', le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a-b)]

theorem nine_le_one_add_inv_mul_of_add_eq_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + b = 1) : 9 ≤ (1 + 1 / a) * (1 + 1 / b) := by
  rw [one_add_div ha.ne', one_add_div hb.ne', div_mul_div_comm, le_div_iff₀ (mul_pos ha hb)]
  nlinarith [sq_nonneg (a - b)]

theorem third_le_sum_sq_of_sum_eq_one (a b c : ℝ) (h : a + b + c = 1) : 1 / 3 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [L a b, L b c, L c a]

theorem abs_sqrt_sub_sqrt_le_sqrt_abs_sub (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  apply Real.abs_le_sqrt
  rcases le_total a b with h | h <;> nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_le_sqrt h, Real.sqrt_nonneg a, Real.sqrt_nonneg b, le_abs_self (a-b), neg_abs_le (a-b)]

theorem abs_div_one_add_sq_le_half (x : ℝ) : |x / (1 + x ^ 2)| ≤ 1 / 2 := by
  rw [abs_div, div_le_iff₀ (by positivity)]
  nlinarith [two_mul_le_sq_add_sq' |x| 1, sq_abs x, le_abs_self (1 + x^2)]

theorem min_le_harmonic_mean_le_max (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : min a b ≤ 2 * a * b / (a + b) ∧ 2 * a * b / (a + b) ≤ max a b := by
  have hab : 0 < a + b := by linarith
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h, le_div_iff₀ hab, div_le_iff₀ hab]
    constructor <;> nlinarith
  · rw [min_eq_right h, max_eq_left h, le_div_iff₀ hab, div_le_iff₀ hab]
    constructor <;> nlinarith

theorem sqrt_sq_add_one_between (x : ℝ) (hx : 0 ≤ x) : x ≤ Real.sqrt (x ^ 2 + 1) ∧ Real.sqrt (x ^ 2 + 1) ≤ x + 1 := by apply_rules [And.intro, Real.le_sqrt_of_sq_le, Real.sqrt_le_iff.mpr] <;> nlinarith

theorem exp_one_mul_le_exp (x : ℝ) : Real.exp 1 * x ≤ Real.exp x := by
  have := mul_exp_le x 1
  rwa [sub_add_cancel, mul_comm] at this

theorem sq_le_exp_of_nonneg (x : ℝ) (hx : 0 ≤ x) : x ^ 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  nlinarith [mul_nonneg hx (sq_nonneg (x - 3/2))]

theorem pow_midpoint_le_midpoint_pow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : ((a + b) / 2) ^ n ≤ (a ^ n + b ^ n) / 2 := by
  have := midpoint_le_of_convexOn (convexOn_pow n) (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
  linarith

theorem nat_sum_pow_le_pow_succ (n k : ℕ) : ∑ i ∈ Finset.range n, i ^ k ≤ n ^ (k + 1) := (Finset.sum_le_card_nsmul (Finset.range n) (· ^ k) (n ^ k) fun i hi => Nat.pow_le_pow_left (Finset.mem_range.mp hi).le k).trans (by simp [pow_succ'])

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

theorem exp_neg_le_one_sub_half (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp (-x) ≤ 1 - x / 2 := by
  have hm : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add]; simp
  refine le_of_mul_le_mul_right ?_ (Real.exp_pos x)
  rw [hm]
  nlinarith [mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg h0) (by linarith : (0:ℝ) ≤ 1 - x/2), mul_nonneg h0 (mul_nonneg (sub_nonneg.2 h1) (by linarith : (0:ℝ) ≤ 1 + x))]

theorem half_mul_le_log_one_add (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x / 2 ≤ Real.log (1 + x) := by
  have hpos : (0:ℝ) < 1 + x := by linarith
  nlinarith [Real.one_sub_inv_le_log_of_pos hpos, div_le_div_of_nonneg_left h0 hpos (by linarith : 1 + x ≤ 2), inv_mul_cancel₀ hpos.ne']

theorem mul_div_add_le_quarter_add (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a * b / (a + b) ≤ (a + b) / 4 := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg (a - b)]

theorem prod_le_one_twenty_seventh_of_sum_eq_one (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) : a * b * c ≤ 1 / 27 := by
  obtain rfl : c = 1 - a - b := by linarith
  nlinarith [weighted_sq_diff_nonneg a b (1 - a - b) a b (1 - a - b) ha hb hc, weighted_sq_diff_nonneg 1 1 1 a b (1 - a - b) zero_le_one zero_le_one zero_le_one]

theorem abs_add_le_one_add_mul_of_abs_le_one (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a + b| ≤ 1 + a * b := by
  obtain ⟨h1, h2⟩ := abs_le.mp ha
  obtain ⟨h3, h4⟩ := abs_le.mp hb
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  linarith [Real.exp_one_lt_d9]

theorem add_inv_le_div_sq_add_div_sq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 1 / a + 1 / b ≤ a / b ^ 2 + b / a ^ 2 := by
  have h : a / b ^ 2 + b / a ^ 2 - (1 / a + 1 / b) = (a + b) * (a - b) ^ 2 / (a ^ 2 * b ^ 2) := by
    field_simp
    ring
  rw [← sub_nonneg, h]
  positivity

theorem abs_abs_sub_abs_le_abs_add (a b : ℝ) : |(|a| - |b|)| ≤ |a + b| := by simpa using abs_abs_sub_abs_le_abs_sub a (-b)

theorem cube_add_le_four_mul_cube_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  nlinarith [sq_nonneg (a - b)]

theorem le_exp_sub_one (x : ℝ) : x ≤ Real.exp (x - 1) := by simpa using mul_exp_le x 0

theorem quarter_le_sum_sq_four_of_sum_eq_one (a b c d : ℝ) (h : a + b + c + d = 1) : 1 / 4 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  nlinarith [L a b, L c d, L (a + b) (c + d)]

theorem nat_sum_succ_le_sq (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) ≤ n ^ 2 := by induction n <;> simp [Finset.sum_range_succ] <;> nlinarith

theorem one_sub_inv_succ_le_sum_inv_sq (n : ℕ) : 1 - 1 / ((n : ℝ) + 1) ≤ ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ^ 2 := telescope_le (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) _ (by simp) (fun k => by
    have hk : (0:ℝ) ≤ k := k.cast_nonneg
    push_cast
    rw [sub_sub_sub_cancel_left, div_sub_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hk]) n

theorem cube_div_three_sub_sq_div_two_le_sum_sq (n : ℕ) : (n : ℝ) ^ 3 / 3 - (n : ℝ) ^ 2 / 2 ≤ ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith

theorem abs_sin_add_abs_cos_le_sqrt_two (x : ℝ) : |Real.sin x| + |Real.cos x| ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by nlinarith [sq_abs (Real.sin x), sq_abs (Real.cos x), Real.sin_sq_add_cos_sq x, sq_nonneg (|Real.sin x| - |Real.cos x|)])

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

theorem four_mul_le_pow_four_add_three (x : ℝ) : 4 * x ≤ x ^ 4 + 3 := by
  nlinarith [two_mul_le_sq_add_sq' (x^2) 1, two_mul_le_sq_add_sq' x 1]

theorem sum_pairs_four_le_three_halves_sum_sq (a b c d : ℝ) : a * b + a * c + a * d + b * c + b * d + c * d ≤ 3 / 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (c - d), sq_nonneg (a + b - c - d)]

theorem one_add_add_sq_add_cube_le_exp (x : ℝ) (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem log_two_bounds : 69 / 100 < Real.log 2 ∧ Real.log 2 < 7 / 10 := by constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem sq_le_abs_of_abs_le_one (x : ℝ) (hx : |x| ≤ 1) : x ^ 2 ≤ |x| := by nlinarith [abs_nonneg x, sq_abs x]

theorem one_add_inv_pow_lt_three (n : ℕ) (hn : 1 ≤ n) : (1 + 1 / (n : ℝ)) ^ n < 3 := by
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc (1 + 1/(n:ℝ))^n ≤ (Real.exp (1/(n:ℝ)))^n :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1/(n:ℝ))]) n
    _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_one_div_cancel hn']
    _ < 3 := by linarith [Real.exp_one_lt_d9]

theorem nat_add_le_mul_add_one (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ a * b + 1 := by nlinarith

theorem nat_two_pow_lt_factorial (n : ℕ) (h : 4 ≤ n) : 2 ^ n < n.factorial := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ, Nat.factorial_succ]
    nlinarith [Nat.factorial_pos n]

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

theorem max_le_sqrt_sq_add_sq (a b : ℝ) : max a b ≤ Real.sqrt (a ^ 2 + b ^ 2) := max_le ((le_abs_self a).trans (Real.abs_le_sqrt (by nlinarith))) ((le_abs_self b).trans (Real.abs_le_sqrt (by nlinarith)))

end Inequalities
