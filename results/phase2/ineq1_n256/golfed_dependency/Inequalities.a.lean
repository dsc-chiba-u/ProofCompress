import Mathlib

namespace Inequalities

theorem am_gm_two_sqrt (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a * b) ≤ (a + b) / 2 := by
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith [sq_nonneg (a - b)]

theorem two_mul_le_sq_add_sq (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := two_mul_le_add_sq a b

theorem cauchy_schwarz_two_dim (a b c d : ℝ) : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a * d - b * c)]

theorem abs_add_three_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := abs_add_three a b c

theorem bernoulli_quadratic_lower_bound (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : 1 + (n : ℝ) * x + ((n : ℝ) * ((n : ℝ) - 1)) / 2 * x ^ 2 ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : 0 ≤ (k:ℝ)*((k:ℝ)-1) := by
      rcases k with _ | k
      · simp
      · push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    rw [pow_succ (1 + x)]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : (0:ℝ) ≤ 1 + x), mul_nonneg h1 (pow_nonneg hx 3)]

theorem sq_le_two_pow_of_four_le (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => nlinarith [pow_succ 2 n]

theorem two_pow_le_factorial_succ (n : ℕ) : 2 ^ n ≤ (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ (n+1), pow_succ']
    exact Nat.mul_le_mul (by omega) ih

theorem sum_inv_mul_succ_lt_one (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) < 1 := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = 1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  exact (h n).trans_lt (sub_lt_self _ (by positivity))

theorem sum_inv_sq_le_two_sub_inv (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (1 : ℝ) / ((i : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h : (1:ℝ)/((k:ℝ)+1+1)^2 ≤ 1/((k:ℝ)+1) - 1/((k:ℝ)+1+1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
    push_cast
    linarith

theorem nesbitt_inequality (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 / 2 ≤ a / (b + c) + b / (c + a) + c / (a + b) := by
  rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (add_pos ha hb).le (sq_nonneg (a-b)), mul_nonneg (add_pos hb hc).le (sq_nonneg (b-c)), mul_nonneg (add_pos hc ha).le (sq_nonneg (c-a))]

theorem sq_sum_three_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

theorem amgm_two (x y : ℝ) : x * y ≤ (x ^ 2 + y ^ 2) / 2 := by
  nlinarith [sq_nonneg (x - y)]

theorem sum_mul_le_sum_sq_three (a b c : ℝ) : a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [amgm_two a b, amgm_two b c, amgm_two c a]

theorem add_inv_ge_two (a : ℝ) (ha : 0 < a) : 2 ≤ a + 1 / a := by
  rw [add_div' _ _ _ ha.ne', le_div_iff₀ ha]
  nlinarith [sq_nonneg (a-1)]

theorem div_add_div_ge_two (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 ≤ a / b + b / a := by
  rw [div_add_div _ _ hb.ne' ha.ne', le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a - b)]

theorem add_mul_inv_add_inv_ge_four (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 ≤ (a + b) * (1 / a + 1 / b) := by
  rw [div_add_div _ _ ha.ne' hb.ne', mul_div_assoc', le_div_iff₀ (mul_pos ha hb)]
  nlinarith [sq_nonneg (a - b)]

theorem harmonic_mean_le_arith_mean (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 * a * b / (a + b) ≤ (a + b) / 2 := by
  rw [div_le_iff₀ (add_pos ha hb)]; nlinarith [sq_nonneg (a - b)]

theorem mixed_cubes_le_sum_cubes (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b + a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by
  nlinarith [sq_nonneg (a - b)]

theorem sq_add_sq_add_one_ge (x y : ℝ) : x + y + x * y ≤ x ^ 2 + y ^ 2 + 1 := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x + y - 2)]

theorem sqrt_add_le_add_sqrt (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]⟩

theorem two_mul_le_sq_add_sq_half (x y : ℝ) : x * y ≤ (x ^ 2 + y ^ 2) / 2 := by
  nlinarith [sq_nonneg (x - y)]

theorem sqrt_le_half_add_one (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ≤ (x + 1) / 2 := by nlinarith [two_mul_le_sq_add_sq_half (Real.sqrt x) 1, Real.sq_sqrt hx]

theorem one_sub_inv_le_log (x : ℝ) (hx : 0 < x) : 1 - 1 / x ≤ Real.log x := by simpa [one_div] using Real.one_sub_inv_le_log_of_pos hx

theorem four_mul_le_add_sq_nat (a b : ℕ) : 4 * a * b ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg ((a:ℤ) - b)]

theorem factorial_le_pow_self (n : ℕ) : n.factorial ≤ n ^ n := Nat.factorial_le_pow n

theorem choose_le_two_pow_self (n k : ℕ) : n.choose k ≤ 2 ^ n := Nat.choose_le_two_pow n k

theorem sum_range_sq_le_cube_nat (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [Nat.zero_le n, Nat.zero_le (n^2)]

theorem arith_mean_le_quadratic_mean (a b : ℝ) : (a + b) / 2 ≤ Real.sqrt ((a ^ 2 + b ^ 2) / 2) := (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (a - b)]))

theorem sq_lt_one_of_abs_lt_one (x : ℝ) (h : |x| < 1) : x ^ 2 < 1 := by
  obtain ⟨a, b⟩ := abs_lt.mp h
  nlinarith

theorem pow_succ_lt_pow_of_lt_one (x : ℝ) (h0 : 0 < x) (h1 : x < 1) (n : ℕ) : x ^ (n + 1) < x ^ n := pow_succ x n ▸ mul_lt_of_lt_one_right (pow_pos h0 n) h1

theorem sum_range_cast_le_half_sq (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> nlinarith

theorem two_mul_add_one_le_two_pow (n : ℕ) (hn : 3 ≤ n) : 2 * n + 1 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction <;> simp [pow_succ] at * <;> omega

theorem cube_le_three_pow (n : ℕ) : n ^ 3 ≤ 3 ^ n := by
  rcases lt_or_ge n 3 with h | h
  · interval_cases n <;> norm_num
  · induction n, h using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [pow_succ 3]
      nlinarith [Nat.zero_le (m^3), Nat.zero_le (m^2), Nat.zero_le m]

theorem exp_tangent_le (a x : ℝ) : Real.exp a * (1 + x - a) ≤ Real.exp x := by
  rw [show Real.exp x = Real.exp a * Real.exp (x - a) by rw [← Real.exp_add]; ring_nf]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (x - a)]) (Real.exp_pos a).le

theorem exp_le_inv_one_sub (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (by linarith)]
  simpa using exp_tangent_le x 0

theorem sin_mul_cos_le_half (x : ℝ) : Real.sin x * Real.cos x ≤ 1 / 2 := by
  nlinarith [sq_nonneg (Real.sin x - Real.cos x), Real.sin_sq_add_cos_sq x]

theorem neg_half_sq_add_sq_le_mul (a b : ℝ) : -((a ^ 2 + b ^ 2) / 2) ≤ a * b := by
  nlinarith [sq_nonneg (a + b)]

theorem min_le_avg_and_avg_le_max (a b : ℝ) : min a b ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ max a b := ⟨by linarith [min_le_left a b, min_le_right a b], by linarith [le_max_left a b, le_max_right a b]⟩

theorem abs_mul_le_half_sq_add_sq (a b : ℝ) : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
  rw [abs_mul, ← sq_abs a, ← sq_abs b]
  exact two_mul_le_sq_add_sq_half _ _

theorem lt_sqrt_mul_lt_of_lt (a b : ℝ) (ha : 0 < a) (hab : a < b) : a < Real.sqrt (a * b) ∧ Real.sqrt (a * b) < b := ⟨(Real.lt_sqrt ha.le).2 (by nlinarith), (Real.sqrt_lt' (by linarith)).2 (by nlinarith)⟩

theorem sq_sum_le_card_mul_sum_sq (f : ℕ → ℝ) (n : ℕ) : (∑ i ∈ Finset.range n, f i) ^ 2 ≤ (n : ℝ) * ∑ i ∈ Finset.range n, (f i) ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1:ℝ)) f

theorem abs_sum_le_card_mul_bound (f : ℕ → ℝ) (M : ℝ) (h : ∀ i, |f i| ≤ M) (n : ℕ) : |∑ i ∈ Finset.range n, f i| ≤ (n : ℝ) * M := (Finset.abs_sum_le_sum_abs _ _).trans (by simpa using Finset.sum_le_card_nsmul (Finset.range n) _ M fun i _ => h i)

theorem nat_avg_le_max (a b : ℕ) : (a + b) / 2 ≤ max a b := by omega

theorem fib_le_two_pow (n : ℕ) : Nat.fib n ≤ 2 ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [Nat.fib_add_two, pow_succ, pow_succ]
      have h1 := ih n (by omega)
      have h2 := ih (n+1) (by omega)
      rw [pow_succ] at h2
      omega

theorem four_mul_one_sub_le_one (x : ℝ) : 4 * x * (1 - x) ≤ 1 := by
  nlinarith [sq_nonneg (2*x - 1)]

theorem quartic_minus_linear_nonneg (x : ℝ) : 0 ≤ x ^ 4 - 4 * x + 3 := by nlinarith [sq_nonneg (x^2-1), sq_nonneg (x-1)]

theorem wsq {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2 := by
  positivity

theorem eight_mul_le_prod_sums (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 8 * a * b * c ≤ (a + b) * (b + c) * (c + a) := by
  nlinarith [wsq ha hb hc]

theorem am_gm_three (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : a * b * c ≤ ((a + b + c) / 3) ^ 3 := by
  nlinarith [two_mul_le_sq_add_sq_half a b, two_mul_le_sq_add_sq_half b c, two_mul_le_sq_add_sq_half c a, mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg ha hc]

theorem one_sub_le_inv_one_add (x : ℝ) (hx : 0 ≤ x) : 1 - x ≤ 1 / (1 + x) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith

theorem div_one_add_le_self (x : ℝ) (hx : 0 ≤ x) : x / (1 + x) ≤ x := div_le_self hx (by linarith)

theorem abs_div_one_add_sq_le_half (x : ℝ) : |x / (1 + x ^ 2)| ≤ 1 / 2 := by
  rw [abs_div, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x, le_abs_self (1 + x ^ 2)]

theorem add_div_one_add_le_sum_div (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) / (1 + a + b) ≤ a / (1 + a) + b / (1 + b) := by
  rw [add_div]
  exact add_le_add (div_le_div_of_nonneg_left ha (by linarith) (by linarith)) (div_le_div_of_nonneg_left hb (by linarith) (by linarith))

theorem three_quarters_le_sq_sub_add_one (x : ℝ) : 3 / 4 ≤ x ^ 2 - x + 1 := by
  nlinarith [sq_nonneg (x - 1/2)]

theorem sq_sum_four_le (a b c d : ℝ) : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a + b - c - d), sq_nonneg (a - b + c - d), sq_nonneg (a - b - c + d)]

theorem am_gm_four (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) : a * b * c * d ≤ ((a + b + c + d) / 4) ^ 4 := by
  have h1 : a*b ≤ ((a+b)/2)^2 := by nlinarith [sq_nonneg (a-b)]
  have h2 : c*d ≤ ((c+d)/2)^2 := by nlinarith [sq_nonneg (c-d)]
  have h3 : ((a+b)/2)*((c+d)/2) ≤ ((a+b+c+d)/4)^2 := by
    nlinarith [sq_nonneg (a+b-c-d)]
  nlinarith [mul_le_mul h1 h2 (by positivity) (by positivity), pow_le_pow_left₀ (by positivity) h3 2]

theorem three_mul_prod_le_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 3 * a * b * c ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]

theorem mixed_fourth_le_sum_fourth (a b : ℝ) : a ^ 3 * b + a * b ^ 3 ≤ a ^ 4 + b ^ 4 := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a+b)]

theorem three_mul_pairwise_le_sq_sum (a b c : ℝ) : 3 * (a * b + b * c + c * a) ≤ (a + b + c) ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem log_le_div_exp_one (x : ℝ) (hx : 0 < x) : Real.log x ≤ x / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx (Real.exp_pos 1))
  rw [Real.log_div hx.ne' (by positivity), Real.log_exp] at h
  linarith

theorem sqrt_le_self_of_one_le (x : ℝ) (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  rw [Real.sqrt_le_iff]
  constructor <;> nlinarith

theorem sum_inv_sqrt_le_two_sqrt (n : ℕ) : ∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have ha2 := Real.sq_sqrt (by positivity : (0:ℝ) ≤ n+1)
    have hb2 := Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    have key : 1 / √((n:ℝ)+1) ≤ 2 * √((n:ℝ)+1) - 2 * √(n:ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (√((n:ℝ)+1) - √(n:ℝ))]
    push_cast
    linarith

theorem sum_range_cube_le_quarter_pow_four (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 / 4 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [sq_nonneg (k:ℝ), (k.cast_nonneg : (0:ℝ) ≤ k)]

theorem choose_le_pow_self (n k : ℕ) : n.choose k ≤ n ^ k := (Nat.choose_le_descFactorial n k).trans (Nat.descFactorial_le_pow n k)

theorem central_binom_le_four_pow (n : ℕ) : Nat.choose (2 * n) n ≤ 4 ^ n := (Nat.choose_le_two_pow _ _).trans (by rw [pow_mul]; norm_num)

theorem two_mul_add_one_le_three_pow (n : ℕ) : 2 * n + 1 ≤ 3 ^ n := by
  induction n <;> simp [pow_succ] at * <;> omega

theorem one_sub_pow_mul_one_add_mul_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : (1 - x) ^ n * (1 + (n : ℝ) * x) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [pow_succ]
    nlinarith [mul_nonneg (pow_nonneg (sub_nonneg.2 h1) k) (mul_nonneg (by positivity : (0:ℝ) ≤ k+1) (sq_nonneg x))]

theorem cyclic_div_ge_three (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 ≤ a / b + b / c + c / a := by
  have key : 3 * (a * b * c) ≤ a^2*c + b^2*a + c^2*b := by
    rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total c a with h3 | h3 <;>
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
      mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3),
      mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3),
      mul_pos ha hb, mul_pos hb hc, mul_pos ha hc,
      sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a),
      mul_nonneg ha.le (sq_nonneg (b-c)), mul_nonneg ha.le (sq_nonneg (a-b)),
      mul_nonneg ha.le (sq_nonneg (c-a)),
      mul_nonneg hb.le (sq_nonneg (b-c)), mul_nonneg hb.le (sq_nonneg (a-b)),
      mul_nonneg hb.le (sq_nonneg (c-a)),
      mul_nonneg hc.le (sq_nonneg (b-c)), mul_nonneg hc.le (sq_nonneg (a-b)),
      mul_nonneg hc.le (sq_nonneg (c-a))]
  rw [div_add_div _ _ hb.ne' hc.ne', div_add_div _ _ (by positivity) ha.ne', le_div_iff₀ (by positivity)]
  nlinarith [key]

theorem le_of_sub_eq_div_nonneg {x y p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : x - y = p / q) : y ≤ x := by
  have := div_nonneg hp hq
  linarith

theorem sum_mul_sum_inv_ge_nine (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 9 ≤ (a + b + c) * (1 / a + 1 / b + 1 / c) := le_of_sub_eq_div_nonneg (p := a*(b-c)^2 + b*(c-a)^2 + c*(a-b)^2) (q := a*b*c) (by positivity) (by positivity) (by field_simp; ring)

theorem two_mul_sub_le_sq_div (a b : ℝ) (hb : 0 < b) : 2 * a - b ≤ a ^ 2 / b := by
  rw [le_div_iff₀ hb]
  nlinarith [sq_nonneg (a - b)]

theorem titu_two_terms (a b x y : ℝ) (hx : 0 < x) (hy : 0 < y) : (a + b) ^ 2 / (x + y) ≤ a ^ 2 / x + b ^ 2 / y := by
  rw [div_add_div _ _ hx.ne' hy.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (a*y-b*x), mul_pos hx hy]

theorem three_mul_prod_sum_le_sq_pairwise (a b c : ℝ) : 3 * (a * b * c * (a + b + c)) ≤ (a * b + b * c + c * a) ^ 2 := by
  nlinarith [sq_nonneg (2*a*b - b*c - c*a), sq_nonneg (b*c - c*a)]

theorem harmonic_le_geometric_mean (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 * a * b / (a + b) ≤ Real.sqrt (a * b) := by
  have hs := Real.sqrt_nonneg (a * b)
  have hss := Real.mul_self_sqrt (mul_pos ha hb).le
  have h : √(a * b) ≤ (a + b) / 2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (a - b)]⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h hs]

theorem sq_mul_one_sub_le_four_div_27 (x : ℝ) (hx : 0 ≤ x) : x ^ 2 * (1 - x) ≤ 4 / 27 := by
  nlinarith [mul_nonneg hx (sq_nonneg (x-2/3)), sq_nonneg (x-2/3)]

theorem abs_chebyshev_three_le_one (x : ℝ) (hx : |x| ≤ 1) : |4 * x ^ 3 - 3 * x| ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  exact abs_le.mpr ⟨by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ x + 1) (sq_nonneg (2*x-1))], by nlinarith [mul_nonneg (sub_nonneg.2 h2) (sq_nonneg (2*x+1))]⟩

theorem sum_range_sq_le_cube_div_three (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 / 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]

theorem one_add_sum_le_prod_one_add (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) : 1 + ∑ i ∈ Finset.range n, f i ≤ ∏ i ∈ Finset.range n, (1 + f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (hf n), mul_nonneg (Finset.sum_nonneg fun i (_ : i ∈ Finset.range n) => hf i) (hf n)]

theorem sqrt_sub_sqrt_le_sqrt_sub (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : Real.sqrt b - Real.sqrt a ≤ Real.sqrt (b - a) := by
  have h : Real.sqrt b ≤ Real.sqrt (b - a) + Real.sqrt a :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [Real.sq_sqrt ha, Real.sq_sqrt (sub_nonneg.2 hab), mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg (b - a))]⟩
  linarith

theorem two_mul_le_sq_add_sq_nat (a b : ℕ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  zify
  nlinarith [sq_nonneg ((a:ℤ) - b)]

theorem factorial_mul_factorial_le_factorial_double (n : ℕ) : n.factorial * n.factorial ≤ (2 * n).factorial := Nat.le_of_dvd (Nat.factorial_pos _) (two_mul n ▸ Nat.factorial_mul_factorial_dvd_factorial_add n n)

theorem two_pow_le_factorial_of_four_le (n : ℕ) (hn : 4 ≤ n) : 2 ^ n ≤ n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ', Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

theorem add_inv_le_sq_add_inv_sq (x : ℝ) (hx : 0 < x) : x + 1 / x ≤ x ^ 2 + 1 / x ^ 2 := by
  have hy : 0 < 1 / x := by positivity
  have hxy : x * (1 / x) = 1 := by field_simp
  rw [← one_div_pow]
  generalize 1 / x = y at hy hxy ⊢
  nlinarith [mul_nonneg hy.le (sq_nonneg (x - 1)), sq_nonneg (x - 1), sq_nonneg (y - 1)]

theorem le_exp_sub_one_self (x : ℝ) : x ≤ Real.exp (x - 1) := by simpa using Real.add_one_le_exp (x - 1)

theorem log_le_two_mul_sqrt_sub_one (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * (Real.sqrt x - 1) := by linarith [Real.log_sqrt hx.le, Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)]

theorem sq_div_tangent_bound (a y t : ℝ) (hy : 0 < y) : 2*a*t - t^2*y ≤ a^2/y := by
  rw [le_div_iff₀ hy]; nlinarith [sq_nonneg (a - t*y)]

theorem one_sub_sq_le_inv_one_add_sq (x : ℝ) : 1 - x ^ 2 ≤ 1 / (1 + x ^ 2) := by
  convert sq_div_tangent_bound 1 (1 + x^2) 1 (by positivity) using 1 <;> ring

theorem sum_geometric_half_lt_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i < 2 := by
  have := pow_pos (by norm_num : (0:ℝ) < 1/2) n
  rw [geom_sum_eq (by norm_num), div_lt_iff_of_neg (by norm_num)]
  linarith

theorem sum_two_pow_lt_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := by
  induction n <;> simp [Finset.sum_range_succ, pow_succ] at * <;> omega

theorem le_fib_succ (n : ℕ) : n ≤ Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : Nat.fib (n+1+1) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
    rcases n with _ | m
    · simp
    · have : 0 < Nat.fib (m+1) := Nat.fib_pos.mpr (by omega)
      omega

theorem cyclic_sq_mul_le_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : a ^ 2 * b + b ^ 2 * c + c ^ 2 * a ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem four_mul_le_sq_add_real (x y : ℝ) : 4 * x * y ≤ (x + y) ^ 2 := four_mul_le_sq_add x y

theorem abs_sub_le_abs_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  rw [abs_sub_le_iff]
  constructor <;> linarith [le_abs_self a, neg_abs_le b, neg_abs_le a, le_abs_self b]

theorem log_ratio_bounds (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) : 1 - a / b ≤ Real.log b - Real.log a ∧ Real.log b - Real.log a ≤ b / a - 1 := by
  have hb := ha.trans_le hab
  constructor <;> linarith [Real.log_le_sub_one_of_pos (div_pos ha hb), Real.log_le_sub_one_of_pos (div_pos hb ha), Real.log_div ha.ne' hb.ne', Real.log_div hb.ne' ha.ne']

theorem le_sqrt_self_of_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ≤ Real.sqrt x := (Real.le_sqrt h0 h0).2 (by nlinarith)

theorem pow_add_pow_le_add_pow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) (hn : 1 ≤ n) : a ^ n + b ^ n ≤ (a + b) ^ n := pow_add_pow_le ha hb (by omega)

theorem cube_mean_le_mean_cube (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : ((a + b) / 2) ^ 3 ≤ (a ^ 3 + b ^ 3) / 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem div_one_add_le_log_one_add (x : ℝ) (hx : -1 < x) : x / (1 + x) ≤ Real.log (1 + x) := by
  have h : 0 < 1 + x := by linarith
  convert Real.one_sub_inv_le_log_of_pos h using 1
  field_simp [h.ne'] <;> ring

theorem two_le_one_add_inv_pow (n : ℕ) (hn : 1 ≤ n) : 2 ≤ (1 + 1 / (n : ℝ)) ^ n := by
  have h1 := one_add_mul_le_pow (a := 1/(n:ℝ)) (by linarith [show (0:ℝ) ≤ 1/n by positivity]) n
  rw [mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega))] at h1
  linarith

theorem two_mul_sum_range_le_sq_nat (n : ℕ) : 2 * ∑ i ∈ Finset.range n, i ≤ n ^ 2 := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> nlinarith

theorem two_mul_sq_le_pow_four_add_one (x : ℝ) : 2 * x ^ 2 ≤ x ^ 4 + 1 := by
  nlinarith [sq_nonneg (x ^ 2 - 1)]

theorem half_le_sin_pow_four_add_cos_pow_four (x : ℝ) : 1 / 2 ≤ Real.sin x ^ 4 + Real.cos x ^ 4 := by
  nlinarith [sq_nonneg (Real.sin x ^ 2 - Real.cos x ^ 2), Real.sin_sq_add_cos_sq x]

theorem four_div_add_le_inv_add_inv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 / (a + b) ≤ 1 / a + 1 / b := by
  rw [div_add_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (a - b)]

theorem sq_add_sq_ge_half_sq_sum (a b : ℝ) : (a + b) ^ 2 / 2 ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem mul_le_sq_avg (a b : ℝ) : a * b ≤ ((a + b) / 2) ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem cyclic_four_sum_le_sum_sq (a b c d : ℝ) : a * b + b * c + c * d + d * a ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  nlinarith [amgm_two a b, amgm_two b c, amgm_two c d, amgm_two d a]

theorem abs_sub_le_max_of_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |a - b| ≤ max a b := by
  rw [abs_le]
  constructor <;> linarith [le_max_left a b, le_max_right a b]

theorem exp_one_mul_le_exp (x : ℝ) : Real.exp 1 * x ≤ Real.exp x := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x - 1)) (Real.exp_pos 1).le
  rwa [sub_add_cancel, ← Real.exp_add, add_sub_cancel] at h

theorem sqrt_mul_le_sqrt_quadratic_mean (a b : ℝ) : Real.sqrt (a * b) ≤ Real.sqrt ((a ^ 2 + b ^ 2) / 2) := by
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg (a - b)]

theorem abs_add_le_sqrt_two_mul_sq_add_sq (a b : ℝ) : |a + b| ≤ Real.sqrt (2 * (a ^ 2 + b ^ 2)) := Real.abs_le_sqrt (by nlinarith [sq_nonneg (a - b)])

theorem log_succ_le_sum_inv (n : ℕ) : Real.log ((n : ℝ) + 1) ≤ ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have := Real.log_le_sub_one_of_pos (x := ((k:ℝ)+1+1)/((k:ℝ)+1)) (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at this
    have e : ((k:ℝ)+1+1)/((k:ℝ)+1) - 1 = 1/((k:ℝ)+1) := by
      first
        | (field_simp; ring)
        | field_simp
    push_cast
    linarith

theorem factorial_mul_choose_le_pow (n k : ℕ) : k.factorial * n.choose k ≤ n ^ k := Nat.descFactorial_eq_factorial_mul_choose n k ▸ Nat.descFactorial_le_pow n k

theorem cyclic_frac_bounds (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 1 < a / (a + b) + b / (b + c) + c / (c + a) ∧ a / (a + b) + b / (b + c) + c / (c + a) < 2 := by
  have h1 := mul_pos (mul_pos ha ha) hb
  have h2 := mul_pos (mul_pos ha ha) hc
  have h3 := mul_pos (mul_pos hb hb) ha
  have h4 := mul_pos (mul_pos hb hb) hc
  have h5 := mul_pos (mul_pos hc hc) ha
  have h6 := mul_pos (mul_pos hc hc) hb
  have h7 := mul_pos (mul_pos ha hb) hc
  constructor <;> rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity)]
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

theorem sq_div_add_sq_div_ge_sum (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a + b ≤ a ^ 2 / b + b ^ 2 / a := by
  rw [div_add_div _ _ hb.ne' ha.ne', le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a - b)]

theorem half_sum_le_sq_add_sq_div_sum (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : (a + b) / 2 ≤ (a ^ 2 + b ^ 2) / (a + b) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg (a - b)]

theorem mul_div_add_le_quarter_sum (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a * b / (a + b) ≤ (a + b) / 4 := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg (a - b)]

theorem prod_sum_le_sum_sq_mul_sq (a b c : ℝ) : a * b * c * (a + b + c) ≤ a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2 := by
  nlinarith [amgm_two (a*b) (b*c), amgm_two (b*c) (c*a), amgm_two (c*a) (a*b)]

theorem chebyshev_three_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) ≤ 3 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  nlinarith [wsq (add_nonneg ha hb) (add_nonneg hb hc) (add_nonneg hc ha)]

theorem cube_sum_le_nine_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b + c) ^ 3 ≤ 9 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (a-c)]

theorem two_mul_sum_le_sum_sq_add_three (a b c : ℝ) : 2 * (a + b + c) ≤ a ^ 2 + b ^ 2 + c ^ 2 + 3 := by
  nlinarith [sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg (c - 1)]

theorem prod_mul_sum_le_sum_pow_four (x y z : ℝ) : x * y * z * (x + y + z) ≤ x ^ 4 + y ^ 4 + z ^ 4 := by
  nlinarith [amgm_two (x^2) (y^2), amgm_two (y^2) (z^2), amgm_two (z^2) (x^2), prod_sum_le_sum_sq_mul_sq x y z]

theorem sqrt_succ_le_sqrt_add_inv (x : ℝ) (hx : 0 < x) : Real.sqrt (x + 1) ≤ Real.sqrt x + 1 / (2 * Real.sqrt x) := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have ht : 2 * Real.sqrt x * (1 / (2 * Real.sqrt x)) = 1 := by
    field_simp
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [Real.sq_sqrt hx.le, sq_nonneg (1 / (2 * Real.sqrt x))]⟩

theorem sqrt_one_add_le_one_add_half (x : ℝ) (hx : -1 ≤ x) : Real.sqrt (1 + x) ≤ 1 + x / 2 := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · linarith
  · nlinarith [sq_nonneg x]

theorem log_add_log_le_two_log_avg (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : Real.log a + Real.log b ≤ 2 * Real.log ((a + b) / 2) := by
  rw [← Real.log_mul ha.ne' hb.ne', ← Real.log_rpow (by positivity : (0:ℝ) < (a+b)/2), Real.rpow_two]
  exact Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (a-b)])

theorem abs_sin_add_cos_le_sqrt_two (x : ℝ) : |Real.sin x + Real.cos x| ≤ Real.sqrt 2 := by
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (Real.sin x - Real.cos x), Real.sin_sq_add_cos_sq x]

theorem abs_sin_sub_sin_le_abs_sub (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  have e : |x - y| = 2 * |(x - y) / 2| := by
    rw [abs_div, abs_two]; ring
  have a : |Real.sin ((x - y) / 2)| ≤ |(x - y) / 2| := Real.abs_sin_le_abs
  have b := Real.abs_cos_le_one ((x + y) / 2)
  have c := abs_nonneg (Real.sin ((x - y) / 2))
  have d := abs_nonneg (Real.cos ((x + y) / 2))
  rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_two]
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left b c]

theorem sq_div_two_le_sum_range_succ (n : ℕ) : (n : ℝ) ^ 2 / 2 ≤ ∑ i ∈ Finset.range n, ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [ih]

theorem sum_inv_succ_sq_lt_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ^ 2 < 2 := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ^ 2 ≤ 2 - 2 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hk : (0:ℝ) ≤ k := k.cast_nonneg
      have h2 : (1:ℝ) / ((k:ℝ) + 1) ^ 2 ≤ 2 / ((k:ℝ) + 1) - 2 / ((k:ℝ) + 1 + 1) := by
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg hk hk]
      rw [Finset.sum_range_succ]
      push_cast
      linarith
  linarith [h n, (by positivity : 0 < 2 / ((n : ℝ) + 1))]

theorem geom_sum_le_inv_one_sub (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (by linarith), mul_comm, mul_neg_geom_sum]
  linarith [pow_nonneg h0 n]

theorem one_add_pow_le_exp_mul (x : ℝ) (hx : -1 ≤ x) (n : ℕ) : (1 + x) ^ n ≤ Real.exp ((n : ℝ) * x) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) n

theorem one_add_div_pow_le_exp (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : (1 + x / (n : ℝ)) ^ n ≤ Real.exp x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using Real.one_le_exp hx
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    calc (1 + x / (n : ℝ)) ^ n ≤ Real.exp (x / (n : ℝ)) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (x / (n : ℝ))]) n
      _ = Real.exp x := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp

theorem cube_le_two_pow_of_ten_le (n : ℕ) (hn : 10 ≤ n) : n ^ 3 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n h ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_succ 2]
    nlinarith [Nat.zero_le m, Nat.zero_le (m^2), Nat.zero_le (m^3)]

theorem fib_lt_two_pow (n : ℕ) : Nat.fib n < 2 ^ n := by
  refine Nat.twoStepInduction (by simp) (by simp) (fun n h1 h2 => ?_) n
  rw [Nat.fib_add_two, pow_succ, pow_succ]
  rw [pow_succ] at h2
  omega

theorem prod_one_add_le_exp_sum (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) : ∏ i ∈ Finset.range n, (1 + f i) ≤ Real.exp (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
    have h2 : 1 + f n ≤ Real.exp (f n) := by
      have := Real.add_one_le_exp (f n)
      linarith
    have h3 : 0 ≤ 1 + f n := by
      have := hf n
      linarith
    exact mul_le_mul ih h2 h3 (Real.exp_nonneg _)

theorem max_le_abs_add_abs (a b : ℝ) : max a b ≤ |a| + |b| := by apply max_le <;> linarith [le_abs_self a, abs_nonneg b, le_abs_self b, abs_nonneg a]

theorem min_le_sqrt_mul_le_max (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : min a b ≤ Real.sqrt (a * b) ∧ Real.sqrt (a * b) ≤ max a b := ⟨(Real.sqrt_mul_self (le_min ha hb)).symm.le.trans (Real.sqrt_le_sqrt (mul_le_mul (min_le_left a b) (min_le_right a b) (le_min ha hb) ha)), (Real.sqrt_le_sqrt (mul_le_mul (le_max_left a b) (le_max_right a b) hb (ha.trans (le_max_left a b)))).trans (Real.sqrt_mul_self (ha.trans (le_max_left a b))).le⟩

theorem cube_le_cube_of_le (x y : ℝ) (h : x ≤ y) : x ^ 3 ≤ y ^ 3 := by
  nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]

theorem div_add_lt_div_add_of_lt (a b c : ℝ) (ha : 0 ≤ a) (hab : a < b) (hc : 0 < c) : a / (a + c) < b / (b + c) := by rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

theorem div_lt_add_div_add_of_lt (a b c : ℝ) (ha : 0 ≤ a) (hab : a < b) (hc : 0 < c) : a / b < (a + c) / (b + c) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_lt_mul_of_pos_right hab hc]

theorem nine_div_sum_le_sum_inv (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 9 / (a + b + c) ≤ 1 / a + 1 / b + 1 / c := le_of_sub_eq_div_nonneg (p := a*(b-c)^2 + b*(c-a)^2 + c*(a-b)^2) (q := a*b*c*(a+b+c)) (by positivity) (by positivity) (by field_simp; ring)

theorem sqrt_three_mul_pairwise_le_sum (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : Real.sqrt (3 * (a * b + b * c + c * a)) ≤ a + b + c := by
  rw [Real.sqrt_le_iff]
  constructor <;> nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem floor_add_bounds (x y : ℝ) : ⌊x⌋ + ⌊y⌋ ≤ ⌊x + y⌋ ∧ ⌊x + y⌋ ≤ ⌊x⌋ + ⌊y⌋ + 1 := ⟨Int.le_floor_add x y, by have := Int.le_floor_add_floor x y; omega⟩

theorem two_mul_choose_two_le_sq (n : ℕ) : 2 * n.choose 2 ≤ n ^ 2 := by
  rw [Nat.choose_two_right, sq]
  exact (Nat.mul_div_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

theorem four_pow_le_mul_central_binom (n : ℕ) : 4 ^ n ≤ (2 * n + 1) * Nat.choose (2 * n) n := Nat.four_pow_le_two_mul_add_one_mul_central_binom n

theorem sq_le_factorial_of_four_le (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ]
    nlinarith [Nat.mul_le_mul_left (n+1) (le_trans (by nlinarith : n + 1 ≤ n^2) ih)]

theorem sum_factorial_le_factorial (n : ℕ) : ∑ i ∈ Finset.range n, i.factorial ≤ n.factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ]
    rcases k with _ | m
    · simp
    · nlinarith [Nat.factorial_pos (m+1)]

theorem one_sub_sum_le_prod_one_sub (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (n : ℕ) : 1 - ∑ i ∈ Finset.range n, f i ≤ ∏ i ∈ Finset.range n, (1 - f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (sub_nonneg.2 (hf n).2), mul_nonneg (Finset.sum_nonneg (s := Finset.range n) fun i _ => (hf i).1) (hf n).1]

theorem div_succ_lt_succ_div (n : ℕ) : (n : ℝ) / ((n : ℝ) + 1) < ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem two_sqrt_succ_sub_two_le_sum_inv_sqrt (n : ℕ) : 2 * (Real.sqrt ((n : ℝ) + 1) - 1) ≤ ∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have ha := Real.sq_sqrt (by positivity : (0:ℝ) ≤ k + 1)
    have hb := Real.sq_sqrt (by positivity : (0:ℝ) ≤ k + 1 + 1)
    have key : 2 * (√((k:ℝ) + 1 + 1) - √((k:ℝ) + 1)) ≤ 1 / √((k:ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (√((k:ℝ) + 1 + 1) - √((k:ℝ) + 1))]
    push_cast
    linarith

theorem sum_inv_succ_le_card (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ≤ (n : ℝ) := by
  simpa using Finset.sum_le_card_nsmul (Finset.range n) (fun i : ℕ => (1:ℝ)/((i:ℝ)+1)) 1 fun i _ => by
    rw [div_le_one (by positivity)]; simp

theorem sq_le_abs_of_abs_le_one (x : ℝ) (h : |x| ≤ 1) : x ^ 2 ≤ |x| := by nlinarith [abs_nonneg x, sq_abs x]

theorem convex_comb_sq_le (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t * a + (1 - t) * b) ^ 2 ≤ t * a ^ 2 + (1 - t) * b ^ 2 := by nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (a - b))]

theorem cauchy_schwarz_three_dim (a b c d e f : ℝ) : (a * d + b * e + c * f) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) * (d ^ 2 + e ^ 2 + f ^ 2) := by
  nlinarith [sq_nonneg (a * e - b * d), sq_nonneg (a * f - c * d), sq_nonneg (b * f - c * e)]

theorem sum_sq_mul_sq_le_sum_pow_four (a b c : ℝ) : a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2 ≤ a ^ 4 + b ^ 4 + c ^ 4 := by
  nlinarith [sq_nonneg (a^2 - b^2), sq_nonneg (b^2 - c^2), sq_nonneg (c^2 - a^2)]

theorem abs_add_four_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by linarith [abs_add_le (a+b+c) d, abs_add_le (a+b) c, abs_add_le a b]

theorem six_mul_prod_le_sum_sq_mul_sum (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 6 * a * b * c ≤ a ^ 2 * (b + c) + b ^ 2 * (c + a) + c ^ 2 * (a + b) := by
  nlinarith [wsq ha hb hc]

theorem nine_mul_prod_le_sum_mul_pairwise (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 9 * (a * b * c) ≤ (a + b + c) * (a * b + b * c + c * a) := by
  nlinarith [wsq ha hb hc]

theorem one_add_sqrt_mul_sq_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (1 + Real.sqrt (a * b)) ^ 2 ≤ (1 + a) * (1 + b) := by
  have hs := Real.sq_sqrt (mul_nonneg ha hb)
  have key : 2 * Real.sqrt (a * b) ≤ a + b := by
    nlinarith [Real.sqrt_nonneg (a * b), sq_nonneg (a - b)]
  nlinarith [key, hs]

theorem titu_three_terms (a b c x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (a + b + c) ^ 2 / (x + y + z) ≤ a ^ 2 / x + b ^ 2 / y + c ^ 2 / z := by
  rw [sq, mul_div_assoc]
  set t := (a+b+c)/(x+y+z)
  have ht : t*(x+y+z) = a+b+c := div_mul_cancel₀ _ (by linarith)
  have h4 : t^2*(x+y+z) = t*(a+b+c) := by linear_combination t*ht
  nlinarith [sq_div_tangent_bound a x t hx, sq_div_tangent_bound b y t hy, sq_div_tangent_bound c z t hz]

theorem sq_div_one_add_pow_four_le_half (x : ℝ) : x ^ 2 / (1 + x ^ 4) ≤ 1 / 2 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x ^ 2 - 1)]

theorem cube_mul_one_sub_le (x : ℝ) : x ^ 3 * (1 - x) ≤ 27 / 256 := by nlinarith [sq_nonneg ((x-3/4)*(x+1/4)), sq_nonneg (x-3/4)]

theorem sum_inv_succ_le_one_add_log (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (1 : ℝ) / ((i : ℝ) + 1) ≤ 1 + Real.log ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have h1 := Real.log_le_sub_one_of_pos (show (0:ℝ) < (k+1)/(k+1+1) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h1
    have h2 : ((k:ℝ)+1)/(k+1+1) - 1 = -(1/(k+1+1)) := by
      rw [div_sub_one (by positivity)]
      ring
    linarith

theorem cube_div_three_le_sum_sq_range_succ (n : ℕ) : (n : ℝ) ^ 3 / 3 ≤ ∑ i ∈ Finset.range (n + 1), (i : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem two_pow_le_central_binom (n : ℕ) : 2 ^ n ≤ Nat.choose (2 * n) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [← Nat.centralBinom_eq_two_mul_choose] at *
    have h := Nat.succ_mul_centralBinom_succ n
    rw [pow_succ]
    nlinarith [Nat.zero_le n, ih]

theorem three_pow_le_factorial_of_seven_le (n : ℕ) (hn : 7 ≤ n) : 3 ^ n ≤ n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    rw [pow_succ, Nat.factorial_succ]
    nlinarith [Nat.zero_le k.factorial]

theorem mul_succ_le_two_pow_succ (n : ℕ) : n * (n + 1) ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k <;> norm_num
    · rw [pow_succ]
      nlinarith [Nat.mul_le_mul_right (k+1) h]

theorem one_sub_inv_succ_le_sum_inv_sq (n : ℕ) : 1 - 1 / ((n : ℝ) + 1) ≤ ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have h : 1/((n:ℝ)+1)^2 - (1/((n:ℝ)+1) - 1/((n:ℝ)+1+1)) = 1/(((n:ℝ)+1)^2*((n:ℝ)+1+1)) := by
      field_simp
      ring
    have hp : 0 < 1/(((n:ℝ)+1)^2*((n:ℝ)+1+1)) := by positivity
    linarith

theorem one_add_pow_le_one_add_mul_two_pow_sub_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : (1 + x) ^ n ≤ 1 + ((2 : ℝ) ^ n - 1) * x := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h2 : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
    rw [pow_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : (0:ℝ) ≤ 1+x), mul_nonneg (mul_nonneg (sub_nonneg.2 h2) h0) (sub_nonneg.2 h1)]

theorem fourth_power_mean_le (a b : ℝ) : ((a + b) / 2) ^ 4 ≤ (a ^ 4 + b ^ 4) / 2 := by
  nlinarith [sq_nonneg ((a+b)*(a-b)), sq_nonneg ((a-b)^2)]

theorem add_le_sum_sq_div_cyclic (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a + b + c ≤ a ^ 2 / b + b ^ 2 / c + c ^ 2 / a := by
  nlinarith [sq_div_tangent_bound a b 1 hb, sq_div_tangent_bound b c 1 hc, sq_div_tangent_bound c a 1 ha]

theorem abs_div_one_add_abs_lt_one (x : ℝ) : |x / (1 + |x|)| < 1 := by
  rw [abs_div, div_lt_one] <;> linarith [le_abs_self (1 + |x|), abs_nonneg x]

theorem abs_add_abs_le_abs_add_add_abs_sub (a b : ℝ) : |a| + |b| ≤ |a + b| + |a - b| := by
  rcases abs_cases a with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
  rcases abs_cases b with ⟨h2, -⟩ | ⟨h2, -⟩ <;>
  linarith [le_abs_self (a+b), neg_abs_le (a+b), le_abs_self (a-b), neg_abs_le (a-b)]

theorem abs_lt_abs_add_of_abs_sub_lt (x a ε : ℝ) (h : |x - a| < ε) : |x| < |a| + ε := by linarith [abs_sub_abs_le_abs_sub x a]

theorem floor_add_floor_neg_bounds (x : ℝ) : -1 ≤ ⌊x⌋ + ⌊-x⌋ ∧ ⌊x⌋ + ⌊-x⌋ ≤ 0 := by
  rw [Int.floor_neg]
  constructor <;> linarith [Int.ceil_le_floor_add_one x, Int.floor_le_ceil x]

theorem floor_two_mul_bounds (x : ℝ) : 2 * ⌊x⌋ ≤ ⌊2 * x⌋ ∧ ⌊2 * x⌋ ≤ 2 * ⌊x⌋ + 1 := by
  refine ⟨Int.le_floor.2 ?_, Int.floor_le_iff.2 ?_⟩ <;> push_cast <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]

theorem sqrt_two_bounds : 7 / 5 < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 := by rw [Real.lt_sqrt, Real.sqrt_lt'] <;> norm_num

theorem sqrt_two_add_sqrt_three_lt_sqrt_ten : Real.sqrt 2 + Real.sqrt 3 < Real.sqrt 10 := by
  have ha := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hb := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  apply Real.lt_sqrt_of_sq_lt
  nlinarith [sq_nonneg (Real.sqrt 2 * Real.sqrt 3 - 5/2)]

theorem sqrt_sq_add_sq_le_abs_add_abs (a b : ℝ) : Real.sqrt (a ^ 2 + b ^ 2) ≤ |a| + |b| := by
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [sq_abs a, sq_abs b, mul_nonneg (abs_nonneg a) (abs_nonneg b)]⟩

theorem abs_le_sqrt_sq_add_sq (a b : ℝ) : |a| ≤ Real.sqrt (a ^ 2 + b ^ 2) := Real.abs_le_sqrt (by nlinarith)

theorem lt_sqrt_sq_add_one (x : ℝ) : x < Real.sqrt (x ^ 2 + 1) := Real.lt_sqrt_of_sq_lt (lt_add_one _)

theorem inv_two_mul_sqrt_succ_le (x : ℝ) (hx : 0 ≤ x) : 1 / (2 * Real.sqrt (x + 1)) ≤ Real.sqrt (x + 1) - Real.sqrt x := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt (x + 1) - Real.sqrt x), Real.sq_sqrt hx, Real.sq_sqrt (by linarith : (0:ℝ) ≤ x + 1)]

theorem two_le_exp_add_exp_neg (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by
  have h1 := exp_tangent_le 0 x
  have h2 := exp_tangent_le 0 (-x)
  simp at h1 h2
  linarith

theorem exp_avg_le_avg_exp (a b : ℝ) : Real.exp ((a + b) / 2) ≤ (Real.exp a + Real.exp b) / 2 := by
  have := two_mul_le_sq_add_sq_half (Real.exp (a / 2)) (Real.exp (b / 2))
  simp only [sq, ← Real.exp_add, add_halves] at this
  rwa [add_div a]

theorem log_one_add_bounds (x : ℝ) (hx : -1 < x) : x / (1 + x) ≤ Real.log (1 + x) ∧ Real.log (1 + x) ≤ x := by
  have hpos : 0 < 1 + x := by linarith
  refine ⟨?_, by linarith [Real.log_le_sub_one_of_pos hpos]⟩
  have h := Real.one_sub_inv_le_log_of_pos hpos
  have : x / (1 + x) = 1 - (1 + x)⁻¹ := by field_simp <;> ring
  linarith

theorem sin_sq_mul_cos_sq_le_quarter (x : ℝ) : Real.sin x ^ 2 * Real.cos x ^ 2 ≤ 1 / 4 := by
  nlinarith [sq_nonneg (Real.sin x ^ 2 - Real.cos x ^ 2), Real.sin_sq_add_cos_sq x]

theorem quarter_le_sin_pow_six_add_cos_pow_six (x : ℝ) : 1 / 4 ≤ Real.sin x ^ 6 + Real.cos x ^ 6 := by
  rw [show Real.cos x ^ 6 = (1 - Real.sin x ^ 2) ^ 3 by rw [← Real.sin_sq_add_cos_sq x]; ring]
  nlinarith [sq_nonneg (Real.sin x ^ 2 - 1 / 2)]

theorem gcd_sq_le_mul (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : Nat.gcd a b ^ 2 ≤ a * b := by
  rw [sq]
  exact Nat.mul_le_mul (Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)) (Nat.le_of_dvd hb (Nat.gcd_dvd_right _ _))

theorem nat_two_mul_div_two_bounds (n : ℕ) : 2 * (n / 2) ≤ n ∧ n ≤ 2 * (n / 2) + 1 := by omega

theorem sq_add_le_two_mul_sq_add_sq_nat (a b : ℕ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg ((a:ℤ) - b)]

theorem min_le_harmonic_le_max (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : min a b ≤ 2 * a * b / (a + b) ∧ 2 * a * b / (a + b) ≤ max a b := by
  have hab : 0 < a + b := by linarith
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h, le_div_iff₀ hab, div_le_iff₀ hab]
    constructor <;> nlinarith
  · rw [min_eq_right h, max_eq_left h, le_div_iff₀ hab, div_le_iff₀ hab]
    constructor <;> nlinarith

theorem lt_convex_comb_lt (a b t : ℝ) (hab : a < b) (h0 : 0 < t) (h1 : t < 1) : a < t * a + (1 - t) * b ∧ t * a + (1 - t) * b < b := by
  constructor <;> nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 hab), mul_pos h0 (sub_pos.2 hab)]

theorem mul_le_half_mul_sq_add_inv_sq (a b ε : ℝ) (hε : 0 < ε) : a * b ≤ ε * a ^ 2 / 2 + b ^ 2 / (2 * ε) := by
  have key : ε * a ^ 2 / 2 + b ^ 2 / (2 * ε) - a * b = (ε * a - b) ^ 2 / (2 * ε) := by
    field_simp
    ring
  have : 0 ≤ (ε * a - b) ^ 2 / (2 * ε) := by positivity
  linarith

theorem schur_degree_one (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : a * b * (a + b) + b * c * (b + c) + c * a * (c + a) ≤ a ^ 3 + b ^ 3 + c ^ 3 + 3 * a * b * c := by
  have key : ∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x →
      x * y * (x + y) + y * z * (y + z) + z * x * (z + x) ≤ x ^ 3 + y ^ 3 + z ^ 3 + 3 * x * y * z := by
    intro x y z hz hzy hyx
    nlinarith [mul_nonneg (mul_nonneg hz (sub_nonneg.2 (hzy.trans hyx))) (sub_nonneg.2 hzy),
      mul_nonneg (sq_nonneg (x - y)) (by linarith : 0 ≤ x + y - z)]
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3 <;>
    first
    | linarith [key a b c hc h2 h1]
    | linarith [key a c b hb h2 h3]
    | linarith [key b a c hc h3 h1]
    | linarith [key b c a ha h3 h2]
    | linarith [key c a b hb h1 h3]
    | linarith [key c b a ha h1 h2]

theorem pairwise_sum_le_third_of_sum_one (a b c : ℝ) (h : a + b + c = 1) : a * b + b * c + c * a ≤ 1 / 3 := by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem one_third_le_sum_sq_of_sum_one (a b c : ℝ) (h : a + b + c = 1) : 1 / 3 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem add_inv_le_neg_two (x : ℝ) (hx : x < 0) : x + 1 / x ≤ -2 := by
  have := hx.ne
  exact le_of_sub_eq_div_nonneg (p := (x+1)^2) (q := -x) (by positivity) (by linarith)
    (by first
      | (field_simp; ring)
      | field_simp)

theorem two_le_abs_add_inv (x : ℝ) (hx : x ≠ 0) : 2 ≤ |x + 1 / x| := by
  rw [show x + 1/x = (x^2+1)/x by field_simp <;> ring, abs_div, le_div_iff₀ (abs_pos.2 hx), abs_of_pos (by positivity : (0:ℝ) < x^2+1)]
  nlinarith [sq_abs x, sq_nonneg (|x| - 1)]

theorem sq_sum_sq_le_add_mul_add_cubes (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a ^ 2 + b ^ 2) ^ 2 ≤ (a + b) * (a ^ 3 + b ^ 3) := by
  nlinarith [mul_nonneg ha hb, sq_nonneg (a - b)]

theorem half_sum_le_sum_sq_div_add (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : (a + b + c) / 2 ≤ a ^ 2 / (a + b) + b ^ 2 / (b + c) + c ^ 2 / (c + a) := by
  have key : ∀ x y : ℝ, 0 < x → 0 < y → x - (x + y) / 4 ≤ x ^ 2 / (x + y) := fun x y hx hy => by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (x - (x + y) / 2)]
  linarith [key a b ha hb, key b c hb hc, key c a hc ha]

theorem one_div_add_one_div_le_one_add_inv_mul (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 / a + 1 / b ≤ 1 + 1 / (a * b) := by
  rw [← one_div_mul_one_div]
  nlinarith [mul_nonneg (sub_nonneg.2 ((div_le_one (by linarith)).2 ha)) (sub_nonneg.2 ((div_le_one (by linarith)).2 hb))]

theorem two_mul_abs_le_sq_add_one (x : ℝ) : 2 * |x| ≤ x ^ 2 + 1 := by simpa using two_mul_le_add_sq |x| 1

theorem sq_sub_mul_le_mul_sq_add_sq (a b c d : ℝ) : (a * d - b * c) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a*c + b*d)]

theorem sq_add_le_mul_sq_add_inv (a b t : ℝ) (ht : 0 < t) : (a + b) ^ 2 ≤ (1 + t) * a ^ 2 + (1 + 1 / t) * b ^ 2 := le_of_sub_eq_div_nonneg (p := (t*a - b)^2) (q := t) (by positivity) ht.le (by field_simp; ring)

theorem prod_sub_le_mul_of_nonneg (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b - c) * (b + c - a) * (c + a - b) ≤ a * b * c := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;> rcases le_total a c with h3 | h3 <;>
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3),
    mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3),
    sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (a-c)]

theorem mul_le_quarter_of_add_eq_one (x y : ℝ) (h : x + y = 1) : x * y ≤ 1 / 4 := by nlinarith [sq_nonneg (x - y)]

theorem two_le_add_of_mul_eq_one (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (h : x * y = 1) : 2 ≤ x + y := by
  nlinarith [sq_nonneg (x - y)]

theorem four_le_inv_add_inv_of_add_eq_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + b = 1) : 4 ≤ 1 / a + 1 / b := by
  obtain rfl : b = 1 - a := by linarith
  rw [div_add_div _ _ ha.ne' hb.ne', le_div_iff₀ (mul_pos ha hb)]
  nlinarith [sq_nonneg (2*a-1)]

theorem log_one_add_inv_le_inv (n : ℕ) (hn : 0 < n) : Real.log (1 + 1 / (n : ℝ)) ≤ 1 / (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1 + 1 / (n : ℝ))]

theorem inv_succ_le_log_one_add_inv (n : ℕ) (hn : 0 < n) : 1 / ((n : ℝ) + 1) ≤ Real.log (1 + 1 / (n : ℝ)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h := Real.one_sub_inv_le_log_of_pos (x := 1 + 1/(n:ℝ)) (by positivity)
  have : 1 - (1 + 1/(n:ℝ))⁻¹ = 1/((n:ℝ)+1) := by
    have := hn'.ne'
    have : (n:ℝ) + 1 ≠ 0 := by positivity
    field_simp <;> ring
  linarith

theorem abs_sqrt_sub_sqrt_le_sqrt_abs_sub (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  apply Real.abs_le_sqrt
  have := Real.sq_sqrt ha
  have := Real.sq_sqrt hb
  rcases le_total (Real.sqrt a) (Real.sqrt b) with h | h <;>
    nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, le_abs_self (a - b), neg_abs_le (a - b)]

theorem sqrt_le_add_sq_div_two_mul (x c : ℝ) (hx : 0 ≤ x) (hc : 0 < c) : Real.sqrt x ≤ (x + c ^ 2) / (2 * c) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt x - c), Real.sq_sqrt hx]

theorem hlawka_real (a b c : ℝ) : |a + b| + |b + c| + |c + a| ≤ |a| + |b| + |c| + |a + b + c| := by
  cases abs_cases a <;> cases abs_cases b <;> cases abs_cases c <;>
  cases abs_cases (a+b) <;> cases abs_cases (b+c) <;> cases abs_cases (c+a) <;>
  cases abs_cases (a+b+c) <;> casesm* _ ∧ _ <;> linarith

theorem floor_mul_floor_le_floor_mul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : ⌊x⌋ * ⌊y⌋ ≤ ⌊x * y⌋ := Int.le_floor.2 (by push_cast; exact mul_le_mul (Int.floor_le x) (Int.floor_le y) (Int.cast_nonneg (Int.floor_nonneg.2 hy)) hx)

theorem nat_add_div_le_add_div_add_one (a b c : ℕ) : (a + b) / c ≤ a / c + b / c + 1 := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  rw [Nat.add_div hc]
  split_ifs <;> omega

theorem sum_range_succ_le_sq_nat (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) ≤ n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith

theorem sum_range_mul_succ_le_cube_div_three (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) * ((i : ℝ) + 1) ≤ (n : ℝ) ^ 3 / 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith

theorem half_le_prod_one_sub_inv_sq (n : ℕ) : 1 / 2 ≤ ∏ i ∈ Finset.range n, (1 - 1 / ((i : ℝ) + 2) ^ 2) := by
  have h : ∀ n : ℕ, ∏ i ∈ Finset.range n, (1 - 1 / ((i : ℝ) + 2) ^ 2) = ((n:ℝ)+2)/(2*((n:ℝ)+1)) := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.prod_range_succ, ih]
      push_cast
      field_simp
      ring
  rw [h, le_div_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem sum_mul_factorial_lt_factorial (n : ℕ) : ∑ i ∈ Finset.range n, i * i.factorial < n.factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ]
    nlinarith

theorem pow_three_halves_le_fib (n : ℕ) : (3 / 2 : ℝ) ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  have h : ∀ n : ℕ, (3/2:ℝ)^n ≤ Nat.fib (n+2) ∧ (3/2:ℝ)^(n+1) ≤ Nat.fib (n+3) := by
    intro n
    induction n with
    | zero => norm_num [show Nat.fib 2 = 1 by decide, show Nat.fib 3 = 2 by decide]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show Nat.fib (k+1+3) = _ from Nat.fib_add_two (n := k+2)]
      push_cast
      have := ih.1
      have := ih.2
      have := pow_nonneg (by norm_num : (0:ℝ) ≤ 3/2) k
      simp only [pow_succ] at *
      linarith
  exact (h n).1

theorem lcm_le_mul_nat (a b : ℕ) : Nat.lcm a b ≤ a * b := Nat.div_le_self _ _

theorem two_mul_factorial_le_factorial_succ (n : ℕ) (hn : 1 ≤ n) : 2 * n.factorial ≤ (n + 1).factorial := Nat.mul_le_mul_right _ (by omega)

theorem factorial_mul_two_pow_le_factorial_double (n : ℕ) : n.factorial * 2 ^ n ≤ (2 * n).factorial := by
  rw [mul_comm]
  exact Nat.two_pow_mul_factorial_le_factorial_two_mul n

theorem succ_sq_le_two_mul_sq (n : ℕ) (hn : 3 ≤ n) : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith

theorem one_sub_two_mul_le_inv_one_add_sq (x : ℝ) (hx : 0 ≤ x) : 1 - 2 * x ≤ 1 / (1 + x) ^ 2 := by
  have h := sq_div_tangent_bound 1 ((1 + x) ^ 2) 1 (by positivity)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hx (sq_nonneg x)]

theorem half_lt_log_two_lt_one : 1 / 2 < Real.log 2 ∧ Real.log 2 < 1 := ⟨lt_trans (by norm_num) Real.log_two_gt_d9, Real.log_two_lt_d9.trans (by norm_num)⟩

theorem two_lt_exp_one_lt_three : 2 < Real.exp 1 ∧ Real.exp 1 < 3 := by constructor <;> linarith [Real.exp_one_gt_d9, Real.exp_one_lt_d9]

theorem sqrt_seven_bounds : 5 / 2 < Real.sqrt 7 ∧ Real.sqrt 7 < 8 / 3 := by
  constructor <;> nlinarith [Real.sqrt_nonneg 7, Real.sq_sqrt (show (0:ℝ) ≤ 7 by norm_num)]

theorem sqrt_ten_lt_nineteen_sixths : Real.sqrt 10 < 19 / 6 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

theorem one_le_abs_sin_add_abs_cos (x : ℝ) : 1 ≤ |Real.sin x| + |Real.cos x| := by
  nlinarith [Real.sin_sq_add_cos_sq x, sq_abs (Real.sin x), sq_abs (Real.cos x), abs_nonneg (Real.sin x), abs_nonneg (Real.cos x), mul_nonneg (abs_nonneg (Real.sin x)) (abs_nonneg (Real.cos x))]

theorem sin_pow_four_add_cos_pow_four_le_one (x : ℝ) : Real.sin x ^ 4 + Real.cos x ^ 4 ≤ 1 := by
  nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x * Real.cos x)]

theorem mul_sq_le_avg_cubes (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a * b ^ 2 ≤ (a ^ 3 + 2 * b ^ 3) / 3 := by
  nlinarith [sq_nonneg (a - b)]

theorem pow_two_mul_pow_three_add_le_pow_five (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b ^ 3 + a ^ 3 * b ^ 2 ≤ a ^ 5 + b ^ 5 := by
  nlinarith [show 0 ≤ (a-b)^2*(a+b)*(a^2+a*b+b^2) by positivity]

theorem four_mul_prod_le_sum_pow_four (a b c d : ℝ) : 4 * (a * b * c * d) ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 := by
  nlinarith [sq_nonneg (a^2 - b^2), sq_nonneg (c^2 - d^2), sq_nonneg (a*b - c*d)]

theorem eight_le_prod_one_add_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 8 ≤ (1 + a / b) * (1 + b / c) * (1 + c / a) := by
  rw [show (1 + a / b) * (1 + b / c) * (1 + c / a) = (b+a)*(c+b)*(a+c)/(a*b*c) by field_simp <;> ring, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg ha.le (sq_nonneg (b-c)), mul_nonneg hb.le (sq_nonneg (c-a)), mul_nonneg hc.le (sq_nonneg (a-b))]

theorem four_div_sq_le_inv_mul (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 / (a + b) ^ 2 ≤ 1 / (a * b) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg (a - b)]

theorem abs_pow_sub_pow_le_mul_abs_sub (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (n : ℕ) : |x ^ n - y ^ n| ≤ (n : ℝ) * |x - y| := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : |x| * |x^k-y^k| ≤ 1 * ((k:ℝ) * |x-y|) :=
      mul_le_mul hx ih (abs_nonneg _) zero_le_one
    have h3 : |y|^k * |x-y| ≤ 1 * |x-y| :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) hy) (abs_nonneg _)
    have h0 := abs_add_le (x*(x^k-y^k)) (y^k*(x-y))
    rw [abs_mul, abs_mul, abs_pow] at h0
    rw [show x^(k+1) - y^(k+1) = x*(x^k - y^k) + y^k*(x-y) by ring]
    push_cast
    linarith

theorem abs_add_sub_add_lt_two_mul (x y a b ε : ℝ) (hx : |x - a| < ε) (hy : |y - b| < ε) : |(x + y) - (a + b)| < 2 * ε := by
  rw [show x + y - (a + b) = x - a + (y - b) by ring]
  linarith [abs_add_le (x - a) (y - b)]

theorem abs_mul_sub_mul_le (x y a b : ℝ) : |x * y - a * b| ≤ |x| * |y - b| + |b| * |x - a| := by
  rw [← abs_mul, ← abs_mul, show x * y - a * b = x * (y - b) + b * (x - a) by ring]
  exact abs_add_le _ _

theorem abs_lt_sqrt_sq_add_one (x : ℝ) : |x| < Real.sqrt (x ^ 2 + 1) := Real.lt_sqrt_of_sq_lt (by simp)

theorem mediant_between_min_max (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) : min (a / b) (c / d) ≤ (a + c) / (b + d) ∧ (a + c) / (b + d) ≤ max (a / b) (c / d) := by
  have hbd := add_pos hb hd
  constructor
  · rw [le_div_iff₀ hbd]
    nlinarith [(le_div_iff₀ hb).mp (min_le_left (a/b) (c/d)), (le_div_iff₀ hd).mp (min_le_right (a/b) (c/d))]
  · rw [div_le_iff₀ hbd]
    nlinarith [(div_le_iff₀ hb).mp (le_max_left (a/b) (c/d)), (div_le_iff₀ hd).mp (le_max_right (a/b) (c/d))]

theorem exp_neg_le_inv_one_add (x : ℝ) (hx : -1 < x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp x])

theorem mul_div_sq_add_sq_le_half (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a * b / (a ^ 2 + b ^ 2) ≤ 1 / 2 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a - b)]

theorem inv_one_add_le_one_sub_add_sq (x : ℝ) (hx : 0 ≤ x) : 1 / (1 + x) ≤ 1 - x + x ^ 2 := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith [pow_nonneg hx 3]

theorem sum_range_pow_le_pow_succ_nat (n k : ℕ) : ∑ i ∈ Finset.range n, i ^ k ≤ n ^ (k + 1) := (Finset.sum_le_card_nsmul _ _ _ fun i hi => Nat.pow_le_pow_left (Finset.mem_range.mp hi).le k).trans_eq (by rw [Finset.card_range, smul_eq_mul, pow_succ, mul_comm])

theorem abs_sub_abs_le_abs_add (a b : ℝ) : |a| - |b| ≤ |a + b| := by simpa using abs_sub_abs_le_abs_sub a (-b)

theorem max_sq_le_sq_add_sq (a b : ℝ) : max a b ^ 2 ≤ a ^ 2 + b ^ 2 := by
  rcases max_cases a b with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, sq_nonneg]

theorem mul_exp_neg_le_exp_neg_one (x : ℝ) : x * Real.exp (-x) ≤ Real.exp (-1) := by
  linarith [exp_tangent_le (-x) (-1)]

theorem sqrt_six_bounds : 12 / 5 < Real.sqrt 6 ∧ Real.sqrt 6 < 5 / 2 := by
  constructor <;> nlinarith [Real.sqrt_nonneg 6, Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)]

theorem exp_mul_one_sub_le_one (x : ℝ) : Real.exp x * (1 - x) ≤ 1 := by
  simpa using exp_tangent_le x 0

theorem log_one_sub_le_neg (x : ℝ) (hx : x < 1) : Real.log (1 - x) ≤ -x := by linarith [Real.log_le_sub_one_of_pos (sub_pos.2 hx)]

theorem sub_one_le_mul_log (x : ℝ) (hx : 0 < x) : x - 1 ≤ x * Real.log x := by
  have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hx) hx.le
  rwa [mul_sub, mul_inv_cancel₀ hx.ne', mul_one] at h

theorem sq_div_two_le_exp (x : ℝ) (hx : 0 ≤ x) : x ^ 2 / 2 ≤ Real.exp x := by linarith [Real.quadratic_le_exp_of_nonneg hx]

theorem exp_two_bounds : 7 < Real.exp 2 ∧ Real.exp 2 < 8 := by
  rw [← one_add_one_eq_two, Real.exp_add]
  constructor <;> nlinarith [Real.exp_one_gt_d9, Real.exp_one_lt_d9]

theorem one_lt_log_three : 1 < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).2 (Real.exp_one_lt_d9.trans (by norm_num))

end Inequalities
