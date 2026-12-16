import Mathlib

namespace Inequalities

theorem am_gm_two_sqrt (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a * b) ≤ (a + b) / 2 := by
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith [sq_nonneg (a - b)]

theorem abs_add_three_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  rw [abs_le]
  constructor <;> linarith [le_abs_self a, neg_abs_le a, le_abs_self b, neg_abs_le b, le_abs_self c, neg_abs_le c]

theorem two_pow_le_factorial_succ (n : ℕ) : 2 ^ n ≤ (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ (n+1), pow_succ]
    calc 2 ^ n * 2 ≤ (n+1).factorial * (n+1+1) := Nat.mul_le_mul ih (by omega)
      _ = (n+1+1) * (n+1).factorial := Nat.mul_comm _ _

theorem add_mul_inv_add_inv_ge_four (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 ≤ (a + b) * (1 / a + 1 / b) := by
  have h : (a + b) * (1 / a + 1 / b) = (a + b)^2 / (a * b) := by
    field_simp <;> ring
  rw [h, le_div_iff₀ (mul_pos ha hb)]
  nlinarith [sq_nonneg (a - b)]

theorem sqrt_le_half_add_one (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ≤ (x + 1) / 2 := by
  have h := Real.sq_sqrt hx
  nlinarith [sq_nonneg (Real.sqrt x - 1), h]

theorem one_sub_inv_le_log (x : ℝ) (hx : 0 < x) : 1 - 1 / x ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  rw [one_div]
  linarith

theorem choose_le_two_pow_self (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases hk : k ≤ n
  · have h := Nat.sum_range_choose n
    have h2 : n.choose k ≤ ∑ i ∈ Finset.range (n+1), n.choose i :=
      Finset.single_le_sum (f := fun i => n.choose i) (fun i _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    rw [h] at h2
    exact h2
  · have : n < k := by omega
    rw [Nat.choose_eq_zero_of_lt this]
    exact Nat.zero_le _

theorem sum_range_sq_le_cube_nat (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih, Nat.zero_le n, Nat.zero_le (n^2)]

theorem exp_le_inv_one_sub (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (by linarith)]
  have h1 := Real.add_one_le_exp (-x)
  have h : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]; simp
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
  nlinarith [h2, h]

theorem min_le_avg_and_avg_le_max (a b : ℝ) : min a b ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ max a b := by
  constructor
  · have h1 : min a b ≤ a := min_le_left a b
    have h2 : min a b ≤ b := min_le_right a b
    linarith
  · have h1 : a ≤ max a b := le_max_left a b
    have h2 : b ≤ max a b := le_max_right a b
    linarith

theorem quartic_minus_linear_nonneg (x : ℝ) : 0 ≤ x ^ 4 - 4 * x + 3 := by
  nlinarith [mul_nonneg (sq_nonneg (x-1)) (add_nonneg (sq_nonneg (x+1)) (by norm_num : (0:ℝ) ≤ 2))]

theorem am_gm_three (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : a * b * c ≤ ((a + b + c) / 3) ^ 3 := by
  nlinarith [mul_nonneg ha (sq_nonneg (a - b)), mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg ha (sq_nonneg (c - a)),
    mul_nonneg hb (sq_nonneg (a - b)), mul_nonneg hb (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (c - a)),
    mul_nonneg hc (sq_nonneg (a - b)), mul_nonneg hc (sq_nonneg (b - c)), mul_nonneg hc (sq_nonneg (c - a))]

theorem abs_div_one_add_sq_le_half (x : ℝ) : |x / (1 + x ^ 2)| ≤ 1 / 2 := by
  have hpos : (0:ℝ) < 1 + x ^ 2 := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

theorem add_div_one_add_le_sum_div (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) / (1 + a + b) ≤ a / (1 + a) + b / (1 + b) := by
  have h1 : 0 < 1 + a := by linarith
  have h2 : 0 < 1 + b := by linarith
  have h3 : 0 < 1 + a + b := by linarith
  have key : a / (1 + a) + b / (1 + b) - (a + b) / (1 + a + b)
      = (2 * a * b + a * b * (a + b)) / ((1 + a) * (1 + b) * (1 + a + b)) := by
    field_simp
    ring
  have hnn : 0 ≤ (2 * a * b + a * b * (a + b)) / ((1 + a) * (1 + b) * (1 + a + b)) := by
    apply div_nonneg
    · have := mul_nonneg ha hb
      have := mul_nonneg (mul_nonneg ha hb) (add_nonneg ha hb)
      linarith
    · positivity
  linarith

theorem three_mul_pairwise_le_sq_sum (a b c : ℝ) : 3 * (a * b + b * c + c * a) ≤ (a + b + c) ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem central_binom_le_four_pow (n : ℕ) : Nat.choose (2 * n) n ≤ 4 ^ n := by
  have h := Nat.sum_range_choose (2*n)
  have h2 : Nat.choose (2*n) n ≤ ∑ m ∈ Finset.range (2*n+1), Nat.choose (2*n) m :=
    Finset.single_le_sum (f := fun m => Nat.choose (2*n) m) (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  rw [h] at h2
  calc _ ≤ 2^(2*n) := h2
    _ = 4^n := by rw [pow_mul]; norm_num

theorem one_sub_pow_mul_one_add_mul_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : (1 - x) ^ n * (1 + (n : ℝ) * x) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hp : 0 ≤ (1-x)^k := pow_nonneg (by linarith) k
    have heq : (1-x)^(k+1) * (1 + ((k+1:ℕ):ℝ)*x) = (1-x)^k * ((1 + (k:ℝ)*x) - ((k:ℝ)+1)*x^2) := by
      push_cast; ring
    rw [heq]
    have h2 : 0 ≤ ((k:ℝ)+1)*x^2 := by positivity
    calc (1-x)^k * ((1 + (k:ℝ)*x) - ((k:ℝ)+1)*x^2) ≤ (1-x)^k * (1 + (k:ℝ)*x) := by
          apply mul_le_mul_of_nonneg_left _ hp
          linarith
      _ ≤ 1 := ih

theorem two_mul_sub_le_sq_div (a b : ℝ) (hb : 0 < b) : 2 * a - b ≤ a ^ 2 / b := by
  rw [le_div_iff₀ hb]
  nlinarith [sq_nonneg (a - b)]

theorem sq_mul_one_sub_le_four_div_27 (x : ℝ) (hx : 0 ≤ x) : x ^ 2 * (1 - x) ≤ 4 / 27 := by
  nlinarith [mul_nonneg (sq_nonneg (x-2/3)) (by linarith : (0:ℝ) ≤ x + 1/3)]

theorem abs_chebyshev_three_le_one (x : ℝ) (hx : |x| ≤ 1) : |4 * x ^ 3 - 3 * x| ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ x + 1) (sq_nonneg (2*x-1))]
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - x) (sq_nonneg (2*x+1))]

theorem log_le_two_mul_sqrt_sub_one (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * (Real.sqrt x - 1) := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx.le
  have h2 := Real.log_le_sub_one_of_pos hs
  linarith

theorem one_sub_sq_le_inv_one_add_sq (x : ℝ) : 1 - x ^ 2 ≤ 1 / (1 + x ^ 2) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x^2)]

theorem sum_two_pow_lt_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem le_sqrt_self_of_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ≤ Real.sqrt x := by
  have h2 : x^2 ≤ x := by nlinarith
  have h3 := Real.sqrt_le_sqrt h2
  rwa [Real.sqrt_sq h0] at h3

theorem two_mul_sum_range_le_sq_nat (n : ℕ) : 2 * ∑ i ∈ Finset.range n, i ≤ n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem abs_sub_le_max_of_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |a - b| ≤ max a b := by
  have h1 : a ≤ max a b := le_max_left a b
  have h2 : b ≤ max a b := le_max_right a b
  rw [abs_le]
  constructor <;> linarith

theorem exp_one_mul_le_exp (x : ℝ) : Real.exp 1 * x ≤ Real.exp x := by
  have h := Real.add_one_le_exp (x - 1)
  have h2 : Real.exp x = Real.exp 1 * Real.exp (x - 1) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 := mul_le_mul_of_nonneg_left h (Real.exp_pos 1).le
  rw [sub_add_cancel] at h3
  linarith

theorem cube_sum_le_nine_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b + c) ^ 3 ≤ 9 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a-b)),
    mul_nonneg (add_nonneg hb hc) (sq_nonneg (b-c)),
    mul_nonneg (add_nonneg ha hc) (sq_nonneg (a-c)),
    mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (a-b)),
    mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (b-c)),
    mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (a-c))]

theorem two_mul_sum_le_sum_sq_add_three (a b c : ℝ) : 2 * (a + b + c) ≤ a ^ 2 + b ^ 2 + c ^ 2 + 3 := by
  nlinarith [sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg (c - 1)]

theorem log_add_log_le_two_log_avg (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : Real.log a + Real.log b ≤ 2 * Real.log ((a + b) / 2) := by
  have h1 : Real.log a + Real.log b = Real.log (a*b) := (Real.log_mul ha.ne' hb.ne').symm
  have h2 : 2 * Real.log ((a+b)/2) = Real.log (((a+b)/2)^2) := by
    rw [Real.log_pow] <;> norm_num
  rw [h1, h2]
  apply Real.log_le_log (by positivity)
  nlinarith [sq_nonneg (a-b)]

theorem sq_div_two_le_sum_range_succ (n : ℕ) : (n : ℝ) ^ 2 / 2 ≤ ∑ i ∈ Finset.range n, ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have h : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    nlinarith [ih, h]

theorem fib_lt_two_pow (n : ℕ) : Nat.fib n < 2 ^ n := by
  have h : ∀ n : ℕ, Nat.fib n < 2 ^ n ∧ Nat.fib (n+1) < 2 ^ (n+1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨h2, ?_⟩
      rw [Nat.fib_add_two, pow_succ, pow_succ]
      rw [pow_succ] at h2
      omega
  exact (h n).1

theorem div_lt_add_div_add_of_lt (a b c : ℝ) (ha : 0 ≤ a) (hab : a < b) (hc : 0 < c) : a / b < (a + c) / (b + c) := by
  have hb : 0 < b := lt_of_le_of_lt ha hab
  have hbc : 0 < b + c := by linarith
  rw [div_lt_div_iff₀ hb hbc]
  nlinarith [mul_lt_mul_of_pos_right hab hc]

theorem sum_inv_succ_le_card (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ≤ (n : ℝ) := by
  have h : ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ≤ (Finset.range n).card • (1 : ℝ) := by
    apply Finset.sum_le_card_nsmul
    intro i _
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    linarith
  simpa using h

theorem convex_comb_sq_le (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t * a + (1 - t) * b) ^ 2 ≤ t * a ^ 2 + (1 - t) * b ^ 2 := by
  have h := mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (a - b))
  nlinarith [h]

theorem sq_div_one_add_pow_four_le_half (x : ℝ) : x ^ 2 / (1 + x ^ 4) ≤ 1 / 2 := by
  have h : (0:ℝ) < 1 + x ^ 4 := by positivity
  rw [div_le_iff₀ h]
  nlinarith [sq_nonneg (x ^ 2 - 1)]

theorem two_pow_le_central_binom (n : ℕ) : 2 ^ n ≤ Nat.choose (2 * n) n := by
  have e : ∀ m, (2*m).choose m = m.centralBinom := fun m => (Nat.centralBinom_eq_two_mul_choose m).symm
  simp only [e]
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    have h3 : (n+1) * (2 * Nat.centralBinom n) ≤ (n+1) * Nat.centralBinom (n+1) := by
      rw [h]
      nlinarith [Nat.zero_le (n * Nat.centralBinom n), Nat.zero_le (Nat.centralBinom n)]
    have h2 : 2 * Nat.centralBinom n ≤ Nat.centralBinom (n+1) :=
      Nat.le_of_mul_le_mul_left h3 (Nat.succ_pos n)
    rw [pow_succ]
    linarith

theorem quarter_le_sin_pow_six_add_cos_pow_six (x : ℝ) : 1 / 4 ≤ Real.sin x ^ 6 + Real.cos x ^ 6 := by
  have h : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by
    have := Real.sin_sq_add_cos_sq x
    linarith
  have h6 : Real.sin x ^ 6 + Real.cos x ^ 6 = (Real.sin x ^ 2) ^ 3 + (Real.cos x ^ 2) ^ 3 := by
    ring
  rw [h6, h]
  nlinarith [sq_nonneg (Real.sin x ^ 2 - 1 / 2)]

theorem min_le_harmonic_le_max (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : min a b ≤ 2 * a * b / (a + b) ∧ 2 * a * b / (a + b) ≤ max a b := by
  have hab : 0 < a + b := add_pos ha hb
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor
    · rw [le_div_iff₀ hab]
      nlinarith [mul_le_mul_of_nonneg_left h ha.le]
    · rw [div_le_iff₀ hab]
      nlinarith [mul_le_mul_of_nonneg_left h hb.le]
  · rw [min_eq_right h, max_eq_left h]
    constructor
    · rw [le_div_iff₀ hab]
      nlinarith [mul_le_mul_of_nonneg_left h hb.le]
    · rw [div_le_iff₀ hab]
      nlinarith [mul_le_mul_of_nonneg_left h ha.le]

theorem pairwise_sum_le_third_of_sum_one (a b c : ℝ) (h : a + b + c = 1) : a * b + b * c + c * a ≤ 1 / 3 := by
  have hc : c = 1 - a - b := by linarith
  subst hc
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - (1 - a - b)), sq_nonneg ((1 - a - b) - a)]

theorem prod_sub_le_mul_of_nonneg (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b - c) * (b + c - a) * (c + a - b) ≤ a * b * c := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;> rcases le_total a c with h3 | h3 <;>
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3),
    mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3),
    mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg ha hc,
    sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (a-c),
    mul_nonneg ha (sq_nonneg (b-c)), mul_nonneg hb (sq_nonneg (a-c)),
    mul_nonneg hc (sq_nonneg (a-b)),
    mul_nonneg ha (sq_nonneg (a-b)), mul_nonneg ha (sq_nonneg (a-c)),
    mul_nonneg hb (sq_nonneg (a-b)), mul_nonneg hb (sq_nonneg (b-c)),
    mul_nonneg hc (sq_nonneg (a-c)), mul_nonneg hc (sq_nonneg (b-c))]

theorem inv_succ_le_log_one_add_inv (n : ℕ) (hn : 0 < n) : 1 / ((n : ℝ) + 1) ≤ Real.log (1 + 1 / (n : ℝ)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := hn'.ne'
  have hn1 : (n:ℝ) + 1 ≠ 0 := by positivity
  have h := Real.log_le_sub_one_of_pos (x := (n:ℝ)/(n+1)) (by positivity)
  have h2 : 1 + 1/(n:ℝ) = ((n:ℝ)/(n+1))⁻¹ := by
    field_simp <;> ring
  have h3 : (n:ℝ)/(n+1) - 1 = -(1/((n:ℝ)+1)) := by
    field_simp <;> ring
  rw [h2, Real.log_inv]
  linarith

theorem abs_sqrt_sub_sqrt_le_sqrt_abs_sub (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  have hx := Real.sq_sqrt ha
  have hy := Real.sq_sqrt hb
  have x0 := Real.sqrt_nonneg a
  have y0 := Real.sqrt_nonneg b
  apply Real.abs_le_sqrt
  rcases le_total a b with h | h
  · have h2 : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt h
    rw [abs_of_nonpos (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 h2) x0]
  · have h2 : Real.sqrt b ≤ Real.sqrt a := Real.sqrt_le_sqrt h
    rw [abs_of_nonneg (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 h2) y0]

theorem sum_range_succ_le_sq_nat (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) ≤ n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem pow_three_halves_le_fib (n : ℕ) : (3 / 2 : ℝ) ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  have f2 : Nat.fib 2 = 1 := by decide
  have f3 : Nat.fib 3 = 2 := by decide
  have h : ∀ n : ℕ, (3/2:ℝ)^n ≤ (Nat.fib (n+2) : ℝ) ∧ (3/2:ℝ)^(n+1) ≤ (Nat.fib (n+3) : ℝ) := by
    intro n
    induction n with
    | zero =>
      constructor
      · show (3/2:ℝ)^0 ≤ (Nat.fib 2 : ℝ)
        rw [f2]; norm_num
      · show (3/2:ℝ)^(0+1) ≤ (Nat.fib 3 : ℝ)
        rw [f3]; norm_num
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have h1 : Nat.fib (k+1+3) = Nat.fib (k+2) + Nat.fib (k+3) :=
        Nat.fib_add_two (n := k+2)
      rw [h1]
      push_cast
      have e1 : (3/2:ℝ)^(k+1+1) = (3/2:ℝ)^k * (9/4) := by ring
      have e2 : (3/2:ℝ)^(k+1) = (3/2:ℝ)^k * (3/2) := by ring
      have hp : (0:ℝ) ≤ (3/2:ℝ)^k := by positivity
      have a := ih.1
      have b := ih.2
      rw [e1]
      rw [e2] at b
      linarith
  exact (h n).1

theorem two_mul_factorial_le_factorial_succ (n : ℕ) (hn : 1 ≤ n) : 2 * n.factorial ≤ (n + 1).factorial := by
  rw [Nat.factorial_succ]
  exact Nat.mul_le_mul_right _ (by omega)

theorem succ_sq_le_two_mul_sq (n : ℕ) (hn : 3 ≤ n) : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by
  have h : 3 * n ≤ n * n := Nat.mul_le_mul_right n hn
  nlinarith [h, hn]

theorem half_lt_log_two_lt_one : 1 / 2 < Real.log 2 ∧ Real.log 2 < 1 := by
  constructor
  · have h := Real.log_two_gt_d9
    first
      | linarith
      | (norm_num at h; linarith)
  · have h := Real.log_two_lt_d9
    first
      | linarith
      | (norm_num at h; linarith)

theorem pow_two_mul_pow_three_add_le_pow_five (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b ^ 3 + a ^ 3 * b ^ 2 ≤ a ^ 5 + b ^ 5 := by
  have h : 0 ≤ (a-b)^2 * ((a+b)*(a^2+a*b+b^2)) := by positivity
  nlinarith [h]

theorem eight_le_prod_one_add_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 8 ≤ (1 + a / b) * (1 + b / c) * (1 + c / a) := by
  have h : (1 + a / b) * (1 + b / c) * (1 + c / a) = (b+a)*(c+b)*(a+c)/(a*b*c) := by
    field_simp <;> ring
  rw [h, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg ha.le (sq_nonneg (b-c)), mul_nonneg hb.le (sq_nonneg (c-a)), mul_nonneg hc.le (sq_nonneg (a-b))]

theorem abs_pow_sub_pow_le_mul_abs_sub (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (n : ℕ) : |x ^ n - y ^ n| ≤ (n : ℝ) * |x - y| := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : x^(k+1) - y^(k+1) = x*(x^k - y^k) + y^k*(x-y) := by ring
    rw [h]
    have h0 : |x*(x^k-y^k) + y^k*(x-y)| ≤ |x*(x^k-y^k)| + |y^k*(x-y)| := by
      first | exact abs_add_le _ _ | exact abs_add _ _
    have h1 : |x| * |x^k-y^k| ≤ 1 * ((k:ℝ) * |x-y|) :=
      mul_le_mul hx ih (abs_nonneg _) zero_le_one
    have h2 : |y|^k ≤ 1 := pow_le_one₀ (abs_nonneg _) hy
    have h3 : |y|^k * |x-y| ≤ 1 * |x-y| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    rw [abs_mul, abs_mul, abs_pow] at h0
    push_cast
    linarith

theorem abs_mul_sub_mul_le (x y a b : ℝ) : |x * y - a * b| ≤ |x| * |y - b| + |b| * |x - a| := by
  have h : x * y - a * b = x * (y - b) + b * (x - a) := by ring
  rw [h]
  calc |x * (y - b) + b * (x - a)| ≤ |x * (y - b)| + |b * (x - a)| := abs_add_le _ _
    _ = |x| * |y - b| + |b| * |x - a| := by rw [abs_mul, abs_mul]

theorem mediant_between_min_max (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) : min (a / b) (c / d) ≤ (a + c) / (b + d) ∧ (a + c) / (b + d) ≤ max (a / b) (c / d) := by
  have hbd : 0 < b + d := add_pos hb hd
  constructor
  · rw [le_div_iff₀ hbd]
    have h1 : min (a / b) (c / d) ≤ a / b := min_le_left _ _
    have h2 : min (a / b) (c / d) ≤ c / d := min_le_right _ _
    have h1' := (le_div_iff₀ hb).mp h1
    have h2' := (le_div_iff₀ hd).mp h2
    nlinarith
  · rw [div_le_iff₀ hbd]
    have h1 : a / b ≤ max (a / b) (c / d) := le_max_left _ _
    have h2 : c / d ≤ max (a / b) (c / d) := le_max_right _ _
    have h1' := (div_le_iff₀ hb).mp h1
    have h2' := (div_le_iff₀ hd).mp h2
    nlinarith

theorem exp_neg_le_inv_one_add (x : ℝ) (hx : -1 < x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  have h1 : 0 < 1 + x := by linarith
  have h2 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le h1 h2

theorem mul_div_sq_add_sq_le_half (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a * b / (a ^ 2 + b ^ 2) ≤ 1 / 2 := by
  have h : 0 < a ^ 2 + b ^ 2 := by positivity
  rw [div_le_iff₀ h]
  nlinarith [sq_nonneg (a - b)]

theorem sum_range_pow_le_pow_succ_nat (n k : ℕ) : ∑ i ∈ Finset.range n, i ^ k ≤ n ^ (k + 1) := by
  calc ∑ i ∈ Finset.range n, i ^ k ≤ (Finset.range n).card • (n ^ k) := by
        apply Finset.sum_le_card_nsmul
        intro i hi
        exact Nat.pow_le_pow_left (le_of_lt (Finset.mem_range.mp hi)) k
    _ = n ^ (k+1) := by
        rw [Finset.card_range, smul_eq_mul, pow_succ, mul_comm]

theorem mul_exp_neg_le_exp_neg_one (x : ℝ) : x * Real.exp (-x) ≤ Real.exp (-1) := by
  have h := Real.add_one_le_exp (x - 1)
  have h2 : Real.exp (-1) = Real.exp (x - 1) * Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

theorem sqrt_six_bounds : 12 / 5 < Real.sqrt 6 ∧ Real.sqrt 6 < 5 / 2 := by
  have h0 : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
  have h1 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  constructor
  · by_contra h
    push_neg at h
    nlinarith
  · by_contra h
    push_neg at h
    nlinarith

end Inequalities
