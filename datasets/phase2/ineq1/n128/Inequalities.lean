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

theorem sq_le_two_pow_of_four_le (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : (n+1)^2 ≤ 2 * n^2 := by nlinarith
    calc (n+1)^2 ≤ 2 * n^2 := h1
      _ ≤ 2 * 2^n := by omega
      _ = 2^(n+1) := by rw [pow_succ]; ring

theorem two_pow_le_factorial_succ (n : ℕ) : 2 ^ n ≤ (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ (n+1), pow_succ]
    calc 2 ^ n * 2 ≤ (n+1).factorial * (n+1+1) := Nat.mul_le_mul ih (by omega)
      _ = (n+1+1) * (n+1).factorial := Nat.mul_comm _ _

theorem nesbitt_inequality (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 / 2 ≤ a / (b + c) + b / (c + a) + c / (a + b) := by
  have h1 : (b + c) ≠ 0 := by positivity
  have h2 : (c + a) ≠ 0 := by positivity
  have h3 : (a + b) ≠ 0 := by positivity
  rw [div_add_div _ _ h1 h2, div_add_div _ _ (mul_ne_zero h1 h2) h3, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (add_pos ha hb).le (sq_nonneg (a-b)), mul_nonneg (add_pos hb hc).le (sq_nonneg (b-c)), mul_nonneg (add_pos hc ha).le (sq_nonneg (c-a))]

theorem add_mul_inv_add_inv_ge_four (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 ≤ (a + b) * (1 / a + 1 / b) := by
  have h : (a + b) * (1 / a + 1 / b) = (a + b)^2 / (a * b) := by
    field_simp <;> ring
  rw [h, le_div_iff₀ (mul_pos ha hb)]
  nlinarith [sq_nonneg (a - b)]

theorem sqrt_add_le_add_sqrt (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 := Real.sq_sqrt hx
  have h2 := Real.sq_sqrt hy
  have h3 := Real.sqrt_nonneg x
  have h4 := Real.sqrt_nonneg y
  nlinarith [mul_nonneg h3 h4]

theorem sqrt_le_half_add_one (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ≤ (x + 1) / 2 := by
  have h := Real.sq_sqrt hx
  nlinarith [sq_nonneg (Real.sqrt x - 1), h]

theorem one_sub_inv_le_log (x : ℝ) (hx : 0 < x) : 1 - 1 / x ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  rw [one_div]
  linarith

theorem four_mul_le_add_sq_nat (a b : ℕ) : 4 * a * b ≤ (a + b) ^ 2 := by
  have h : 4 * (a:ℤ) * b ≤ ((a:ℤ) + b) ^ 2 := by
    nlinarith [sq_nonneg ((a:ℤ) - b)]
  exact_mod_cast h

theorem factorial_le_pow_self (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ]
    have h : k ^ k ≤ (k+1) ^ k := Nat.pow_le_pow_left (Nat.le_succ k) k
    calc (k+1) * k.factorial ≤ (k+1) * (k+1)^k := Nat.mul_le_mul_left _ (ih.trans h)
      _ = (k+1)^k * (k+1) := by ring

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

theorem arith_mean_le_quadratic_mean (a b : ℝ) : (a + b) / 2 ≤ Real.sqrt ((a ^ 2 + b ^ 2) / 2) := by
  have h : ((a + b) / 2) ^ 2 ≤ (a ^ 2 + b ^ 2) / 2 := by
    nlinarith [sq_nonneg (a - b)]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt h)

theorem pow_succ_lt_pow_of_lt_one (x : ℝ) (h0 : 0 < x) (h1 : x < 1) (n : ℕ) : x ^ (n + 1) < x ^ n := by
  rw [pow_succ]
  exact mul_lt_of_lt_one_right (pow_pos h0 n) h1

theorem exp_le_inv_one_sub (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (by linarith)]
  have h1 := Real.add_one_le_exp (-x)
  have h : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]; simp
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
  nlinarith [h2, h]

theorem sin_mul_cos_le_half (x : ℝ) : Real.sin x * Real.cos x ≤ 1 / 2 := by
  nlinarith [sq_nonneg (Real.sin x - Real.cos x), Real.sin_sq_add_cos_sq x]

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

theorem sq_sum_four_le (a b c d : ℝ) : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

theorem mixed_fourth_le_sum_fourth (a b : ℝ) : a ^ 3 * b + a * b ^ 3 ≤ a ^ 4 + b ^ 4 := by
  nlinarith [mul_nonneg (sq_nonneg (a-b)) (sq_nonneg (a+b)), mul_nonneg (sq_nonneg (a-b)) (sq_nonneg a), mul_nonneg (sq_nonneg (a-b)) (sq_nonneg b)]

theorem three_mul_pairwise_le_sq_sum (a b c : ℝ) : 3 * (a * b + b * c + c * a) ≤ (a + b + c) ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem choose_le_pow_self (n k : ℕ) : n.choose k ≤ n ^ k := by
  calc n.choose k ≤ Nat.factorial k * n.choose k := by
        first
          | exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
          | (have := Nat.factorial_pos k; nlinarith [Nat.zero_le (n.choose k)])
    _ = n.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose n k).symm
    _ ≤ n ^ k := Nat.descFactorial_le_pow n k

theorem central_binom_le_four_pow (n : ℕ) : Nat.choose (2 * n) n ≤ 4 ^ n := by
  have h := Nat.sum_range_choose (2*n)
  have h2 : Nat.choose (2*n) n ≤ ∑ m ∈ Finset.range (2*n+1), Nat.choose (2*n) m :=
    Finset.single_le_sum (f := fun m => Nat.choose (2*n) m) (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  rw [h] at h2
  calc _ ≤ 2^(2*n) := h2
    _ = 4^n := by rw [pow_mul]; norm_num

theorem two_mul_add_one_le_three_pow (n : ℕ) : 2 * n + 1 ≤ 3 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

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

theorem titu_two_terms (a b x y : ℝ) (hx : 0 < x) (hy : 0 < y) : (a + b) ^ 2 / (x + y) ≤ a ^ 2 / x + b ^ 2 / y := by
  have hxy : x + y ≠ 0 := by positivity
  have hx' : x ≠ 0 := hx.ne'
  have hy' : y ≠ 0 := hy.ne'
  have h : a^2/x + b^2/y - (a+b)^2/(x+y) = (a*y-b*x)^2/(x*y*(x+y)) := by
    field_simp
    ring
  have h2 : 0 ≤ (a*y-b*x)^2/(x*y*(x+y)) := by positivity
  linarith

theorem harmonic_le_geometric_mean (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 * a * b / (a + b) ≤ Real.sqrt (a * b) := by
  have hab : 0 < a * b := mul_pos ha hb
  have hs : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr hab
  have hss : Real.sqrt (a * b) * Real.sqrt (a * b) = a * b := Real.mul_self_sqrt hab.le
  have h : Real.sqrt (a * b) ≤ (a + b) / 2 := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [sq_nonneg (a - b)]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h hs.le]

theorem sq_mul_one_sub_le_four_div_27 (x : ℝ) (hx : 0 ≤ x) : x ^ 2 * (1 - x) ≤ 4 / 27 := by
  nlinarith [mul_nonneg (sq_nonneg (x-2/3)) (by linarith : (0:ℝ) ≤ x + 1/3)]

theorem abs_chebyshev_three_le_one (x : ℝ) (hx : |x| ≤ 1) : |4 * x ^ 3 - 3 * x| ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ x + 1) (sq_nonneg (2*x-1))]
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - x) (sq_nonneg (2*x+1))]

theorem sum_range_sq_le_cube_div_three (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 / 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [ih, (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

theorem two_mul_le_sq_add_sq_nat (a b : ℕ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  have h : (2 * (a:ℤ) * (b:ℤ)) ≤ (a:ℤ)^2 + (b:ℤ)^2 := by
    nlinarith [sq_nonneg ((a:ℤ) - (b:ℤ))]
  exact_mod_cast h

theorem add_inv_le_sq_add_inv_sq (x : ℝ) (hx : 0 < x) : x + 1 / x ≤ x ^ 2 + 1 / x ^ 2 := by
  have hy : 0 < 1 / x := by positivity
  have hxy : x * (1 / x) = 1 := by field_simp
  rw [← one_div_pow]
  generalize 1 / x = y at hy hxy ⊢
  have ht : x + y ≥ 2 := by
    nlinarith [sq_nonneg (x - y)]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (by linarith : (0:ℝ) ≤ x + y + 1)]

theorem log_le_two_mul_sqrt_sub_one (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * (Real.sqrt x - 1) := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx.le
  have h2 := Real.log_le_sub_one_of_pos hs
  linarith

theorem one_sub_sq_le_inv_one_add_sq (x : ℝ) : 1 - x ^ 2 ≤ 1 / (1 + x ^ 2) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x^2)]

theorem sum_geometric_half_lt_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i < 2 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h n]
  have : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  linarith

theorem sum_two_pow_lt_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem le_fib_succ (n : ℕ) : n ≤ Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : Nat.fib (n+1+1) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
    rcases n with _ | m
    · simp
    · have h2 := Nat.fib_pos.mpr (Nat.succ_pos m)
      have h3 : Nat.fib (m+1) = Nat.fib (Nat.succ m) := rfl
      omega

theorem cyclic_sq_mul_le_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : a ^ 2 * b + b ^ 2 * c + c ^ 2 * a ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  have h1 : 0 ≤ (a - b) ^ 2 * (2 * a + b) := mul_nonneg (sq_nonneg _) (by linarith)
  have h2 : 0 ≤ (b - c) ^ 2 * (2 * b + c) := mul_nonneg (sq_nonneg _) (by linarith)
  have h3 : 0 ≤ (c - a) ^ 2 * (2 * c + a) := mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith [h1, h2, h3]

theorem abs_sub_le_abs_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  rw [abs_le]
  have ha := abs_cases a
  have hb := abs_cases b
  constructor <;> rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hb with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith

theorem le_sqrt_self_of_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ≤ Real.sqrt x := by
  have h2 : x^2 ≤ x := by nlinarith
  have h3 := Real.sqrt_le_sqrt h2
  rwa [Real.sqrt_sq h0] at h3

theorem cube_mean_le_mean_cube (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : ((a + b) / 2) ^ 3 ≤ (a ^ 3 + b ^ 3) / 2 := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

theorem div_one_add_le_log_one_add (x : ℝ) (hx : -1 < x) : x / (1 + x) ≤ Real.log (1 + x) := by
  have h : 0 < 1 + x := by linarith
  have h2 := Real.one_sub_inv_le_log_of_pos h
  have hne : (1 + x) ≠ 0 := h.ne'
  have e : x / (1 + x) = 1 - (1 + x)⁻¹ := by
    field_simp <;> ring
  rw [e]
  exact h2

theorem two_mul_sum_range_le_sq_nat (n : ℕ) : 2 * ∑ i ∈ Finset.range n, i ≤ n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem two_mul_sq_le_pow_four_add_one (x : ℝ) : 2 * x ^ 2 ≤ x ^ 4 + 1 := by
  nlinarith [sq_nonneg (x ^ 2 - 1)]

theorem sq_add_sq_ge_half_sq_sum (a b : ℝ) : (a + b) ^ 2 / 2 ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem cyclic_four_sum_le_sum_sq (a b c d : ℝ) : a * b + b * c + c * d + d * a ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - d), sq_nonneg (d - a)]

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

theorem factorial_mul_choose_le_pow (n k : ℕ) : k.factorial * n.choose k ≤ n ^ k := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow n k

theorem cube_sum_le_nine_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b + c) ^ 3 ≤ 9 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a-b)),
    mul_nonneg (add_nonneg hb hc) (sq_nonneg (b-c)),
    mul_nonneg (add_nonneg ha hc) (sq_nonneg (a-c)),
    mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (a-b)),
    mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (b-c)),
    mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (a-c))]

theorem two_mul_sum_le_sum_sq_add_three (a b c : ℝ) : 2 * (a + b + c) ≤ a ^ 2 + b ^ 2 + c ^ 2 + 3 := by
  nlinarith [sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg (c - 1)]

theorem prod_mul_sum_le_sum_pow_four (x y z : ℝ) : x * y * z * (x + y + z) ≤ x ^ 4 + y ^ 4 + z ^ 4 := by
  nlinarith [sq_nonneg (x^2 - y^2), sq_nonneg (y^2 - z^2), sq_nonneg (z^2 - x^2), sq_nonneg (x*y - y*z), sq_nonneg (y*z - z*x), sq_nonneg (z*x - x*y)]

theorem log_add_log_le_two_log_avg (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : Real.log a + Real.log b ≤ 2 * Real.log ((a + b) / 2) := by
  have h1 : Real.log a + Real.log b = Real.log (a*b) := (Real.log_mul ha.ne' hb.ne').symm
  have h2 : 2 * Real.log ((a+b)/2) = Real.log (((a+b)/2)^2) := by
    rw [Real.log_pow] <;> norm_num
  rw [h1, h2]
  apply Real.log_le_log (by positivity)
  nlinarith [sq_nonneg (a-b)]

theorem abs_sin_add_cos_le_sqrt_two (x : ℝ) : |Real.sin x + Real.cos x| ≤ Real.sqrt 2 := by
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (Real.sin x - Real.cos x), Real.sin_sq_add_cos_sq x]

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

theorem max_le_abs_add_abs (a b : ℝ) : max a b ≤ |a| + |b| := by
  apply max_le
  · linarith [le_abs_self a, abs_nonneg b]
  · linarith [le_abs_self b, abs_nonneg a]

theorem min_le_sqrt_mul_le_max (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : min a b ≤ Real.sqrt (a * b) ∧ Real.sqrt (a * b) ≤ max a b := by
  have hm0 : 0 ≤ min a b := le_min ha hb
  have hM0 : 0 ≤ max a b := le_trans ha (le_max_left a b)
  constructor
  · have h1 : min a b * min a b ≤ a * b :=
      mul_le_mul (min_le_left a b) (min_le_right a b) hm0 ha
    calc min a b = Real.sqrt (min a b * min a b) := (Real.sqrt_mul_self hm0).symm
      _ ≤ Real.sqrt (a * b) := Real.sqrt_le_sqrt h1
  · have h1 : a * b ≤ max a b * max a b :=
      mul_le_mul (le_max_left a b) (le_max_right a b) hb hM0
    calc Real.sqrt (a * b) ≤ Real.sqrt (max a b * max a b) := Real.sqrt_le_sqrt h1
      _ = max a b := Real.sqrt_mul_self hM0

theorem div_lt_add_div_add_of_lt (a b c : ℝ) (ha : 0 ≤ a) (hab : a < b) (hc : 0 < c) : a / b < (a + c) / (b + c) := by
  have hb : 0 < b := lt_of_le_of_lt ha hab
  have hbc : 0 < b + c := by linarith
  rw [div_lt_div_iff₀ hb hbc]
  nlinarith [mul_lt_mul_of_pos_right hab hc]

theorem nine_div_sum_le_sum_inv (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 9 / (a + b + c) ≤ 1 / a + 1 / b + 1 / c := by
  have key : 1/a+1/b+1/c - 9/(a+b+c) = (a*(b-c)^2 + b*(c-a)^2 + c*(a-b)^2)/(a*b*c*(a+b+c)) := by
    field_simp
    ring
  have h : 0 ≤ (a*(b-c)^2 + b*(c-a)^2 + c*(a-b)^2)/(a*b*c*(a+b+c)) := by
    positivity
  linarith

theorem floor_add_bounds (x y : ℝ) : ⌊x⌋ + ⌊y⌋ ≤ ⌊x + y⌋ ∧ ⌊x + y⌋ ≤ ⌊x⌋ + ⌊y⌋ + 1 := by
  constructor
  · apply Int.le_floor.mpr
    push_cast
    exact add_le_add (Int.floor_le x) (Int.floor_le y)
  · have h : ⌊x + y⌋ < ⌊x⌋ + ⌊y⌋ + 2 := by
      rw [Int.floor_lt]
      push_cast
      have h1 := Int.lt_floor_add_one x
      have h2 := Int.lt_floor_add_one y
      linarith
    omega

theorem four_pow_le_mul_central_binom (n : ℕ) : 4 ^ n ≤ (2 * n + 1) * Nat.choose (2 * n) n := by
  have h := Nat.sum_range_choose (2*n)
  have h2 : ∑ i ∈ Finset.range (2*n+1), (2*n).choose i ≤ ∑ i ∈ Finset.range (2*n+1), (2*n).choose n := by
    apply Finset.sum_le_sum
    intro i _
    have := Nat.choose_le_middle i (2*n)
    have e : 2*n/2 = n := by omega
    rw [e] at this
    exact this
  have h3 : 4^n = 2^(2*n) := by
    rw [pow_mul]; norm_num
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h2
  rw [h] at h2
  rw [h3]
  exact h2

theorem sq_le_factorial_of_four_le (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ n hn ih =>
    rw [Nat.factorial_succ]
    have h1 : n + 1 ≤ n^2 := by nlinarith
    have h2 : n + 1 ≤ n.factorial := le_trans h1 ih
    calc (n+1)^2 = (n+1)*(n+1) := by ring
      _ ≤ (n+1)*n.factorial := Nat.mul_le_mul_left _ h2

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

theorem cauchy_schwarz_three_dim (a b c d e f : ℝ) : (a * d + b * e + c * f) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) * (d ^ 2 + e ^ 2 + f ^ 2) := by
  nlinarith [sq_nonneg (a * e - b * d), sq_nonneg (a * f - c * d), sq_nonneg (b * f - c * e)]

theorem sum_sq_mul_sq_le_sum_pow_four (a b c : ℝ) : a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2 ≤ a ^ 4 + b ^ 4 + c ^ 4 := by
  nlinarith [sq_nonneg (a^2 - b^2), sq_nonneg (b^2 - c^2), sq_nonneg (c^2 - a^2)]

theorem sq_div_one_add_pow_four_le_half (x : ℝ) : x ^ 2 / (1 + x ^ 4) ≤ 1 / 2 := by
  have h : (0:ℝ) < 1 + x ^ 4 := by positivity
  rw [div_le_iff₀ h]
  nlinarith [sq_nonneg (x ^ 2 - 1)]

theorem cube_mul_one_sub_le (x : ℝ) : x ^ 3 * (1 - x) ≤ 27 / 256 := by
  have h : 0 ≤ x^2 + x/2 + 3/16 := by nlinarith [sq_nonneg (x+1/4)]
  nlinarith [mul_nonneg (sq_nonneg (x-3/4)) h]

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

theorem one_add_pow_le_one_add_mul_two_pow_sub_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : (1 + x) ^ n ≤ 1 + ((2 : ℝ) ^ n - 1) * x := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h2 : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
    have h3 : (1+x)^(k+1) = (1+x)^k*(1+x) := pow_succ _ _
    have h4 : (2:ℝ)^(k+1) = 2^k*2 := pow_succ _ _
    rw [h3, h4]
    calc (1+x)^k*(1+x) ≤ (1+((2:ℝ)^k-1)*x)*(1+x) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
      _ ≤ _ := by
          nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h2) h0) (sub_nonneg.2 h1)]

theorem fourth_power_mean_le (a b : ℝ) : ((a + b) / 2) ^ 4 ≤ (a ^ 4 + b ^ 4) / 2 := by
  nlinarith [sq_nonneg ((a+b)*(a-b)), sq_nonneg ((a-b)^2), sq_nonneg (a-b), sq_nonneg (a+b)]

theorem abs_add_abs_le_abs_add_add_abs_sub (a b : ℝ) : |a| + |b| ≤ |a + b| + |a - b| := by
  rcases abs_cases a with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
  rcases abs_cases b with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
  rcases abs_cases (a + b) with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
  rcases abs_cases (a - b) with ⟨h4, h4'⟩ | ⟨h4, h4'⟩ <;>
  linarith

theorem sqrt_sq_add_sq_le_abs_add_abs (a b : ℝ) : Real.sqrt (a ^ 2 + b ^ 2) ≤ |a| + |b| := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 := sq_abs a
  have h2 := sq_abs b
  have h3 : 0 ≤ |a| * |b| := by positivity
  nlinarith

theorem inv_two_mul_sqrt_succ_le (x : ℝ) (hx : 0 ≤ x) : 1 / (2 * Real.sqrt (x + 1)) ≤ Real.sqrt (x + 1) - Real.sqrt x := by
  have hx1 : (0:ℝ) ≤ x + 1 := by linarith
  have ha : Real.sqrt (x + 1) ^ 2 = x + 1 := Real.sq_sqrt hx1
  have hb : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have hapos : 0 < Real.sqrt (x + 1) := Real.sqrt_pos.2 (by linarith)
  have hba : Real.sqrt x ≤ Real.sqrt (x + 1) := Real.sqrt_le_sqrt (by linarith)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 hba) (sub_nonneg.2 hba)]

theorem exp_avg_le_avg_exp (a b : ℝ) : Real.exp ((a + b) / 2) ≤ (Real.exp a + Real.exp b) / 2 := by
  have h1 : Real.exp ((a + b) / 2) = Real.exp (a / 2) * Real.exp (b / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp a = Real.exp (a / 2) * Real.exp (a / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp b = Real.exp (b / 2) * Real.exp (b / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  nlinarith [sq_nonneg (Real.exp (a / 2) - Real.exp (b / 2))]

theorem quarter_le_sin_pow_six_add_cos_pow_six (x : ℝ) : 1 / 4 ≤ Real.sin x ^ 6 + Real.cos x ^ 6 := by
  have h : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by
    have := Real.sin_sq_add_cos_sq x
    linarith
  have h6 : Real.sin x ^ 6 + Real.cos x ^ 6 = (Real.sin x ^ 2) ^ 3 + (Real.cos x ^ 2) ^ 3 := by
    ring
  rw [h6, h]
  nlinarith [sq_nonneg (Real.sin x ^ 2 - 1 / 2)]

theorem nat_two_mul_div_two_bounds (n : ℕ) : 2 * (n / 2) ≤ n ∧ n ≤ 2 * (n / 2) + 1 := by
  constructor <;> omega

theorem sq_add_le_two_mul_sq_add_sq_nat (a b : ℕ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  zify
  nlinarith [sq_nonneg ((a:ℤ) - (b:ℤ))]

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

theorem two_le_abs_add_inv (x : ℝ) (hx : x ≠ 0) : 2 ≤ |x + 1 / x| := by
  rcases lt_or_gt_of_ne hx with h | h
  · have h1 : x + 1/x + 2 = (x+1)^2/x := by
      field_simp <;> ring
    have h2 : (x+1)^2/x ≤ 0 := div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h.le
    have h3 := neg_abs_le (x + 1/x)
    linarith
  · have h1 : x + 1/x - 2 = (x-1)^2/x := by
      field_simp <;> ring
    have h2 : 0 ≤ (x-1)^2/x := div_nonneg (sq_nonneg _) h.le
    have h3 := le_abs_self (x + 1/x)
    linarith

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

theorem mul_le_quarter_of_add_eq_one (x y : ℝ) (h : x + y = 1) : x * y ≤ 1 / 4 := by
  have hy : y = 1 - x := by linarith
  subst hy
  nlinarith [sq_nonneg (x - 1/2)]

theorem two_le_add_of_mul_eq_one (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (h : x * y = 1) : 2 ≤ x + y := by
  nlinarith [sq_nonneg (x - y), add_pos hx hy, sq_nonneg (x + y - 2)]

theorem log_one_add_inv_le_inv (n : ℕ) (hn : 0 < n) : Real.log (1 + 1 / (n : ℝ)) ≤ 1 / (n : ℝ) := by
  have hx : (0:ℝ) < 1 + 1 / (n : ℝ) := by positivity
  have := Real.log_le_sub_one_of_pos hx
  linarith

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

theorem floor_mul_floor_le_floor_mul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : ⌊x⌋ * ⌊y⌋ ≤ ⌊x * y⌋ := by
  rw [Int.le_floor]
  push_cast
  have hy' : (0:ℝ) ≤ (⌊y⌋ : ℝ) := by
    exact_mod_cast Int.floor_nonneg.mpr hy
  exact mul_le_mul (Int.floor_le x) (Int.floor_le y) hy' hx

theorem nat_add_div_le_add_div_add_one (a b c : ℕ) : (a + b) / c ≤ a / c + b / c + 1 := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  · have h1 := Nat.div_add_mod a c
    have h2 := Nat.div_add_mod b c
    have h3 := Nat.mod_lt a hc
    have h4 := Nat.mod_lt b hc
    have h : (a + b) / c < a / c + b / c + 1 + 1 := by
      rw [Nat.div_lt_iff_lt_mul hc]
      nlinarith
    exact Nat.le_of_lt_succ h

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

theorem lcm_le_mul_nat (a b : ℕ) : Nat.lcm a b ≤ a * b := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha; simp
  · rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb; simp
    · have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
      have h := Nat.le_mul_of_pos_left (Nat.lcm a b) hg
      rw [Nat.gcd_mul_lcm] at h
      exact h

theorem two_mul_factorial_le_factorial_succ (n : ℕ) (hn : 1 ≤ n) : 2 * n.factorial ≤ (n + 1).factorial := by
  rw [Nat.factorial_succ]
  exact Nat.mul_le_mul_right _ (by omega)

theorem succ_sq_le_two_mul_sq (n : ℕ) (hn : 3 ≤ n) : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by
  have h : 3 * n ≤ n * n := Nat.mul_le_mul_right n hn
  nlinarith [h, hn]

theorem one_sub_two_mul_le_inv_one_add_sq (x : ℝ) (hx : 0 ≤ x) : 1 - 2 * x ≤ 1 / (1 + x) ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg x, mul_nonneg hx (sq_nonneg x)]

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

theorem two_lt_exp_one_lt_three : 2 < Real.exp 1 ∧ Real.exp 1 < 3 := by
  constructor
  · have h := Real.exp_one_gt_d9
    linarith
  · have h := Real.exp_one_lt_d9
    linarith

theorem sin_pow_four_add_cos_pow_four_le_one (x : ℝ) : Real.sin x ^ 4 + Real.cos x ^ 4 ≤ 1 := by
  have h := Real.sin_sq_add_cos_sq x
  have h2 : (Real.sin x ^ 2 + Real.cos x ^ 2) ^ 2 = 1 := by
    rw [h]; norm_num
  nlinarith [sq_nonneg (Real.sin x * Real.cos x)]

theorem pow_two_mul_pow_three_add_le_pow_five (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b ^ 3 + a ^ 3 * b ^ 2 ≤ a ^ 5 + b ^ 5 := by
  have h : 0 ≤ (a-b)^2 * ((a+b)*(a^2+a*b+b^2)) := by positivity
  nlinarith [h]

theorem eight_le_prod_one_add_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 8 ≤ (1 + a / b) * (1 + b / c) * (1 + c / a) := by
  have h : (1 + a / b) * (1 + b / c) * (1 + c / a) = (b+a)*(c+b)*(a+c)/(a*b*c) := by
    field_simp <;> ring
  rw [h, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg ha.le (sq_nonneg (b-c)), mul_nonneg hb.le (sq_nonneg (c-a)), mul_nonneg hc.le (sq_nonneg (a-b))]

theorem four_div_sq_le_inv_mul (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 / (a + b) ^ 2 ≤ 1 / (a * b) := by
  have h1 : 0 < (a + b) ^ 2 := by positivity
  have h2 : 0 < a * b := by positivity
  first
    | (rw [div_le_div_iff₀ h1 h2]; nlinarith [sq_nonneg (a - b)])
    | (rw [div_le_div_iff h1 h2]; nlinarith [sq_nonneg (a - b)])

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

theorem abs_lt_sqrt_sq_add_one (x : ℝ) : |x| < Real.sqrt (x ^ 2 + 1) := by
  apply Real.lt_sqrt_of_sq_lt
  rw [sq_abs]
  linarith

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

theorem exp_mul_one_sub_le_one (x : ℝ) : Real.exp x * (1 - x) ≤ 1 := by
  have h : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith
  have h2 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]; simp
  calc Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos x).le
    _ = 1 := h2

theorem log_one_sub_le_neg (x : ℝ) (hx : x < 1) : Real.log (1 - x) ≤ -x := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 - x by linarith)
  linarith

theorem sub_one_le_mul_log (x : ℝ) (hx : 0 < x) : x - 1 ≤ x * Real.log x := by
  have h : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  have h2 := mul_le_mul_of_nonneg_left h hx.le
  have h3 : x * (x⁻¹ - 1) = 1 - x := by
    rw [mul_sub, mul_inv_cancel₀ hx.ne']
    ring
  rw [h3] at h2
  linarith

theorem sq_div_two_le_exp (x : ℝ) (hx : 0 ≤ x) : x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.quadratic_le_exp_of_nonneg hx
  linarith

theorem one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h := Real.exp_one_lt_d9
  exact lt_trans h (by norm_num)

end Inequalities
