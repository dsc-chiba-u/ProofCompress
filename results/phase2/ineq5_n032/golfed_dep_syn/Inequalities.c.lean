import Mathlib

namespace Inequalities

theorem two_mul_le_sq_add_sq' (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

theorem convex_comb_sq_le (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t * a + (1 - t) * b) ^ 2 ≤ t * a ^ 2 + (1 - t) * b ^ 2 := by nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), two_mul_le_sq_add_sq' a b]

theorem nat_sq_le_two_pow (n : ℕ) (h : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith [Nat.mul_le_mul_right n hn]

theorem exp_le_inv_one_sub (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (by linarith)]
  have h1 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le]

theorem two_pow_le_choose_two_mul (n : ℕ) : 2 ^ n ≤ Nat.choose (2 * n) n := by
  rw [← Nat.centralBinom_eq_two_mul_choose]
  induction n with
  | zero => simp
  | succ k ih =>
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < k+1)
    rw [Nat.succ_mul_centralBinom_succ, pow_succ]
    nlinarith [Nat.mul_le_mul_left (4*k+2) ih]

theorem two_mul_sub_one_le_sq (x : ℝ) : 2 * x - 1 ≤ x ^ 2 := by
  nlinarith [two_mul_le_sq_add_sq' x 1]

theorem abs_mul_le_half_sq_add_sq (a b : ℝ) : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by rw [abs_le]; constructor <;> nlinarith [two_mul_le_sq_add_sq' a b, two_mul_le_sq_add_sq' a (-b)]

theorem div_one_add_le_log_one_add (x : ℝ) (hx : -1 < x) : x / (1 + x) ≤ Real.log (1 + x) := by
  have h : 0 < 1 + x := by linarith
  convert Real.one_sub_inv_le_log_of_pos h using 1
  field_simp [h.ne'] <;> ring

theorem four_mul_sum_cubes_le_pow_four (n : ℕ) : 4 * ∑ i ∈ Finset.range n, i ^ 3 ≤ n ^ 4 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    nlinarith [ih, Nat.zero_le (k ^ 2), Nat.zero_le k]

theorem pow_three_le_sq_le_self (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ^ 3 ≤ x ^ 2 ∧ x ^ 2 ≤ x := by
  constructor <;> nlinarith [mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1)]

theorem sq_add_sq_le_sq_add_of_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by nlinarith

theorem mediant_between_div (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) (h : a / b ≤ c / d) : a / b ≤ (a + c) / (b + d) ∧ (a + c) / (b + d) ≤ c / d := by
  constructor <;> rw [div_le_div_iff₀] <;> nlinarith [(div_le_div_iff₀ hb hd).mp h]

theorem one_sub_sum_le_prod_one_sub (n : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) : 1 - ∑ i ∈ Finset.range n, x i ≤ ∏ i ∈ Finset.range n, (1 - x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (sub_nonneg.2 (hx n).2), mul_nonneg (Finset.sum_nonneg (s := Finset.range n) fun i _ => (hx i).1) (hx n).1]

theorem choose_mul_factorial_le_pow (n k : ℕ) : Nat.choose n k * Nat.factorial k ≤ n ^ k := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow n k

theorem sum_sq_le_sq_sum_of_nonneg (n : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) : ∑ i ∈ Finset.range n, (x i) ^ 2 ≤ (∑ i ∈ Finset.range n, x i) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [Finset.sum_range_succ]
    nlinarith [mul_nonneg (Finset.sum_nonneg fun i (_ : i ∈ Finset.range k) => hx i) (hx k)]

theorem two_le_exp_add_exp_neg (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]

theorem cyclic_div_add_lt_two (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a / (a + b) + b / (b + c) + c / (c + a) < 2 := by
  rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity), div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos (mul_pos ha ha) hc, mul_pos (mul_pos ha hb) hb, mul_pos (mul_pos hb hc) hc, mul_pos (mul_pos ha hb) hc]

theorem two_mul_cross_le_sum_sq (x y z : ℝ) : 2 * (x * y + y * z - z * x) ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
  nlinarith [two_mul_le_sq_add_sq' (x + z) y]

theorem fib_succ_mul_fib_succ_le_fib_add_succ (m n : ℕ) : Nat.fib (m + 1) * Nat.fib (n + 1) ≤ Nat.fib (m + n + 1) := Nat.fib_add m n ▸ Nat.le_add_left _ _

theorem sum_le_cyclic_sq_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a + b + c ≤ a ^ 2 / b + b ^ 2 / c + c ^ 2 / a := by
  have h : ∀ x y : ℝ, 0 < y → 2*x - y ≤ x^2/y := fun x y h => by
    rw [le_div_iff₀ h]; nlinarith [two_mul_le_sq_add_sq' x y]
  linarith [h a b hb, h b c hc, h c a ha]

theorem six_le_sum_div_add (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 6 ≤ (a + b) / c + (b + c) / a + (c + a) / b := by
  rw [div_add_div _ _ hc.ne' ha.ne', div_add_div _ _ (by positivity) hb.ne', le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg ha.le (sq_nonneg (b-c)), mul_nonneg hb.le (sq_nonneg (c-a)), mul_nonneg hc.le (sq_nonneg (a-b))]

theorem nine_mul_prod_le_sum_mul_sum_sq (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 9 * (a * b * c) ≤ (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [two_mul_le_sq_add_sq' a b, two_mul_le_sq_add_sq' b c, two_mul_le_sq_add_sq' c a]

theorem fib_succ_le_two_pow (n : ℕ) : Nat.fib (n + 1) ≤ 2 ^ n := by
  have h : ∀ n, Nat.fib (n + 1) ≤ 2 ^ n ∧ Nat.fib (n + 2) ≤ 2 ^ (n + 1) := fun n => by
    induction n with
    | zero => simp [Nat.fib_two]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have e : Nat.fib (k + 1 + 2) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      have := pow_succ 2 k
      have := pow_succ 2 (k + 1)
      omega
  exact (h n).1

theorem mean_log_le_log_arith_mean (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : (Real.log a + Real.log b) / 2 ≤ Real.log ((a + b) / 2) := by
  have h2 := Real.log_le_log (mul_pos ha hb) (by nlinarith [two_mul_le_sq_add_sq' a b] : a*b ≤ ((a+b)/2)^2)
  rw [Real.log_mul ha.ne' hb.ne', Real.log_pow] at h2
  push_cast at h2
  linarith

theorem sq_le_abs_of_abs_le_one (x : ℝ) (h : |x| ≤ 1) : x ^ 2 ≤ |x| := by nlinarith [abs_nonneg x, sq_abs x]

theorem add_pow_succ_le_two_pow_mul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) : (x + y) ^ (n + 1) ≤ 2 ^ n * (x ^ (n + 1) + y ^ (n + 1)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have key : x * y ^ (n + 1) + y * x ^ (n + 1) ≤ x * x ^ (n + 1) + y * y ^ (n + 1) := by
      rcases le_total x y with h | h <;>
        nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (pow_le_pow_left₀ (by assumption) h (n + 1)))]
    have e1 : (x + y) ^ (n + 1 + 1) = (x + y) * (x + y) ^ (n + 1) := by ring
    have e2 : 2 ^ (n + 1) * (x ^ (n + 1 + 1) + y ^ (n + 1 + 1)) - (x + y) * (2 ^ n * (x ^ (n + 1) + y ^ (n + 1)))
        = 2 ^ n * (x * x ^ (n + 1) + y * y ^ (n + 1) - (x * y ^ (n + 1) + y * x ^ (n + 1))) := by
      ring
    linarith [mul_le_mul_of_nonneg_left ih (by positivity : (0:ℝ) ≤ x + y),
      mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) n) (sub_nonneg.2 key)]

theorem max_add_le_max_add_max (a b c d : ℝ) : max (a + c) (b + d) ≤ max a b + max c d := max_add_add_le_max_add_max

theorem abs_sin_le_abs (x : ℝ) : |Real.sin x| ≤ |x| := Real.abs_sin_le_abs

theorem pow_five_add_pow_five_ge (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b ^ 3 + a ^ 3 * b ^ 2 ≤ a ^ 5 + b ^ 5 := by
  nlinarith [(by positivity : 0 ≤ (a-b)^2*((a+b)*(a^2+a*b+b^2)))]

theorem exists_two_pow_gt (x : ℝ) : ∃ n : ℕ, x < (2 : ℝ) ^ n := pow_unbounded_of_one_lt x one_lt_two

theorem sqrt_one_add_sq_le (x : ℝ) : Real.sqrt (1 + x ^ 2) ≤ 1 + |x| := by
  rw [Real.sqrt_le_iff]
  constructor <;> nlinarith [abs_nonneg x, sq_abs x]

theorem div_sq_add_add_one_le_third (x : ℝ) : x / (x ^ 2 + x + 1) ≤ 1 / 3 := by
  rw [div_le_iff₀ (by nlinarith [sq_nonneg (x + 1/2)])]
  nlinarith [two_mul_le_sq_add_sq' x 1]

theorem three_halves_pow_le_fib (n : ℕ) : ((3 : ℝ) / 2) ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  have h : ∀ n : ℕ, ((3:ℝ)/2)^n ≤ Nat.fib (n+2) ∧ ((3:ℝ)/2)^(n+1) ≤ Nat.fib (n+3) := by
    intro n
    induction n with
    | zero => norm_num [show Nat.fib 2 = 1 by rfl, show Nat.fib 3 = 2 by rfl]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show Nat.fib (k+1+3) = Nat.fib (k+2) + Nat.fib (k+3) from Nat.fib_add_two,
        Nat.cast_add, pow_succ, pow_succ]
      rw [pow_succ] at ih
      nlinarith [ih.1, ih.2, pow_pos (by norm_num : (0:ℝ) < 3/2) k]
  exact (h n).1

end Inequalities
