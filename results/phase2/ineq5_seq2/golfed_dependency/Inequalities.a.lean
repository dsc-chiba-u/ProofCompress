import Mathlib

namespace Inequalities

theorem amgm_two_general : ∀ a b : ℝ, 2 * a * b ≤ a ^ 2 + b ^ 2 := two_mul_le_add_sq

lemma cyc_aux_tangent (a b : ℝ) (hb : 0 < b) : 2 * a - b ≤ a ^ 2 / b := by
  rw [le_div_iff₀ hb]
  nlinarith [amgm_two_general a b]

theorem sum_le_cyclic_sq_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a + b + c ≤ a ^ 2 / b + b ^ 2 / c + c ^ 2 / a := by
  linarith [cyc_aux_tangent a b hb, cyc_aux_tangent b c hc, cyc_aux_tangent c a ha]

theorem two_mul_sub_one_le_sq (x : ℝ) : 2 * x - 1 ≤ x ^ 2 := by
  nlinarith [amgm_two_general x 1]

theorem div_one_add_le_log_one_add (x : ℝ) (hx : -1 < x) : x / (1 + x) ≤ Real.log (1 + x) := by
  have h : 0 < 1 + x := by linarith
  have := h.ne'
  convert Real.one_sub_inv_le_log_of_pos h using 1
  field_simp <;> ring

theorem div_sq_add_add_one_le_third (x : ℝ) : x / (x ^ 2 + x + 1) ≤ 1 / 3 := by
  rw [div_le_iff₀ (by nlinarith [sq_nonneg (x + 1/2)])]
  nlinarith [sq_nonneg (x - 1)]

theorem cyclic_div_add_lt_two (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a / (a + b) + b / (b + c) + c / (c + a) < 2 := by
  rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity), div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos (mul_pos ha hb) hc, mul_pos (mul_pos ha ha) hc, mul_pos (mul_pos ha hb) hb, mul_pos (mul_pos hb hc) hc]

theorem fib_succ_mul_fib_succ_le_fib_add_succ (m n : ℕ) : Nat.fib (m + 1) * Nat.fib (n + 1) ≤ Nat.fib (m + n + 1) := by simp [Nat.fib_add]

theorem nine_mul_prod_le_sum_mul_sum_sq (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 9 * (a * b * c) ≤ (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (b-c)]

theorem sq_add_sq_le_sq_add_of_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by nlinarith

theorem pow_five_add_pow_five_ge (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b ^ 3 + a ^ 3 * b ^ 2 ≤ a ^ 5 + b ^ 5 := by
  nlinarith [mul_le_mul_of_nonneg_right (amgm_two_general a b) (add_nonneg ha hb), mul_nonneg ha hb, sq_nonneg a, sq_nonneg b]

theorem exp_le_inv_one_sub (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le, show Real.exp x * Real.exp (-x) = 1 by rw [← Real.exp_add]; simp]

theorem two_le_exp_add_exp_neg (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]

theorem choose_mul_factorial_le_pow (n k : ℕ) : Nat.choose n k * Nat.factorial k ≤ n ^ k := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  apply Nat.descFactorial_le_pow

theorem mediant_between_div (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) (h : a / b ≤ c / d) : a / b ≤ (a + c) / (b + d) ∧ (a + c) / (b + d) ≤ c / d := by
  have hbd : 0 < b + d := by linarith
  rw [div_le_div_iff₀ hb hd] at h
  constructor
  · rw [div_le_div_iff₀ hb hbd]; nlinarith
  · rw [div_le_div_iff₀ hbd hd]; nlinarith

lemma abs_sin_le_abs_aux_nonneg (x : ℝ) (h : 0 ≤ x) : |Real.sin x| ≤ |x| := Real.abs_sin_le_abs

theorem abs_sin_le_abs (x : ℝ) : |Real.sin x| ≤ |x| := by
  rcases le_total 0 x with h | h
  · exact abs_sin_le_abs_aux_nonneg x h
  · simpa using abs_sin_le_abs_aux_nonneg (-x) (by linarith)

theorem four_mul_sum_cubes_le_pow_four (n : ℕ) : 4 * ∑ i ∈ Finset.range n, i ^ 3 ≤ n ^ 4 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [sq_nonneg k, Nat.zero_le k]

theorem pow_three_le_sq_le_self (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ^ 3 ≤ x ^ 2 ∧ x ^ 2 ≤ x := by
  constructor <;> nlinarith [mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1)]

theorem nat_sq_le_two_pow (n : ℕ) (h : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith [ih, Nat.mul_le_mul_right n hn]

theorem exists_two_pow_gt (x : ℝ) : ∃ n : ℕ, x < (2 : ℝ) ^ n := pow_unbounded_of_one_lt x one_lt_two

theorem convex_comb_sq_le (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t * a + (1 - t) * b) ^ 2 ≤ t * a ^ 2 + (1 - t) * b ^ 2 := by
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), sq_nonneg (a - b)]

theorem fib_succ_le_two_pow (n : ℕ) : Nat.fib (n + 1) ≤ 2 ^ n := by
  have key : ∀ n : ℕ, Nat.fib (n + 1) ≤ 2 ^ n ∧ Nat.fib (n + 2) ≤ 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have : Nat.fib (k + 1 + 2) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      exact ⟨ih.2, by simp only [pow_succ] at *; omega⟩
  exact (key n).1

theorem two_pow_le_choose_two_mul (n : ℕ) : 2 ^ n ≤ Nat.choose (2 * n) n := by
  simp only [← Nat.centralBinom_eq_two_mul_choose]
  induction n with
  | zero => simp
  | succ k ih =>
    have := Nat.succ_mul_centralBinom_succ k
    nlinarith [pow_succ 2 k, Nat.mul_le_mul_left (2*(2*k+1)) ih, Nat.zero_le (k*2^k), Nat.succ_pos k]

theorem max_add_le_max_add_max (a b c d : ℝ) : max (a + c) (b + d) ≤ max a b + max c d := max_add_add_le_max_add_max

lemma cheb_aux_pow_succ (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (m : ℕ) :
    x * y ^ m + y * x ^ m ≤ x ^ (m + 1) + y ^ (m + 1) := by
  rw [pow_succ, pow_succ]
  rcases le_total x y with h | h
  · nlinarith [pow_le_pow_left₀ hx h m]
  · nlinarith [pow_le_pow_left₀ hy h m]

theorem ratio_le (a b r : ℕ → ℝ) (h0 : a 0 ≤ b 0) (hr : ∀ n, 0 ≤ r n)
    (ha : ∀ n, a (n + 1) ≤ a n * r n) (hb : ∀ n, b n * r n ≤ b (n + 1)) (n : ℕ) : a n ≤ b n := by
  induction n with
  | zero => exact h0
  | succ k ih => exact (ha k).trans ((mul_le_mul_of_nonneg_right ih (hr k)).trans (hb k))

theorem add_pow_succ_le_two_pow_mul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) : (x + y) ^ (n + 1) ≤ 2 ^ n * (x ^ (n + 1) + y ^ (n + 1)) := by
  refine ratio_le (fun n => (x + y) ^ (n + 1)) (fun n => 2 ^ n * (x ^ (n + 1) + y ^ (n + 1)))
    (fun _ => x + y) (by simp) (fun _ => add_nonneg hx hy) (fun n => (pow_succ (x + y) (n + 1)).le) (fun n => ?_) n
  have := mul_le_mul_of_nonneg_left (cheb_aux_pow_succ x y hx hy (n + 1)) (by positivity : (0:ℝ) ≤ 2 ^ n)
  simp only [pow_succ] at this ⊢
  nlinarith

theorem mean_log_le_log_arith_mean (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : (Real.log a + Real.log b) / 2 ≤ Real.log ((a + b) / 2) := by
  have h2 := Real.log_le_log (mul_pos ha hb) (by nlinarith [sq_nonneg (a - b)] : a * b ≤ ((a + b) / 2) ^ 2)
  rw [Real.log_mul ha.ne' hb.ne', Real.log_pow] at h2
  push_cast at h2
  linarith

theorem sqrt_one_add_sq_le (x : ℝ) : Real.sqrt (1 + x ^ 2) ≤ 1 + |x| := by
  rw [Real.sqrt_le_iff]
  constructor <;> nlinarith [sq_abs x, abs_nonneg x]

theorem six_le_sum_div_add (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 6 ≤ (a + b) / c + (b + c) / a + (c + a) / b := by
  rw [div_add_div _ _ hc.ne' ha.ne', div_add_div _ _ (by positivity) hb.ne', le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (b - c), sq_nonneg (a - c), sq_nonneg (a - b), mul_pos ha hb, mul_pos hb hc, mul_pos ha hc]

theorem sq_le_abs_of_abs_le_one (x : ℝ) (h : |x| ≤ 1) : x ^ 2 ≤ |x| := by nlinarith [abs_nonneg x, sq_abs x]

theorem two_mul_cross_le_sum_sq (x y z : ℝ) : 2 * (x * y + y * z - z * x) ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
  nlinarith [amgm_two_general (x + z) y]

theorem sum_sq_le_sq_sum_of_nonneg (n : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) : ∑ i ∈ Finset.range n, (x i) ^ 2 ≤ (∑ i ∈ Finset.range n, x i) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hx i

theorem three_halves_pow_le_fib (n : ℕ) : ((3 : ℝ) / 2) ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  refine ratio_le (fun n => ((3 : ℝ) / 2) ^ n) (fun n => (Nat.fib (n + 2) : ℝ)) (fun _ => 3 / 2)
    (by norm_num [Nat.fib_two]) (fun _ => by norm_num) (fun n => (pow_succ ((3:ℝ)/2) n).le) (fun n => ?_) n
  have h := (Nat.cast_le (α := ℝ)).2 (Nat.fib_mono n.le_succ)
  simp only [Nat.fib_add_two, Nat.cast_add]
  linarith

theorem abs_mul_le_half_sq_add_sq (a b : ℝ) : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]

theorem one_sub_sum_le_prod_one_sub (n : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) : 1 - ∑ i ∈ Finset.range n, x i ≤ ∏ i ∈ Finset.range n, (1 - x i) := by
  refine ratio_le (fun n => 1 - ∑ i ∈ Finset.range n, x i) (fun n => ∏ i ∈ Finset.range n, (1 - x i))
    (fun n => 1 - x n) (by simp) (fun n => sub_nonneg.mpr (hx n).2) (fun n => ?_)
    (fun n => (Finset.prod_range_succ (fun i => 1 - x i) n).ge) n
  simp only [Finset.sum_range_succ]
  nlinarith [mul_nonneg (Finset.sum_nonneg (s := Finset.range n) fun i _ => (hx i).1) (hx n).1]

end Inequalities
