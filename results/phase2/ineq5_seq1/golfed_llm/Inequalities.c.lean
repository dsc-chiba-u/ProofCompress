import Mathlib

namespace Inequalities

theorem pow_three_le_sq_le_self (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ^ 3 ≤ x ^ 2 ∧ x ^ 2 ≤ x := ⟨by nlinarith [mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1)], by nlinarith⟩

theorem fib_succ_mul_fib_succ_le_fib_add_succ (m n : ℕ) : Nat.fib (m + 1) * Nat.fib (n + 1) ≤ Nat.fib (m + n + 1) := Nat.fib_add m n ▸ Nat.le_add_left _ _

theorem sq_le_abs_of_abs_le_one (x : ℝ) (h : |x| ≤ 1) : x ^ 2 ≤ |x| := by nlinarith [abs_nonneg x, sq_abs x]

theorem sqrt_one_add_sq_le (x : ℝ) : Real.sqrt (1 + x ^ 2) ≤ 1 + |x| := by rw [Real.sqrt_le_iff]; constructor <;> nlinarith [sq_abs x, abs_nonneg x]

theorem sq_add_sq_le_sq_add_of_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by nlinarith

theorem nine_mul_prod_le_sum_mul_sum_sq (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 9 * (a * b * c) ≤ (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a), ha, hb, hc]

theorem convex_comb_sq_le (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t * a + (1 - t) * b) ^ 2 ≤ t * a ^ 2 + (1 - t) * b ^ 2 := by
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), sq_nonneg (a - b)]

theorem pow_add_pow_rearr (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (p q : ℕ) :
    x ^ p * y ^ q + y ^ p * x ^ q ≤ x ^ (q + p) + y ^ (q + p) := by
  rw [pow_add, pow_add]
  rcases le_total x y with h | h <;>
  nlinarith [mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ (by assumption) h p)) (sub_nonneg.2 (pow_le_pow_left₀ (by assumption) h q))]

theorem pow_five_add_pow_five_ge (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b ^ 3 + a ^ 3 * b ^ 2 ≤ a ^ 5 + b ^ 5 := by
  have h := pow_add_pow_rearr a b ha hb 2 3
  norm_num at h
  linarith

theorem one_sub_sum_le_prod_one_sub (n : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) : 1 - ∑ i ∈ Finset.range n, x i ≤ ∏ i ∈ Finset.range n, (1 - x i) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hS : 0 ≤ ∑ i ∈ Finset.range k, x i := Finset.sum_nonneg (fun i _ => (hx i).1)
    obtain ⟨h0, h1⟩ := hx k
    nlinarith [mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr h1), mul_nonneg hS h0]

theorem two_le_exp_add_exp_neg (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]

theorem div_sq_add_add_one_le_third (x : ℝ) : x / (x ^ 2 + x + 1) ≤ 1 / 3 := by
  rw [div_le_iff₀ (by nlinarith [sq_nonneg (x + 1/2)])]
  nlinarith [sq_nonneg (x - 1)]

theorem div_one_add_le_log_one_add (x : ℝ) (hx : -1 < x) : x / (1 + x) ≤ Real.log (1 + x) := by
  have h : 0 < 1 + x := by linarith
  convert Real.one_sub_inv_le_log_of_pos h using 1
  field_simp <;> ring

theorem fib_succ_le_two_pow (n : ℕ) : Nat.fib (n + 1) ≤ 2 ^ n := by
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

lemma abs_sin_le_of_nonneg_aux (x : ℝ) (hx : 0 ≤ x) : |Real.sin x| ≤ x := Real.abs_sin_le_abs.trans_eq (abs_of_nonneg hx)

theorem abs_sin_le_abs (x : ℝ) : |Real.sin x| ≤ |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; exact abs_sin_le_of_nonneg_aux x h
  · simpa [abs_of_nonpos h] using abs_sin_le_of_nonneg_aux (-x) (by linarith)

lemma add_pow_succ_aux_key (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    x * y ^ (k + 1) + y * x ^ (k + 1) ≤ x ^ (k + 2) + y ^ (k + 2) := by
  have h := pow_add_pow_rearr x y hx hy 1 (k + 1)
  rw [pow_one, pow_one] at h
  exact h

theorem add_pow_succ_le_two_pow_mul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) : (x + y) ^ (n + 1) ≤ 2 ^ n * (x ^ (n + 1) + y ^ (n + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have key := add_pow_succ_aux_key x y hx hy k
    linear_combination mul_le_mul_of_nonneg_left ih (add_nonneg hx hy) + mul_le_mul_of_nonneg_left key (by positivity : (0:ℝ) ≤ 2 ^ k)

theorem mean_log_le_log_arith_mean (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : (Real.log a + Real.log b) / 2 ≤ Real.log ((a + b) / 2) := by
  have h2 := Real.log_le_log (mul_pos ha hb) (show a * b ≤ ((a + b) / 2) ^ 2 by nlinarith [sq_nonneg (a - b)])
  rw [Real.log_mul ha.ne' hb.ne', Real.log_pow] at h2
  push_cast at h2
  linarith

theorem exp_le_inv_one_sub (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (by linarith)]
  have h2 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le]

theorem two_mul_sub_one_le_sq (x : ℝ) : 2 * x - 1 ≤ x ^ 2 := by
  nlinarith [sq_nonneg (x - 1)]

theorem abs_mul_le_half_sq_add_sq (a b : ℝ) : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
  rw [abs_mul, ← sq_abs a, ← sq_abs b]
  linarith [two_mul_le_add_sq |a| |b|]

theorem choose_mul_factorial_le_pow (n k : ℕ) : Nat.choose n k * Nat.factorial k ≤ n ^ k := by rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; apply Nat.descFactorial_le_pow

theorem two_pow_le_choose_two_mul (n : ℕ) : 2 ^ n ≤ Nat.choose (2 * n) n := by
  rw [← Nat.centralBinom_eq_two_mul_choose]
  induction n with
  | zero => simp
  | succ k ih =>
    have h := Nat.succ_mul_centralBinom_succ k
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_left (k+1) ih, Nat.zero_le (k * Nat.centralBinom k), Nat.zero_le k]

theorem nat_sq_le_two_pow (n : ℕ) (h : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith [ih, hn]

lemma four_mul_sum_cubes_aux (m : ℕ) : 4 * ∑ i ∈ Finset.range (m + 1), i ^ 3 = m ^ 2 * (m + 1) ^ 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem four_mul_sum_cubes_le_pow_four (n : ℕ) : 4 * ∑ i ∈ Finset.range n, i ^ 3 ≤ n ^ 4 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [four_mul_sum_cubes_aux m]
    nlinarith [Nat.mul_le_mul_right ((m+1)^2) (Nat.pow_le_pow_left m.le_succ 2)]

theorem max_add_le_max_add_max (a b c d : ℝ) : max (a + c) (b + d) ≤ max a b + max c d := max_add_add_le_max_add_max

theorem two_mul_cross_le_sum_sq (x y z : ℝ) : 2 * (x * y + y * z - z * x) ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
  nlinarith [sq_nonneg (x - y + z)]

theorem sum_sq_le_sq_sum_of_nonneg (n : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) : ∑ i ∈ Finset.range n, (x i) ^ 2 ≤ (∑ i ∈ Finset.range n, x i) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hx i

lemma two_mul_sub_le_sq_div_aux (x y : ℝ) (hy : 0 < y) : 2 * x - y ≤ x ^ 2 / y := by
  rw [le_div_iff₀ hy]
  nlinarith [sq_nonneg (x - y)]

theorem sum_le_cyclic_sq_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a + b + c ≤ a ^ 2 / b + b ^ 2 / c + c ^ 2 / a := by
  linarith [two_mul_sub_le_sq_div_aux a b hb, two_mul_sub_le_sq_div_aux b c hc, two_mul_sub_le_sq_div_aux c a ha]

theorem three_halves_pow_le_fib (n : ℕ) : ((3 : ℝ) / 2) ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  have key : ∀ n : ℕ, ((3 : ℝ) / 2) ^ n ≤ (Nat.fib (n + 2) : ℝ) ∧ ((3 : ℝ) / 2) ^ (n + 1) ≤ (Nat.fib (n + 3) : ℝ) := by
    intro n
    induction n with
    | zero => norm_num [show Nat.fib 2 = 1 by decide, show Nat.fib 3 = 2 by decide]
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨h2, ?_⟩
      rw [show Nat.fib (k + 1 + 3) = Nat.fib (k + 2) + Nat.fib (k + 3) from Nat.fib_add_two]
      push_cast
      simp only [pow_succ] at *
      linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 3 / 2) k]
  exact (key n).1

theorem cyclic_div_add_lt_two (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a / (a + b) + b / (b + c) + c / (c + a) < 2 := by
  rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity), div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos (mul_pos ha hb) hc, mul_pos (mul_pos ha ha) hc, mul_pos (mul_pos ha hb) hb, mul_pos (mul_pos hb hc) hc]

theorem exists_two_pow_gt (x : ℝ) : ∃ n : ℕ, x < (2 : ℝ) ^ n := pow_unbounded_of_one_lt x one_lt_two

theorem mediant_between_div (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) (h : a / b ≤ c / d) : a / b ≤ (a + c) / (b + d) ∧ (a + c) / (b + d) ≤ c / d := by
  rw [div_le_div_iff₀ hb hd] at h
  constructor <;> rw [div_le_div_iff₀ (by linarith) (by linarith)] <;> nlinarith

theorem six_le_sum_div_add (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 6 ≤ (a + b) / c + (b + c) / a + (c + a) / b := by
  linarith [show (a + b) / c + (b + c) / a + (c + a) / b - 6
      = (c * (a - b) ^ 2 + a * (b - c) ^ 2 + b * (c - a) ^ 2) / (a * b * c) by
    field_simp <;> ring,
    show 0 ≤ (c * (a - b) ^ 2 + a * (b - c) ^ 2 + b * (c - a) ^ 2) / (a * b * c) by
    positivity]

end Inequalities
