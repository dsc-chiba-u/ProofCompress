import Mathlib

namespace Inequalities

theorem pow_three_le_sq_le_self (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ^ 3 ≤ x ^ 2 ∧ x ^ 2 ≤ x := by
  constructor
  · nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.mpr h1)]
  · nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]

theorem fib_succ_mul_fib_succ_le_fib_add_succ (m n : ℕ) : Nat.fib (m + 1) * Nat.fib (n + 1) ≤ Nat.fib (m + n + 1) := by
  rw [Nat.fib_add]
  exact Nat.le_add_left _ _

theorem sq_le_abs_of_abs_le_one (x : ℝ) (h : |x| ≤ 1) : x ^ 2 ≤ |x| := by
  have h2 := mul_nonneg (abs_nonneg x) (sub_nonneg.mpr h)
  have h3 := sq_abs x
  nlinarith [h2, h3]

theorem sqrt_one_add_sq_le (x : ℝ) : Real.sqrt (1 + x ^ 2) ≤ 1 + |x| := by
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith [sq_abs x, abs_nonneg x]

theorem sq_add_sq_le_sq_add_of_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by
  nlinarith [mul_nonneg ha hb]

theorem nine_mul_prod_le_sum_mul_sum_sq (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 9 * (a * b * c) ≤ (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [mul_nonneg ha (sq_nonneg (b-c)), mul_nonneg hb (sq_nonneg (c-a)), mul_nonneg hc (sq_nonneg (a-b)),
    mul_nonneg ha (sq_nonneg (a-b)), mul_nonneg ha (sq_nonneg (a-c)),
    mul_nonneg hb (sq_nonneg (a-b)), mul_nonneg hb (sq_nonneg (b-c)),
    mul_nonneg hc (sq_nonneg (a-c)), mul_nonneg hc (sq_nonneg (b-c))]

theorem convex_comb_sq_le (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t * a + (1 - t) * b) ^ 2 ≤ t * a ^ 2 + (1 - t) * b ^ 2 := by
  nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg (a - b))]

theorem pow_five_add_pow_five_ge (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b ^ 3 + a ^ 3 * b ^ 2 ≤ a ^ 5 + b ^ 5 := by
  have h : a^5 + b^5 - (a^2*b^3 + a^3*b^2) = (a-b)^2*((a+b)*(a^2+a*b+b^2)) := by ring
  have h2 : 0 ≤ (a-b)^2*((a+b)*(a^2+a*b+b^2)) := by positivity
  linarith

theorem one_sub_sum_le_prod_one_sub (n : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) : 1 - ∑ i ∈ Finset.range n, x i ≤ ∏ i ∈ Finset.range n, (1 - x i) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hS : 0 ≤ ∑ i ∈ Finset.range k, x i := Finset.sum_nonneg (fun i _ => (hx i).1)
    obtain ⟨h0, h1⟩ := hx k
    nlinarith [mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr h1), mul_nonneg hS h0]

theorem two_le_exp_add_exp_neg (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by
  have h1 := Real.add_one_le_exp x
  have h2 := Real.add_one_le_exp (-x)
  linarith

theorem div_sq_add_add_one_le_third (x : ℝ) : x / (x ^ 2 + x + 1) ≤ 1 / 3 := by
  have h : 0 < x ^ 2 + x + 1 := by nlinarith [sq_nonneg (x + 1/2)]
  rw [div_le_iff₀ h]
  nlinarith [sq_nonneg (x - 1)]

theorem div_one_add_le_log_one_add (x : ℝ) (hx : -1 < x) : x / (1 + x) ≤ Real.log (1 + x) := by
  have h : 0 < 1 + x := by linarith
  have h2 := Real.one_sub_inv_le_log_of_pos h
  have e : 1 - (1 + x)⁻¹ = x / (1 + x) := by
    field_simp <;> ring
  rw [e] at h2
  exact h2

theorem fib_succ_le_two_pow (n : ℕ) : Nat.fib (n + 1) ≤ 2 ^ n := by
  have key : ∀ n : ℕ, Nat.fib (n + 1) ≤ 2 ^ n ∧ Nat.fib (n + 2) ≤ 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨h2, ?_⟩
      have e : Nat.fib (k + 1 + 2) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      have p1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      have p2 : 2 ^ (k + 1 + 1) = 4 * 2 ^ k := by rw [pow_succ, pow_succ]; ring
      rw [e, p2]
      rw [p1] at h2
      omega
  exact (key n).1

lemma abs_sin_le_of_nonneg_aux (x : ℝ) (hx : 0 ≤ x) : |Real.sin x| ≤ x := by
  rw [abs_le]
  constructor
  · by_cases h : x ≤ 1
    · have := Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [Real.pi_gt_three])
      linarith
    · have := Real.neg_one_le_sin x
      linarith
  · exact Real.sin_le hx

theorem abs_sin_le_abs (x : ℝ) : |Real.sin x| ≤ |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    exact abs_sin_le_of_nonneg_aux x h
  · have := abs_sin_le_of_nonneg_aux (-x) (by linarith)
    rw [Real.sin_neg, abs_neg] at this
    rw [abs_of_nonpos h]
    exact this

lemma add_pow_succ_aux_key (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    x * y ^ (k + 1) + y * x ^ (k + 1) ≤ x ^ (k + 2) + y ^ (k + 2) := by
  have hd : 0 ≤ (x - y) * (x ^ (k + 1) - y ^ (k + 1)) := by
    rcases le_total x y with h | h
    · have := pow_le_pow_left₀ hx h (k + 1)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have := pow_le_pow_left₀ hy h (k + 1)
      exact mul_nonneg (by linarith) (by linarith)
  have e : x ^ (k + 2) + y ^ (k + 2) - (x * y ^ (k + 1) + y * x ^ (k + 1))
      = (x - y) * (x ^ (k + 1) - y ^ (k + 1)) := by ring
  linarith

theorem add_pow_succ_le_two_pow_mul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) : (x + y) ^ (n + 1) ≤ 2 ^ n * (x ^ (n + 1) + y ^ (n + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have key := add_pow_succ_aux_key x y hx hy k
    have h2 := mul_le_mul_of_nonneg_left ih (add_nonneg hx hy)
    have e : (x + y) * (x ^ (k + 1) + y ^ (k + 1))
        = (x ^ (k + 2) + y ^ (k + 2)) + (x * y ^ (k + 1) + y * x ^ (k + 1)) := by ring
    calc (x + y) ^ (k + 1 + 1) = (x + y) * (x + y) ^ (k + 1) := by ring
      _ ≤ (x + y) * (2 ^ k * (x ^ (k + 1) + y ^ (k + 1))) := h2
      _ = 2 ^ k * ((x + y) * (x ^ (k + 1) + y ^ (k + 1))) := by ring
      _ ≤ 2 ^ k * (2 * (x ^ (k + 2) + y ^ (k + 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [e]
        linarith [key]
      _ = 2 ^ (k + 1) * (x ^ (k + 1 + 1) + y ^ (k + 1 + 1)) := by ring

theorem mean_log_le_log_arith_mean (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : (Real.log a + Real.log b) / 2 ≤ Real.log ((a + b) / 2) := by
  have h : a * b ≤ ((a + b) / 2) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hpos : 0 < a * b := mul_pos ha hb
  have h2 := Real.log_le_log hpos h
  rw [Real.log_mul ha.ne' hb.ne', Real.log_pow] at h2
  push_cast at h2
  linarith

theorem exp_le_inv_one_sub (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have h : 0 < 1 - x := by linarith
  rw [le_div_iff₀ h]
  have h1 := Real.add_one_le_exp (-x)
  have h2 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith [mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le]

theorem two_mul_sub_one_le_sq (x : ℝ) : 2 * x - 1 ≤ x ^ 2 := by
  nlinarith [sq_nonneg (x - 1)]

theorem abs_mul_le_half_sq_add_sq (a b : ℝ) : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
  rw [abs_mul]
  nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|)]

theorem choose_mul_factorial_le_pow (n k : ℕ) : Nat.choose n k * Nat.factorial k ≤ n ^ k := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow n k

theorem two_pow_le_choose_two_mul (n : ℕ) : 2 ^ n ≤ Nat.choose (2 * n) n := by
  have key : ∀ n : ℕ, 2 ^ n ≤ Nat.centralBinom n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have h := Nat.succ_mul_centralBinom_succ k
      have h2 : 2 * Nat.centralBinom k ≤ Nat.centralBinom (k + 1) := by
        by_contra hc
        push_neg at hc
        have h3 := Nat.mul_le_mul_left (k + 1) (Nat.succ_le_of_lt hc)
        nlinarith [Nat.zero_le (k * Nat.centralBinom k), h3, h]
      rw [pow_succ]
      omega
  rw [← Nat.centralBinom_eq_two_mul_choose]
  exact key n

theorem nat_sq_le_two_pow (n : ℕ) (h : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have e : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    rw [e]
    have h4 : 4 * n ≤ n * n := Nat.mul_le_mul_right n hn
    nlinarith [h4, ih, hn]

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
    calc m ^ 2 * (m + 1) ^ 2 ≤ (m + 1) ^ 2 * (m + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ m) 2)
      _ = (m + 1) ^ 4 := by ring

theorem max_add_le_max_add_max (a b c d : ℝ) : max (a + c) (b + d) ≤ max a b + max c d := by
  apply max_le
  · exact add_le_add (le_max_left _ _) (le_max_left _ _)
  · exact add_le_add (le_max_right _ _) (le_max_right _ _)

theorem two_mul_cross_le_sum_sq (x y z : ℝ) : 2 * (x * y + y * z - z * x) ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
  nlinarith [sq_nonneg (x - y + z)]

theorem sum_sq_le_sq_sum_of_nonneg (n : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) : ∑ i ∈ Finset.range n, (x i) ^ 2 ≤ (∑ i ∈ Finset.range n, x i) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hS : 0 ≤ ∑ i ∈ Finset.range k, x i := Finset.sum_nonneg (fun i _ => hx i)
    nlinarith [mul_nonneg hS (hx k), ih]

lemma two_mul_sub_le_sq_div_aux (x y : ℝ) (hy : 0 < y) : 2 * x - y ≤ x ^ 2 / y := by
  rw [le_div_iff₀ hy]
  nlinarith [sq_nonneg (x - y)]

theorem sum_le_cyclic_sq_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a + b + c ≤ a ^ 2 / b + b ^ 2 / c + c ^ 2 / a := by
  have h1 := two_mul_sub_le_sq_div_aux a b hb
  have h2 := two_mul_sub_le_sq_div_aux b c hc
  have h3 := two_mul_sub_le_sq_div_aux c a ha
  linarith

theorem three_halves_pow_le_fib (n : ℕ) : ((3 : ℝ) / 2) ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  have key : ∀ n : ℕ, ((3 : ℝ) / 2) ^ n ≤ (Nat.fib (n + 2) : ℝ) ∧ ((3 : ℝ) / 2) ^ (n + 1) ≤ (Nat.fib (n + 3) : ℝ) := by
    intro n
    induction n with
    | zero =>
      have h2 : Nat.fib 2 = 1 := by decide
      have h3 : Nat.fib 3 = 2 := by decide
      norm_num [h2, h3]
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨h2, ?_⟩
      have e : Nat.fib (k + 1 + 2 + 1) = Nat.fib (k + 2) + Nat.fib (k + 3) := by
        exact Nat.fib_add_two (n := k + 2)
      have e' : Nat.fib (k + 1 + 3) = Nat.fib (k + 2) + Nat.fib (k + 3) := e
      rw [e']
      push_cast
      have p1 : ((3 : ℝ) / 2) ^ (k + 1 + 1) = 9 / 4 * ((3 : ℝ) / 2) ^ k := by ring
      have p2 : ((3 : ℝ) / 2) ^ (k + 1) = 3 / 2 * ((3 : ℝ) / 2) ^ k := by ring
      have hx : 0 ≤ ((3 : ℝ) / 2) ^ k := by positivity
      rw [p2] at h2
      rw [p1]
      linarith
  exact (key n).1

theorem cyclic_div_add_lt_two (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a / (a + b) + b / (b + c) + c / (c + a) < 2 := by
  have hab : 0 < a + b := by linarith
  have hbc : 0 < b + c := by linarith
  have hca : 0 < c + a := by linarith
  rw [div_add_div _ _ hab.ne' hbc.ne', div_add_div _ _ (mul_pos hab hbc).ne' hca.ne', div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos (mul_pos ha hb) hc, mul_pos (mul_pos ha ha) hc, mul_pos (mul_pos ha hb) hb, mul_pos (mul_pos hb hc) hc]

theorem exists_two_pow_gt (x : ℝ) : ∃ n : ℕ, x < (2 : ℝ) ^ n := by
  exact pow_unbounded_of_one_lt x (by norm_num)

theorem mediant_between_div (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) (h : a / b ≤ c / d) : a / b ≤ (a + c) / (b + d) ∧ (a + c) / (b + d) ≤ c / d := by
  have hbd : 0 < b + d := by linarith
  have h' : a * d ≤ c * b := by
    rw [div_le_div_iff₀ hb hd] at h
    exact h
  constructor
  · rw [div_le_div_iff₀ hb hbd]
    nlinarith
  · rw [div_le_div_iff₀ hbd hd]
    nlinarith

theorem six_le_sum_div_add (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 6 ≤ (a + b) / c + (b + c) / a + (c + a) / b := by
  have h : (a + b) / c + (b + c) / a + (c + a) / b - 6
      = (c * (a - b) ^ 2 + a * (b - c) ^ 2 + b * (c - a) ^ 2) / (a * b * c) := by
    field_simp <;> ring
  have h2 : 0 ≤ (c * (a - b) ^ 2 + a * (b - c) ^ 2 + b * (c - a) ^ 2) / (a * b * c) := by
    positivity
  linarith

end Inequalities
