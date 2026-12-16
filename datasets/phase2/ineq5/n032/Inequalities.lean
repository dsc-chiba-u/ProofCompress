import Mathlib

namespace Inequalities

theorem convex_comb_sq_le (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t * a + (1 - t) * b) ^ 2 ≤ t * a ^ 2 + (1 - t) * b ^ 2 := by
  have h := mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (a - b))
  nlinarith [h]

theorem nat_sq_le_two_pow (n : ℕ) (h : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have e : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
    rw [e]
    have h1 : 4 * n ≤ n * n := Nat.mul_le_mul_right n hn
    nlinarith [ih, hn, h1]

theorem exp_le_inv_one_sub (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  rw [le_div_iff₀ hpos]
  have h := Real.add_one_le_exp (-x)
  have h1 : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add]; simp
  have h2 := mul_le_mul_of_nonneg_left h (Real.exp_pos x).le
  nlinarith [h1, h2]

theorem two_pow_le_choose_two_mul (n : ℕ) : 2 ^ n ≤ Nat.choose (2 * n) n := by
  have h : ∀ n, 2^n ≤ Nat.centralBinom n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have h1 : (k+1) * Nat.centralBinom (k+1) = 2*(2*k+1) * Nat.centralBinom k :=
        Nat.succ_mul_centralBinom_succ k
      have h2 : (k+1)*2^(k+1) ≤ 2*(2*k+1)*Nat.centralBinom k := by
        calc (k+1)*2^(k+1) ≤ 2*(2*k+1)*2^k := by
              rw [pow_succ]
              nlinarith [Nat.zero_le (2^k*k), pow_pos (two_pos : 0 < 2) k]
          _ ≤ 2*(2*k+1)*Nat.centralBinom k := Nat.mul_le_mul_left _ ih
      have h3 : (k+1)*2^(k+1) ≤ (k+1)*Nat.centralBinom (k+1) := by
        rw [h1]; exact h2
      exact Nat.le_of_mul_le_mul_left h3 (Nat.succ_pos k)
  have := h n
  rwa [Nat.centralBinom_eq_two_mul_choose] at this

theorem two_mul_sub_one_le_sq (x : ℝ) : 2 * x - 1 ≤ x ^ 2 := by
  nlinarith [sq_nonneg (x - 1)]

theorem abs_mul_le_half_sq_add_sq (a b : ℝ) : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (a + b)]
  · nlinarith [sq_nonneg (a - b)]

theorem div_one_add_le_log_one_add (x : ℝ) (hx : -1 < x) : x / (1 + x) ≤ Real.log (1 + x) := by
  have h : 0 < 1 + x := by linarith
  have h0 := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at h0
  have h1 : (1 + x) * (1 + x)⁻¹ = 1 := mul_inv_cancel₀ h.ne'
  have h2 : x / (1 + x) = 1 - (1 + x)⁻¹ := by
    rw [div_eq_mul_inv]
    nlinarith [h1]
  linarith

theorem four_mul_sum_cubes_le_pow_four (n : ℕ) : 4 * ∑ i ∈ Finset.range n, i ^ 3 ≤ n ^ 4 := by
  have h : ∀ m : ℕ, 4 * ∑ i ∈ Finset.range (m+1), i^3 = m^2 * (m+1)^2 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  cases n with
  | zero => simp
  | succ m =>
    rw [h m]
    have h1 : m^2 ≤ (m+1)^2 := Nat.pow_le_pow_left (Nat.le_succ m) 2
    calc m^2 * (m+1)^2 ≤ (m+1)^2 * (m+1)^2 := Nat.mul_le_mul_right _ h1
      _ = (m+1)^4 := by ring

theorem pow_three_le_sq_le_self (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ^ 3 ≤ x ^ 2 ∧ x ^ 2 ≤ x := by
  constructor
  · have h : x ^ 2 * x ≤ x ^ 2 * 1 := by
      apply mul_le_mul_of_nonneg_left h1 (sq_nonneg x)
    calc x ^ 3 = x ^ 2 * x := by ring
      _ ≤ x ^ 2 * 1 := h
      _ = x ^ 2 := by ring
  · have h : x * x ≤ x * 1 := mul_le_mul_of_nonneg_left h1 h0
    calc x ^ 2 = x * x := by ring
      _ ≤ x * 1 := h
      _ = x := by ring

theorem sq_add_sq_le_sq_add_of_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by
  nlinarith [mul_nonneg ha hb]

theorem mediant_between_div (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) (h : a / b ≤ c / d) : a / b ≤ (a + c) / (b + d) ∧ (a + c) / (b + d) ≤ c / d := by
  have h' : a * d ≤ c * b := (div_le_div_iff₀ hb hd).mp h
  have hbd : 0 < b + d := add_pos hb hd
  constructor
  · rw [div_le_div_iff₀ hb hbd]
    nlinarith
  · rw [div_le_div_iff₀ hbd hd]
    nlinarith

theorem one_sub_sum_le_prod_one_sub (n : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) : 1 - ∑ i ∈ Finset.range n, x i ≤ ∏ i ∈ Finset.range n, (1 - x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hS : 0 ≤ ∑ i ∈ Finset.range n, x i :=
      Finset.sum_nonneg (fun i _ => (hx i).1)
    have h1 := mul_le_mul_of_nonneg_right ih (sub_nonneg.2 (hx n).2)
    have h2 := mul_nonneg hS (hx n).1
    nlinarith

theorem choose_mul_factorial_le_pow (n k : ℕ) : Nat.choose n k * Nat.factorial k ≤ n ^ k := by
  have h := Nat.descFactorial_le_pow n k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  rw [mul_comm]
  exact h

theorem sum_sq_le_sq_sum_of_nonneg (n : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) : ∑ i ∈ Finset.range n, (x i) ^ 2 ≤ (∑ i ∈ Finset.range n, x i) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hS : 0 ≤ ∑ i ∈ Finset.range k, x i := Finset.sum_nonneg (fun i _ => hx i)
    have := hx k
    nlinarith [mul_nonneg hS this]

theorem two_le_exp_add_exp_neg (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by
  have h1 := Real.add_one_le_exp x
  have h2 := Real.add_one_le_exp (-x)
  linarith

theorem cyclic_div_add_lt_two (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a / (a + b) + b / (b + c) + c / (c + a) < 2 := by
  have h1 : 0 < a + b := by linarith
  have h2 : 0 < b + c := by linarith
  have h3 : 0 < c + a := by linarith
  rw [div_add_div _ _ h1.ne' h2.ne', div_add_div _ _ (mul_pos h1 h2).ne' h3.ne', div_lt_iff₀ (mul_pos (mul_pos h1 h2) h3)]
  nlinarith [mul_pos (mul_pos ha ha) hc, mul_pos (mul_pos ha hb) hb, mul_pos (mul_pos hb hc) hc, mul_pos (mul_pos ha hb) hc]

theorem two_mul_cross_le_sum_sq (x y z : ℝ) : 2 * (x * y + y * z - z * x) ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
  nlinarith [sq_nonneg (x - y + z)]

theorem fib_succ_mul_fib_succ_le_fib_add_succ (m n : ℕ) : Nat.fib (m + 1) * Nat.fib (n + 1) ≤ Nat.fib (m + n + 1) := by
  rw [Nat.fib_add]
  exact Nat.le_add_left _ _

theorem sum_le_cyclic_sq_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a + b + c ≤ a ^ 2 / b + b ^ 2 / c + c ^ 2 / a := by
  have h1 : 2*a - b ≤ a^2/b := by
    rw [le_div_iff₀ hb]; nlinarith [sq_nonneg (a-b)]
  have h2 : 2*b - c ≤ b^2/c := by
    rw [le_div_iff₀ hc]; nlinarith [sq_nonneg (b-c)]
  have h3 : 2*c - a ≤ c^2/a := by
    rw [le_div_iff₀ ha]; nlinarith [sq_nonneg (c-a)]
  linarith

theorem six_le_sum_div_add (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 6 ≤ (a + b) / c + (b + c) / a + (c + a) / b := by
  have key : (a+b)/c + (b+c)/a + (c+a)/b - 6 = (a*(b-c)^2 + b*(c-a)^2 + c*(a-b)^2)/(a*b*c) := by
    field_simp
    ring
  have h : 0 ≤ (a*(b-c)^2 + b*(c-a)^2 + c*(a-b)^2)/(a*b*c) := by positivity
  linarith

theorem nine_mul_prod_le_sum_mul_sum_sq (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 9 * (a * b * c) ≤ (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (a - b)),
    mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (b - c)),
    mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (c - a)),
    mul_nonneg ha (sq_nonneg (b - c)),
    mul_nonneg hb (sq_nonneg (a - c)),
    mul_nonneg hc (sq_nonneg (a - b))]

theorem fib_succ_le_two_pow (n : ℕ) : Nat.fib (n + 1) ≤ 2 ^ n := by
  have h : ∀ n : ℕ, Nat.fib (n + 1) ≤ 2 ^ n ∧ Nat.fib (n + 2) ≤ 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp [Nat.fib_two]
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨h2, ?_⟩
      have e : Nat.fib (k + 1 + 2) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      rw [e]
      have p1 : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
      have p2 : 2 ^ (k + 1 + 1) = 2 ^ k * 2 * 2 := by
        rw [pow_succ, pow_succ]
      omega
  exact (h n).1

theorem mean_log_le_log_arith_mean (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : (Real.log a + Real.log b) / 2 ≤ Real.log ((a + b) / 2) := by
  have h1 : a*b ≤ ((a+b)/2)^2 := by nlinarith [sq_nonneg (a-b)]
  have h2 : Real.log (a*b) ≤ Real.log (((a+b)/2)^2) := Real.log_le_log (mul_pos ha hb) h1
  rw [Real.log_mul ha.ne' hb.ne', Real.log_pow] at h2
  push_cast at h2
  linarith

theorem sq_le_abs_of_abs_le_one (x : ℝ) (h : |x| ≤ 1) : x ^ 2 ≤ |x| := by
  rw [← sq_abs x]
  nlinarith [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr h), abs_nonneg x]

theorem add_pow_succ_le_two_pow_mul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) : (x + y) ^ (n + 1) ≤ 2 ^ n * (x ^ (n + 1) + y ^ (n + 1)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have key : x * y ^ (n + 1) + y * x ^ (n + 1) ≤ x * x ^ (n + 1) + y * y ^ (n + 1) := by
      rcases le_total x y with h | h
      · have h2 := pow_le_pow_left₀ hx h (n + 1)
        nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h2)]
      · have h2 := pow_le_pow_left₀ hy h (n + 1)
        nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h2)]
    have h3 := mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) n) (sub_nonneg.2 key)
    have eq : 2 ^ (n + 1) * (x ^ (n + 1 + 1) + y ^ (n + 1 + 1)) - (x + y) * (2 ^ n * (x ^ (n + 1) + y ^ (n + 1)))
        = 2 ^ n * (x * x ^ (n + 1) + y * y ^ (n + 1) - (x * y ^ (n + 1) + y * x ^ (n + 1))) := by
      ring
    calc (x + y) ^ (n + 1 + 1) = (x + y) * (x + y) ^ (n + 1) := by ring
      _ ≤ (x + y) * (2 ^ n * (x ^ (n + 1) + y ^ (n + 1))) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ 2 ^ (n + 1) * (x ^ (n + 1 + 1) + y ^ (n + 1 + 1)) := by
          linarith [h3, eq]

theorem max_add_le_max_add_max (a b c d : ℝ) : max (a + c) (b + d) ≤ max a b + max c d := by
  apply max_le
  · exact add_le_add (le_max_left a b) (le_max_left c d)
  · exact add_le_add (le_max_right a b) (le_max_right c d)

theorem abs_sin_le_abs (x : ℝ) : |Real.sin x| ≤ |x| := by
  have h : ∀ y : ℝ, 0 ≤ y → |Real.sin y| ≤ |y| := by
    intro y hy
    rw [abs_of_nonneg hy, abs_le]
    constructor
    · by_cases hp : y ≤ Real.pi
      · have := Real.sin_nonneg_of_nonneg_of_le_pi hy hp
        linarith
      · push_neg at hp
        have := Real.neg_one_le_sin y
        have := Real.pi_gt_three
        linarith
    · exact Real.sin_le hy
  rcases le_total 0 x with hx | hx
  · exact h x hx
  · have := h (-x) (by linarith)
    rwa [Real.sin_neg, abs_neg, abs_neg] at this

theorem pow_five_add_pow_five_ge (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b ^ 3 + a ^ 3 * b ^ 2 ≤ a ^ 5 + b ^ 5 := by
  have h : a^5 + b^5 - (a^2*b^3 + a^3*b^2) = (a-b)^2*((a+b)*(a^2+a*b+b^2)) := by ring
  have h2 : 0 ≤ (a-b)^2*((a+b)*(a^2+a*b+b^2)) := by positivity
  linarith

theorem exists_two_pow_gt (x : ℝ) : ∃ n : ℕ, x < (2 : ℝ) ^ n := by
  exact pow_unbounded_of_one_lt x (by norm_num : (1 : ℝ) < 2)

theorem sqrt_one_add_sq_le (x : ℝ) : Real.sqrt (1 + x ^ 2) ≤ 1 + |x| := by
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith [abs_nonneg x, sq_abs x]

theorem div_sq_add_add_one_le_third (x : ℝ) : x / (x ^ 2 + x + 1) ≤ 1 / 3 := by
  have h : 0 < x ^ 2 + x + 1 := by nlinarith [sq_nonneg (x + 1/2)]
  rw [div_le_iff₀ h]
  nlinarith [sq_nonneg (x - 1)]

theorem three_halves_pow_le_fib (n : ℕ) : ((3 : ℝ) / 2) ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  have f2 : Nat.fib 2 = 1 := by decide
  have f3 : Nat.fib 3 = 2 := by decide
  have h : ∀ n : ℕ, ((3:ℝ)/2)^n ≤ (Nat.fib (n+2) : ℝ) ∧ ((3:ℝ)/2)^(n+1) ≤ (Nat.fib (n+3) : ℝ) := by
    intro n
    induction n with
    | zero =>
      constructor
      · norm_num [f2]
      · norm_num [f3]
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨h2, ?_⟩
      have e : (Nat.fib (k+1+3) : ℝ) = Nat.fib (k+2) + Nat.fib (k+3) := by
        rw [show k+1+3 = (k+2)+2 by ring, Nat.fib_add_two]
        push_cast
        ring
      rw [e]
      have hp : ((3:ℝ)/2)^(k+1+1) = (3/2)^k*(9/4) := by ring
      have hpos : 0 < ((3:ℝ)/2)^k := by positivity
      have hq : ((3:ℝ)/2)^(k+1) = (3/2)^k*(3/2) := by ring
      rw [hq] at h2
      rw [hp]
      nlinarith
  exact (h n).1

end Inequalities
