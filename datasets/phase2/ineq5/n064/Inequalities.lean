import Mathlib

namespace Inequalities

theorem two_mul_mul_le_sq_add_sq (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem sum_range_cast_le_sq_div_two (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [ih]

theorem three_mul_sum_sq_le_cube (n : ℕ) : 3 * ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih, Nat.zero_le k]

theorem sq_mul_add_mul_sq_le_cube_add_cube (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b + a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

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

theorem am_gm_three_vars (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : a * b * c ≤ ((a + b + c) / 3) ^ 3 := by
  nlinarith [mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (c - a)), mul_nonneg hc (sq_nonneg (a - b)), mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (add_nonneg (add_nonneg (sq_nonneg (a - b)) (sq_nonneg (b - c))) (sq_nonneg (c - a)))]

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

theorem min_le_avg_and_avg_le_max (a b : ℝ) : min a b ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ max a b := by
  constructor
  · have h1 : min a b ≤ a := min_le_left a b
    have h2 : min a b ≤ b := min_le_right a b
    linarith
  · have h1 : a ≤ max a b := le_max_left a b
    have h2 : b ≤ max a b := le_max_right a b
    linarith

theorem sum_mul_sum_sq_le_three_mul_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) ≤ 3 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a-b)), mul_nonneg (add_nonneg hb hc) (sq_nonneg (b-c)), mul_nonneg (add_nonneg ha hc) (sq_nonneg (a-c))]

theorem one_sub_le_inv_one_add (x : ℝ) (hx : 0 ≤ x) : 1 - x ≤ 1 / (1 + x) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg x]

theorem harmonic_le_arith_two (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 * a * b / (a + b) ≤ (a + b) / 2 := by
  have hab : 0 < a + b := by linarith
  rw [div_le_iff₀ hab]
  nlinarith [sq_nonneg (a - b)]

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

theorem nat_choose_le_two_pow (n k : ℕ) : Nat.choose n k ≤ 2 ^ n := by
  by_cases hk : k ≤ n
  · have h : n.choose k ≤ ∑ i ∈ Finset.range (n+1), n.choose i :=
      Finset.single_le_sum (f := fun i => n.choose i) (s := Finset.range (n+1))
        (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : k < n + 1))
    exact le_trans h (le_of_eq (Nat.sum_range_choose n))
  · have : n < k := by omega
    rw [Nat.choose_eq_zero_of_lt this]
    exact Nat.zero_le _

theorem sum_two_pow_lt_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have := h n
  omega

theorem nat_two_mul_add_one_le_sq (n : ℕ) (h : 3 ≤ n) : 2 * n + 1 ≤ n ^ 2 := by
  have h2 : 3 * n ≤ n * n := Nat.mul_le_mul_right n h
  nlinarith [h2, sq n]

theorem three_mul_prod_sum_le_sq_pairs (a b c : ℝ) : 3 * (a * b * c * (a + b + c)) ≤ (a * b + b * c + c * a) ^ 2 := by
  nlinarith [sq_nonneg (a*b - b*c), sq_nonneg (b*c - c*a), sq_nonneg (c*a - a*b)]

theorem sq_add_sq_le_sq_add_of_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by
  nlinarith [mul_nonneg ha hb]

theorem sq_mul_sq_le_half_fourth_add (a b : ℝ) : a ^ 2 * b ^ 2 ≤ (a ^ 4 + b ^ 4) / 2 := by
  nlinarith [sq_nonneg (a^2 - b^2)]

theorem mul_div_add_le_quarter_add (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a * b / (a + b) ≤ (a + b) / 4 := by
  have h : 0 < a + b := by linarith
  rw [div_le_iff₀ h]
  nlinarith [sq_nonneg (a - b)]

theorem arith_mean_three_le_sqrt_quadratic (a b c : ℝ) : (a + b + c) / 3 ≤ Real.sqrt ((a ^ 2 + b ^ 2 + c ^ 2) / 3) := by
  have h : ((a + b + c) / 3) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) / 3 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt h)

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

theorem exp_one_bounds : 2 < Real.exp 1 ∧ Real.exp 1 < 3 := by
  constructor
  · have h := Real.exp_one_gt_d9
    norm_num at h
    linarith
  · have h := Real.exp_one_lt_d9
    norm_num at h
    linarith

theorem three_pow_le_factorial (n : ℕ) (h : 7 ≤ n) : 3 ^ n ≤ Nat.factorial n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    calc 3 ^ (n+1) = 3 * 3 ^ n := pow_succ' 3 n
      _ ≤ (n+1) * Nat.factorial n := Nat.mul_le_mul (by omega) ih
      _ = Nat.factorial (n+1) := (Nat.factorial_succ n).symm

theorem choose_mul_factorial_le_pow (n k : ℕ) : Nat.choose n k * Nat.factorial k ≤ n ^ k := by
  have h := Nat.descFactorial_le_pow n k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  rw [mul_comm]
  exact h

theorem inv_succ_sq_le_inv_sub_inv_succ (n : ℕ) (hn : 1 ≤ n) : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
  have hx : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hx0 : (n:ℝ) ≠ 0 := by positivity
  have hx1 : (n:ℝ) + 1 ≠ 0 := by positivity
  have h : 1 / (n:ℝ) - 1 / ((n:ℝ) + 1) = 1 / ((n:ℝ) * ((n:ℝ) + 1)) := by
    field_simp <;> ring
  rw [h]
  apply one_div_le_one_div_of_le
  · positivity
  · nlinarith

theorem sum_sq_le_sq_sum_of_nonneg (n : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) : ∑ i ∈ Finset.range n, (x i) ^ 2 ≤ (∑ i ∈ Finset.range n, x i) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hS : 0 ≤ ∑ i ∈ Finset.range k, x i := Finset.sum_nonneg (fun i _ => hx i)
    have := hx k
    nlinarith [mul_nonneg hS this]

theorem abs_sub_abs_le_abs_add_self (a b : ℝ) : |a| - |b| ≤ |a + b| := by
  rcases abs_cases a with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
  rcases abs_cases b with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
  rcases abs_cases (a + b) with ⟨hab, _⟩ | ⟨hab, _⟩ <;>
  linarith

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

theorem sqrt_add_three_le (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : Real.sqrt (a + b + c) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c := by
  rw [Real.sqrt_le_iff]
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  have h3 := Real.sq_sqrt hc
  have s1 := Real.sqrt_nonneg a
  have s2 := Real.sqrt_nonneg b
  have s3 := Real.sqrt_nonneg c
  constructor
  · positivity
  · nlinarith [mul_nonneg s1 s2, mul_nonneg s2 s3, mul_nonneg s1 s3]

theorem two_mul_cross_le_sum_sq (x y z : ℝ) : 2 * (x * y + y * z - z * x) ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
  nlinarith [sq_nonneg (x - y + z)]

theorem fib_succ_mul_fib_succ_le_fib_add_succ (m n : ℕ) : Nat.fib (m + 1) * Nat.fib (n + 1) ≤ Nat.fib (m + n + 1) := by
  rw [Nat.fib_add]
  exact Nat.le_add_left _ _

theorem nat_two_mul_le_sq (n : ℕ) (h : 2 ≤ n) : 2 * n ≤ n ^ 2 := by
  nlinarith [h, Nat.zero_le n]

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

theorem prod_le_one_twenty_seventh_of_sum_eq_one (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) : a * b * c ≤ 1 / 27 := by
  have hc' : c = 1 - a - b := by linarith
  subst hc'
  nlinarith [mul_nonneg ha (sq_nonneg (b - (1 - a - b))), mul_nonneg hb (sq_nonneg (a - (1 - a - b))), mul_nonneg hc (sq_nonneg (a - b)), sq_nonneg (a - b), sq_nonneg (a - (1 - a - b)), sq_nonneg (b - (1 - a - b))]

theorem three_quarter_sq_le_sq_add_mul_add_sq (x y : ℝ) : 3 / 4 * (x + y) ^ 2 ≤ x ^ 2 + x * y + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

theorem nine_mul_prod_le_sum_mul_sum_sq (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 9 * (a * b * c) ≤ (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (a - b)),
    mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (b - c)),
    mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (c - a)),
    mul_nonneg ha (sq_nonneg (b - c)),
    mul_nonneg hb (sq_nonneg (a - c)),
    mul_nonneg hc (sq_nonneg (a - b))]

theorem nat_sq_sum_three_le (a b c : ℕ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  have h : ((a:ℤ) + b + c) ^ 2 ≤ 3 * ((a:ℤ) ^ 2 + (b:ℤ) ^ 2 + (c:ℤ) ^ 2) := by
    nlinarith [sq_nonneg ((a:ℤ) - b), sq_nonneg ((b:ℤ) - c), sq_nonneg ((c:ℤ) - a)]
  exact_mod_cast h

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

theorem two_mul_exp_half_add_le (x y : ℝ) : 2 * Real.exp ((x + y) / 2) ≤ Real.exp x + Real.exp y := by
  have h1 : Real.exp ((x + y) / 2) = Real.exp (x / 2) * Real.exp (y / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp y = Real.exp (y / 2) * Real.exp (y / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2, h3]
  nlinarith [sq_nonneg (Real.exp (x / 2) - Real.exp (y / 2))]

theorem mean_log_le_log_arith_mean (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : (Real.log a + Real.log b) / 2 ≤ Real.log ((a + b) / 2) := by
  have h1 : a*b ≤ ((a+b)/2)^2 := by nlinarith [sq_nonneg (a-b)]
  have h2 : Real.log (a*b) ≤ Real.log (((a+b)/2)^2) := Real.log_le_log (mul_pos ha hb) h1
  rw [Real.log_mul ha.ne' hb.ne', Real.log_pow] at h2
  push_cast at h2
  linarith

theorem sum_inv_succ_le_one_add_log (n : ℕ) (hn : 1 ≤ n) : ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_range_succ]
    have hpos : (0:ℝ) < n := Nat.cast_pos.mpr hn
    have h := Real.one_sub_inv_le_log_of_pos (x := (((n:ℝ)+1)/n)) (by positivity)
    have hl : Real.log (((n:ℝ)+1)/n) = Real.log ((n:ℝ)+1) - Real.log n :=
      Real.log_div (by positivity) (ne_of_gt hpos)
    have h2 : 1 - ((((n:ℝ)+1)/n))⁻¹ = 1/((n:ℝ)+1) := by
      rw [inv_div]
      field_simp <;> ring
    push_cast
    linarith

theorem four_le_add_four_div (x : ℝ) (hx : 0 < x) : 4 ≤ x + 4 / x := by
  have h : 4 - x ≤ 4 / x := by
    rw [le_div_iff₀ hx]
    nlinarith [sq_nonneg (x-2)]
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

theorem abs_pow_sub_pow_le_mul_abs_sub (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (n : ℕ) : |a ^ n - b ^ n| ≤ (n : ℝ) * |a - b| := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : a^(k+1) - b^(k+1) = a*(a^k - b^k) + b^k*(a-b) := by ring
    rw [h]
    have h1 : |a*(a^k-b^k)| ≤ |a^k - b^k| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) ha
    have h2 : |b^k*(a-b)| ≤ |a-b| := by
      rw [abs_mul, abs_pow]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hb)
    have e1 := le_abs_self (a*(a^k-b^k))
    have e2 := neg_abs_le (a*(a^k-b^k))
    have e3 := le_abs_self (b^k*(a-b))
    have e4 := neg_abs_le (b^k*(a-b))
    rw [abs_le]
    push_cast
    constructor <;> nlinarith

theorem schur_product_form (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b - c) * (b + c - a) * (c + a - b) ≤ a * b * c := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;> rcases le_total a c with h3 | h3 <;>
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3),
    mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3),
    sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c),
    mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg ha hc,
    sub_nonneg.2 h1, sub_nonneg.2 h2, sub_nonneg.2 h3]

theorem max_add_le_max_add_max (a b c d : ℝ) : max (a + c) (b + d) ≤ max a b + max c d := by
  apply max_le
  · exact add_le_add (le_max_left a b) (le_max_left c d)
  · exact add_le_add (le_max_right a b) (le_max_right c d)

theorem add_div_add_le_max_div (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) : (a + c) / (b + d) ≤ max (a / b) (c / d) := by
  have h1 : a / b ≤ max (a / b) (c / d) := le_max_left _ _
  have h2 : c / d ≤ max (a / b) (c / d) := le_max_right _ _
  rw [div_le_iff₀ hb] at h1
  rw [div_le_iff₀ hd] at h2
  rw [div_le_iff₀ (add_pos hb hd)]
  nlinarith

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
