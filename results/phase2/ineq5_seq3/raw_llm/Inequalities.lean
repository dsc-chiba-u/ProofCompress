import Mathlib

namespace Inequalities

theorem exp_le_inv_one_sub (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have h : 0 < 1 - x := by linarith
  rw [le_div_iff₀ h]
  have h1 := Real.add_one_le_exp (-x)
  have h2 : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos x
  nlinarith [mul_le_mul_of_nonneg_right h1 hpos.le]

theorem sum_sq_le_sq_sum_of_nonneg (n : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) : ∑ i ∈ Finset.range n, (x i) ^ 2 ≤ (∑ i ∈ Finset.range n, x i) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hS : 0 ≤ ∑ i ∈ Finset.range n, x i := Finset.sum_nonneg (fun i _ => hx i)
    have h := hx n
    nlinarith [mul_nonneg hS h]

theorem two_mul_mul_sub_sq_le_sq (a b : ℝ) : 2 * a * b - b ^ 2 ≤ a ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem abs_mul_le_half_sq_add_sq (a b : ℝ) : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
  rw [abs_mul]
  nlinarith [two_mul_mul_sub_sq_le_sq |a| |b|, sq_abs a, sq_abs b]

theorem six_le_sum_div_add (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 6 ≤ (a + b) / c + (b + c) / a + (c + a) / b := by
  have key : (a + b) / c + (b + c) / a + (c + a) / b - 6
      = (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) / (a * b * c) := by
    field_simp
    ring
  have h : 0 ≤ (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) / (a * b * c) := by
    positivity
  linarith

theorem exists_two_pow_gt (x : ℝ) : ∃ n : ℕ, x < (2 : ℝ) ^ n := by
  exact pow_unbounded_of_one_lt x (by norm_num)

theorem two_pow_le_choose_two_mul (n : ℕ) : 2 ^ n ≤ Nat.choose (2 * n) n := by
  have key : ∀ n : ℕ, 2 ^ n ≤ Nat.centralBinom n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h : (n + 1) * Nat.centralBinom (n + 1) = 2 * (2 * n + 1) * Nat.centralBinom n :=
        Nat.succ_mul_centralBinom_succ n
      have h2 : 2 * (2 * n + 1) * 2 ^ n ≤ 2 * (2 * n + 1) * Nat.centralBinom n :=
        Nat.mul_le_mul_left _ ih
      have h3 : (n + 1) * 2 ^ (n + 1) ≤ 2 * (2 * n + 1) * 2 ^ n := by
        rw [pow_succ]
        nlinarith [Nat.zero_le (2 ^ n), Nat.zero_le (n * 2 ^ n)]
      have h4 : (n + 1) * 2 ^ (n + 1) ≤ (n + 1) * Nat.centralBinom (n + 1) := by
        rw [h]
        exact le_trans h3 h2
      exact Nat.le_of_mul_le_mul_left h4 (by omega)
  rw [← Nat.centralBinom_eq_two_mul_choose]
  exact key n

theorem pow_succ_le_pow_unit (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) :
    x ^ (n + 1) ≤ x ^ n :=
  pow_le_pow_of_le_one h0 h1 n.le_succ

theorem pow_three_le_sq_le_self (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ^ 3 ≤ x ^ 2 ∧ x ^ 2 ≤ x := ⟨by simpa using pow_succ_le_pow_unit x h0 h1 2, by simpa using pow_succ_le_pow_unit x h0 h1 1⟩

theorem sq_add_sq_le_sq_add_of_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by
  nlinarith [mul_nonneg ha hb]

theorem div_sq_add_add_one_le_third (x : ℝ) : x / (x ^ 2 + x + 1) ≤ 1 / 3 := by
  have h : 0 < x ^ 2 + x + 1 := by nlinarith [sq_nonneg (x + 1/2)]
  rw [div_le_iff₀ h]
  nlinarith [two_mul_mul_sub_sq_le_sq x 1]

theorem pow_cross_le_general (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (m k : ℕ) :
    x ^ m * y ^ k + y ^ m * x ^ k ≤ x ^ m * x ^ k + y ^ m * y ^ k := by
  rcases le_total x y with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hx h m)) (sub_nonneg.2 (pow_le_pow_left₀ hx h k))]
  · nlinarith [mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hy h m)) (sub_nonneg.2 (pow_le_pow_left₀ hy h k))]

theorem pow_five_add_pow_five_ge (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b ^ 3 + a ^ 3 * b ^ 2 ≤ a ^ 5 + b ^ 5 := by
  have h := pow_cross_le_general a b ha hb 2 3
  ring_nf at h ⊢
  linarith

lemma aux_xy_pow_cross (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    x * y ^ (n + 1) + y * x ^ (n + 1) ≤ x * x ^ (n + 1) + y * y ^ (n + 1) := by
  simpa only [pow_one] using pow_cross_le_general x y hx hy 1 (n + 1)

theorem add_pow_succ_le_two_pow_mul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) : (x + y) ^ (n + 1) ≤ 2 ^ n * (x ^ (n + 1) + y ^ (n + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have key := aux_xy_pow_cross x y hx hy n
    calc (x + y) ^ (n + 1 + 1) = (x + y) * (x + y) ^ (n + 1) := by ring
      _ ≤ (x + y) * (2 ^ n * (x ^ (n + 1) + y ^ (n + 1))) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = 2 ^ n * ((x + y) * (x ^ (n + 1) + y ^ (n + 1))) := by ring
      _ ≤ 2 ^ n * (2 * (x * x ^ (n + 1) + y * y ^ (n + 1))) :=
          mul_le_mul_of_nonneg_left (by linarith [key]) (by positivity)
      _ = 2 ^ (n + 1) * (x ^ (n + 1 + 1) + y ^ (n + 1 + 1)) := by ring

theorem two_mul_sub_one_le_sq (x : ℝ) : 2 * x - 1 ≤ x ^ 2 := by
  nlinarith [two_mul_mul_sub_sq_le_sq x 1]

theorem four_mul_sum_cubes_le_pow_four (n : ℕ) : 4 * ∑ i ∈ Finset.range n, i ^ 3 ≤ n ^ 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h : (n + 1) ^ 4 = n ^ 4 + 4 * n ^ 3 + 6 * n ^ 2 + 4 * n + 1 := by ring
    rw [h]
    nlinarith [ih, Nat.zero_le (n ^ 2), Nat.zero_le n]

theorem cyclic_div_add_lt_two (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a / (a + b) + b / (b + c) + c / (c + a) < 2 := by
  have key : 2 - (a / (a + b) + b / (b + c) + c / (c + a))
      = (a ^ 2 * c + a * b ^ 2 + b * c ^ 2 + a * b * c) / ((a + b) * (b + c) * (c + a)) := by
    field_simp
    ring
  have h : 0 < (a ^ 2 * c + a * b ^ 2 + b * c ^ 2 + a * b * c) / ((a + b) * (b + c) * (c + a)) := by
    positivity
  linarith

theorem mean_log_le_log_arith_mean (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : (Real.log a + Real.log b) / 2 ≤ Real.log ((a + b) / 2) := by
  have h1 : a * b ≤ ((a + b) / 2) ^ 2 := by nlinarith [two_mul_mul_sub_sq_le_sq a b]
  have h2 := Real.log_le_log (mul_pos ha hb) h1
  rw [Real.log_mul ha.ne' hb.ne', Real.log_pow] at h2
  push_cast at h2
  linarith

theorem fib_succ_le_two_pow (n : ℕ) : Nat.fib (n + 1) ≤ 2 ^ n := by
  have key : ∀ n : ℕ, Nat.fib (n + 1) ≤ 2 ^ n ∧ Nat.fib (n + 2) ≤ 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp [Nat.fib_two]
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨h2, ?_⟩
      have e : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := by
        have := Nat.fib_add_two (n := n + 1)
        simpa [add_assoc, add_comm, add_left_comm] using this
      have p1 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      have p2 : 2 ^ (n + 1 + 1) = 4 * 2 ^ n := by ring
      show Nat.fib (n + 3) ≤ 2 ^ (n + 1 + 1)
      rw [e, p2]
      rw [p1] at h2
      omega
  exact (key n).1

theorem abs_sin_le_abs (x : ℝ) : |Real.sin x| ≤ |x| := by
  have key : ∀ y : ℝ, 0 ≤ y → |Real.sin y| ≤ |y| := by
    intro y hy
    rw [abs_of_nonneg hy, abs_le]
    constructor
    · by_cases h : y ≤ Real.pi
      · have := Real.sin_nonneg_of_nonneg_of_le_pi hy h
        linarith
      · have h3 := Real.pi_gt_three
        have := Real.neg_one_le_sin y
        linarith
    · exact Real.sin_le hy
  rcases le_total 0 x with h | h
  · exact key x h
  · have := key (-x) (by linarith)
    rwa [Real.sin_neg, abs_neg, abs_neg] at this

theorem three_halves_pow_le_fib (n : ℕ) : ((3 : ℝ) / 2) ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  have key : ∀ n : ℕ, ((3 : ℝ) / 2) ^ n ≤ (Nat.fib (n + 2) : ℝ) ∧
      ((3 : ℝ) / 2) ^ (n + 1) ≤ (Nat.fib (n + 3) : ℝ) := by
    intro n
    induction n with
    | zero =>
      constructor
      · norm_num [Nat.fib_two]
      · have : Nat.fib 3 = 2 := by decide
        norm_num [this]
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨h2, ?_⟩
      have e : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) :=
        Nat.fib_add_two (n := n + 2)
      have e' : (Nat.fib (n + 4) : ℝ) = (Nat.fib (n + 2) : ℝ) + (Nat.fib (n + 3) : ℝ) := by
        exact_mod_cast e
      show ((3 : ℝ) / 2) ^ (n + 1 + 1) ≤ (Nat.fib (n + 4) : ℝ)
      rw [e']
      have ht : 0 ≤ ((3 : ℝ) / 2) ^ n := by positivity
      rw [pow_succ] at h2
      rw [pow_succ, pow_succ]
      nlinarith
  exact (key n).1

theorem fib_succ_mul_fib_succ_le_fib_add_succ (m n : ℕ) : Nat.fib (m + 1) * Nat.fib (n + 1) ≤ Nat.fib (m + n + 1) := by
  rw [Nat.fib_add]
  exact Nat.le_add_left _ _

theorem two_mul_cross_le_sum_sq (x y z : ℝ) : 2 * (x * y + y * z - z * x) ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
  nlinarith [two_mul_mul_sub_sq_le_sq y (x + z)]

theorem convex_comb_sq_le (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t * a + (1 - t) * b) ^ 2 ≤ t * a ^ 2 + (1 - t) * b ^ 2 := by
  have h := mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (a - b))
  nlinarith [h]

theorem choose_mul_factorial_le_pow (n k : ℕ) : Nat.choose n k * Nat.factorial k ≤ n ^ k := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow n k

theorem one_sub_sum_le_prod_one_sub (n : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) : 1 - ∑ i ∈ Finset.range n, x i ≤ ∏ i ∈ Finset.range n, (1 - x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hS : 0 ≤ ∑ i ∈ Finset.range n, x i := Finset.sum_nonneg (fun i _ => (hx i).1)
    have h0 := (hx n).1
    have h1 := (hx n).2
    have h2 := mul_le_mul_of_nonneg_right ih (sub_nonneg.2 h1)
    nlinarith [mul_nonneg hS h0]

theorem two_le_exp_add_exp_neg (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by
  have h1 := Real.add_one_le_exp x
  have h2 := Real.add_one_le_exp (-x)
  linarith

theorem nat_sq_le_two_pow (n : ℕ) (h : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    rw [h2]
    have h3 : 4 * n ≤ n * n := Nat.mul_le_mul_right n hn
    nlinarith [h3, ih, hn]

theorem max_add_le_max_add_max (a b c d : ℝ) : max (a + c) (b + d) ≤ max a b + max c d := by
  apply max_le
  · exact add_le_add (le_max_left _ _) (le_max_left _ _)
  · exact add_le_add (le_max_right _ _) (le_max_right _ _)

theorem nine_mul_prod_le_sum_mul_sum_sq (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 9 * (a * b * c) ≤ (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (c - a)), mul_nonneg hc (sq_nonneg (a - b)), mul_nonneg ha (sq_nonneg (a - b)), mul_nonneg ha (sq_nonneg (c - a)), mul_nonneg hb (sq_nonneg (a - b)), mul_nonneg hb (sq_nonneg (b - c)), mul_nonneg hc (sq_nonneg (b - c)), mul_nonneg hc (sq_nonneg (c - a))]

lemma aux_sq_div_ge (a b : ℝ) (hb : 0 < b) : 2 * a - b ≤ a ^ 2 / b := by
  rw [le_div_iff₀ hb]
  nlinarith [two_mul_mul_sub_sq_le_sq a b]

theorem sum_le_cyclic_sq_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a + b + c ≤ a ^ 2 / b + b ^ 2 / c + c ^ 2 / a := by
  have h1 := aux_sq_div_ge a b hb
  have h2 := aux_sq_div_ge b c hc
  have h3 := aux_sq_div_ge c a ha
  linarith

theorem div_one_add_le_log_one_add (x : ℝ) (hx : -1 < x) : x / (1 + x) ≤ Real.log (1 + x) := by
  have h : 0 < 1 + x := by linarith
  have h1 := Real.one_sub_inv_le_log_of_pos h
  have e : x / (1 + x) = 1 - (1 + x)⁻¹ := by
    field_simp <;> ring
  rw [e]
  exact h1

theorem mediant_between_div (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) (h : a / b ≤ c / d) : a / b ≤ (a + c) / (b + d) ∧ (a + c) / (b + d) ≤ c / d := by
  have hbd : 0 < b + d := by linarith
  rw [div_le_div_iff₀ hb hd] at h
  constructor
  · rw [div_le_div_iff₀ hb hbd]
    nlinarith
  · rw [div_le_div_iff₀ hbd hd]
    nlinarith

theorem sq_le_abs_of_abs_le_one (x : ℝ) (h : |x| ≤ 1) : x ^ 2 ≤ |x| := by simpa using pow_succ_le_pow_unit |x| (abs_nonneg x) h 1

theorem sqrt_one_add_sq_le (x : ℝ) : Real.sqrt (1 + x ^ 2) ≤ 1 + |x| := by
  rw [Real.sqrt_le_iff]
  have h0 := abs_nonneg x
  have h1 := sq_abs x
  constructor
  · linarith
  · nlinarith

end Inequalities
