import Mathlib

namespace Inequalities

theorem choose_le_two_pow_self (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases h : k ≤ n
  · calc n.choose k ≤ ∑ i ∈ Finset.range (n+1), n.choose i :=
          Finset.single_le_sum (f := fun i => n.choose i) (fun i _ => Nat.zero_le _)
            (Finset.mem_range.mpr (by omega))
      _ = 2 ^ n := Nat.sum_range_choose n
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

theorem sq_lt_two_pow_of_five_le (n : ℕ) (hn : 5 ≤ n) : n ^ 2 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h2 : 2 * n + 1 ≤ n ^ 2 := by nlinarith
    have h3 : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    have h4 : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
    rw [h3, h4]
    linarith

theorem fib_lt_two_pow (n : ℕ) : Nat.fib n < 2 ^ n := by
  have key : ∀ n : ℕ, Nat.fib n < 2 ^ n ∧ Nat.fib (n + 1) < 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨h2, ?_⟩
      have e : Nat.fib (n + 1 + 1) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
      have e1 : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
      have e2 : 2 ^ (n + 1 + 1) = 2 ^ (n + 1) * 2 := pow_succ 2 (n + 1)
      rw [e, e2]
      omega
  exact (key n).1

theorem abs_sub_le_max_of_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |a - b| ≤ max a b := by
  rw [abs_le]
  have h1 := le_max_left a b
  have h2 := le_max_right a b
  constructor <;> linarith

theorem succ_sq_le_two_mul_sq (n : ℕ) (hn : 3 ≤ n) : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by
  nlinarith [hn, Nat.mul_le_mul hn hn]

theorem sum_range_pow_le_pow_succ_nat (n k : ℕ) : ∑ i ∈ Finset.range n, i ^ k ≤ n ^ (k + 1) := by
  calc ∑ i ∈ Finset.range n, i ^ k ≤ ∑ i ∈ Finset.range n, n ^ k :=
        Finset.sum_le_sum (fun i hi => Nat.pow_le_pow_left (Finset.mem_range.mp hi).le k)
    _ = n * n ^ k := by simp
    _ = n ^ (k + 1) := by ring

theorem mul_exp_neg_le_exp_neg_one (x : ℝ) : x * Real.exp (-x) ≤ Real.exp (-1) := by
  have h := Real.add_one_le_exp (x - 1)
  have h2 : Real.exp (x - 1) * Real.exp (-x) = Real.exp (-1) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc x * Real.exp (-x) ≤ Real.exp (x - 1) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = Real.exp (-1) := h2

theorem mul_sin_add_mul_cos_le_sqrt (a b x : ℝ) : a * Real.sin x + b * Real.cos x ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  have hsc := Real.sin_sq_add_cos_sq x
  have e : (a * Real.sin x + b * Real.cos x) ^ 2 + (a * Real.cos x - b * Real.sin x) ^ 2
      = (a ^ 2 + b ^ 2) * (Real.sin x ^ 2 + Real.cos x ^ 2) := by ring
  rw [hsc, mul_one] at e
  have h : (a * Real.sin x + b * Real.cos x) ^ 2 ≤ a ^ 2 + b ^ 2 := by
    nlinarith [sq_nonneg (a * Real.cos x - b * Real.sin x)]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt h)

theorem sum_range_succ_le_sq_nat (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) ≤ n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

theorem min_le_avg_and_avg_le_max (a b : ℝ) : min a b ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ max a b := by
  constructor
  · have h1 := min_le_left a b
    have h2 := min_le_right a b
    linarith
  · have h1 := le_max_left a b
    have h2 := le_max_right a b
    linarith

theorem sqrt_six_bounds : 12 / 5 < Real.sqrt 6 ∧ Real.sqrt 6 < 5 / 2 := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

theorem mul_div_sq_add_sq_le_half (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a * b / (a ^ 2 + b ^ 2) ≤ 1 / 2 := by
  have hpos : 0 < a ^ 2 + b ^ 2 := by positivity
  rw [div_le_iff₀ hpos]
  nlinarith [sq_nonneg (a - b)]

theorem exp_neg_le_inv_one_add (x : ℝ) (hx : -1 < x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  rw [le_div_iff₀ (by linarith)]
  have h := Real.add_one_le_exp x
  have h2 : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add]
    simp
  calc Real.exp (-x) * (1 + x) ≤ Real.exp (-x) * Real.exp x :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ = 1 := h2

theorem abs_sqrt_sub_sqrt_le_sqrt_abs_sub (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  apply Real.abs_le_sqrt
  have hs := Real.sq_sqrt ha
  have ht := Real.sq_sqrt hb
  have s0 := Real.sqrt_nonneg a
  have t0 := Real.sqrt_nonneg b
  rcases le_total a b with hab | hab
  · have hst : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
    rw [abs_of_nonpos (by linarith)]
    nlinarith [mul_nonneg s0 (sub_nonneg.mpr hst)]
  · have hst : Real.sqrt b ≤ Real.sqrt a := Real.sqrt_le_sqrt hab
    rw [abs_of_nonneg (by linarith)]
    nlinarith [mul_nonneg t0 (sub_nonneg.mpr hst)]

theorem quarter_le_sin_pow_six_add_cos_pow_six (x : ℝ) : 1 / 4 ≤ Real.sin x ^ 6 + Real.cos x ^ 6 := by
  have h := Real.sin_sq_add_cos_sq x
  have hb : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith
  have e1 : Real.cos x ^ 6 = (Real.cos x ^ 2) ^ 3 := by ring
  rw [e1, hb]
  nlinarith [sq_nonneg (Real.sin x ^ 2 - 1 / 2)]

theorem add_mul_inv_add_inv_ge_four (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 ≤ (a + b) * (1 / a + 1 / b) := by
  have hab : 0 < a * b := mul_pos ha hb
  have e : (a + b) * (1 / a + 1 / b) = (a + b) ^ 2 / (a * b) := by
    field_simp <;> ring
  rw [e, le_div_iff₀ hab]
  nlinarith [sq_nonneg (a - b)]

theorem add_div_one_add_le_sum_div (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) / (1 + a + b) ≤ a / (1 + a) + b / (1 + b) := by
  have h1 : a / (1 + a + b) ≤ a / (1 + a) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_nonneg ha hb]
  have h2 : b / (1 + a + b) ≤ b / (1 + b) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_nonneg ha hb]
  have h3 : (a + b) / (1 + a + b) = a / (1 + a + b) + b / (1 + a + b) := add_div _ _ _
  rw [h3]
  linarith

theorem sum_inv_succ_le_card (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ≤ (n : ℝ) := by
  calc ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ≤ ∑ i ∈ Finset.range n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have h : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
        rw [div_le_one (by linarith)]
        linarith
    _ = (n : ℝ) := by simp

theorem exp_one_mul_le_exp (x : ℝ) : Real.exp 1 * x ≤ Real.exp x := by
  have h := Real.add_one_le_exp (x - 1)
  have h2 : Real.exp 1 * Real.exp (x - 1) = Real.exp x := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc Real.exp 1 * x ≤ Real.exp 1 * Real.exp (x - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ = Real.exp x := h2

theorem sum_range_sq_le_cube_nat (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 2 ≤ n ^ 3 := by
  have h := sum_range_pow_le_pow_succ_nat n 2
  simpa using h

theorem abs_chebyshev_three_le_one (x : ℝ) (hx : |x| ≤ 1) : |4 * x ^ 3 - 3 * x| ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ x + 1) (sq_nonneg (2 * x - 1))]
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - x) (sq_nonneg (2 * x + 1))]

theorem eight_le_prod_one_add_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 8 ≤ (1 + a / b) * (1 + b / c) * (1 + c / a) := by
  have habc : 0 < a * b * c := by positivity
  have e : (1 + a / b) * (1 + b / c) * (1 + c / a) = (a + b) * (b + c) * (c + a) / (a * b * c) := by
    field_simp <;> ring
  rw [e, le_div_iff₀ habc]
  nlinarith [mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (c - a)), mul_nonneg hc.le (sq_nonneg (a - b))]

theorem abs_mul_sub_mul_le (x y a b : ℝ) : |x * y - a * b| ≤ |x| * |y - b| + |b| * |x - a| := by
  have e : x * y - a * b = x * (y - b) + b * (x - a) := by ring
  rw [e]
  calc |x * (y - b) + b * (x - a)| ≤ |x * (y - b)| + |b * (x - a)| := abs_add_le _ _
    _ = |x| * |y - b| + |b| * |x - a| := by rw [abs_mul, abs_mul]

theorem two_pow_le_central_binom (n : ℕ) : 2 ^ n ≤ Nat.choose (2 * n) n := by
  rw [← Nat.centralBinom_eq_two_mul_choose]
  induction n with
  | zero => simp [Nat.centralBinom]
  | succ n ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    have h2 : (n + 1) * (2 * Nat.centralBinom n) ≤ (n + 1) * Nat.centralBinom (n + 1) := by
      rw [h]
      nlinarith [Nat.zero_le (n * Nat.centralBinom n), Nat.zero_le (Nat.centralBinom n)]
    have h3 := Nat.le_of_mul_le_mul_left h2 (Nat.succ_pos n)
    rw [pow_succ]
    omega

theorem two_mul_sum_range_le_sq_nat (n : ℕ) : 2 * ∑ i ∈ Finset.range n, i ≤ n ^ 2 := by
  have h := Finset.sum_range_id_mul_two n
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel] at h
    nlinarith [h]

theorem sq_div_two_le_sum_range_succ (n : ℕ) : (n : ℝ) ^ 2 / 2 ≤ ∑ i ∈ Finset.range n, ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [ih]

theorem two_mul_sub_le_sq_div (a b : ℝ) (hb : 0 < b) : 2 * a - b ≤ a ^ 2 / b := by
  rw [le_div_iff₀ hb]
  nlinarith [sq_nonneg (a - b)]

theorem pairwise_sum_le_third_of_sum_one (a b c : ℝ) (h : a + b + c = 1) : a * b + b * c + c * a ≤ 1 / 3 := by
  have hsq : (a + b + c) ^ 2 = 1 := by rw [h]; norm_num
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a), hsq]

theorem two_mul_factorial_le_factorial_succ (n : ℕ) (hn : 1 ≤ n) : 2 * n.factorial ≤ (n + 1).factorial := by
  rw [Nat.factorial_succ]
  exact Nat.mul_le_mul (by omega) le_rfl

theorem two_pow_pred_le_factorial (n : ℕ) (hn : 1 ≤ n) : 2 ^ (n - 1) ≤ n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at ih ⊢
    have h := two_mul_factorial_le_factorial_succ (m + 1) hn
    have h2 : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
    rw [h2]
    omega

theorem two_mul_sum_le_sum_sq_add_three (a b c : ℝ) : 2 * (a + b + c) ≤ a ^ 2 + b ^ 2 + c ^ 2 + 3 := by
  nlinarith [sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg (c - 1)]

theorem three_mul_pairwise_le_sq_sum (a b c : ℝ) : 3 * (a * b + b * c + c * a) ≤ (a + b + c) ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

end Inequalities
