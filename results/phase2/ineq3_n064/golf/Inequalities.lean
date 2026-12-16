import Mathlib

namespace Inequalities

theorem two_mul_le_sq_add_sq (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := two_mul_le_add_sq a b

theorem two_pow_pred_le_factorial (n : ℕ) : 2 ^ (n - 1) ≤ n.factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simp
    · rw [Nat.factorial_succ, Nat.add_sub_cancel, pow_succ]
      rw [Nat.add_sub_cancel] at ih
      exact (Nat.mul_le_mul ih (by omega : 2 ≤ k + 1 + 1)).trans_eq (Nat.mul_comm _ _)

theorem sum_range_succ_le_sq (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i ≤ n ^ 2 + n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith

theorem sq_avg_le_avg_sq (a b : ℝ) : ((a + b) / 2) ^ 2 ≤ (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem convex_combination_sq_le (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t * a + (1 - t) * b) ^ 2 ≤ t * a ^ 2 + (1 - t) * b ^ 2 := by
  nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (a - b))]

theorem am_gm_three_cube (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (a-c), ha, hb, hc]

theorem sum_inv_mul_succ_lt_one (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) < 1 := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = 1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  rw [h n]
  linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]

theorem sum_cubes_ge_three_mul (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 3 * (a * b * c) ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  have h : 0 ≤ (a+b+c) * ((a-b)^2+(b-c)^2+(c-a)^2) := by positivity
  nlinarith

theorem sum_cube_le_pow_four_nat (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 3 ≤ n ^ 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [Nat.zero_le (n^3), Nat.zero_le (n^2)]

theorem add_pow_succ_le_two_pow_mul_add_pow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : (a + b) ^ (n + 1) ≤ 2 ^ n * (a ^ (n + 1) + b ^ (n + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : 0 ≤ (a^(k+1)-b^(k+1))*(a-b) := by
      rcases le_total a b with h|h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (pow_le_pow_left₀ ha h _)) (sub_nonpos.2 h)
      · exact mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hb h _)) (sub_nonneg.2 h)
    simp only [pow_succ] at *
    nlinarith [mul_le_mul_of_nonneg_right ih (add_nonneg ha hb), mul_nonneg (pow_nonneg (zero_le_two (α := ℝ)) k) h]

theorem abs_max_sub_max_le (a b c d : ℝ) : |max a b - max c d| ≤ max |a - c| |b - d| := abs_max_sub_max_le_max a b c d

theorem mixed_fourth_le_sum_fourth (a b : ℝ) : a ^ 3 * b + a * b ^ 3 ≤ a ^ 4 + b ^ 4 := by
  nlinarith [sq_nonneg (a^2-b^2), sq_nonneg (a^2-a*b), sq_nonneg (a*b-b^2)]

theorem avg_le_sqrt_avg_sq (a b : ℝ) : (a + b) / 2 ≤ Real.sqrt ((a ^ 2 + b ^ 2) / 2) := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (a - b)]

theorem inv_two_sqrt_succ_le_sqrt_sub_sqrt (x : ℝ) (hx : 0 ≤ x) : 1 / (2 * Real.sqrt (x + 1)) ≤ Real.sqrt (x + 1) - Real.sqrt x := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [x.sq_sqrt hx, (x + 1).sq_sqrt (by linarith), sq_nonneg (√(x + 1) - √x)]

theorem exp_le_inv_one_sub (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (by linarith)]
  have h2 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith [Real.add_one_le_exp (-x), Real.exp_pos x, h2]

theorem one_sub_sum_le_prod_one_sub (a : ℕ → ℝ) (h : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (n : ℕ) : 1 - ∑ i ∈ Finset.range n, a i ≤ ∏ i ∈ Finset.range n, (1 - a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (sub_nonneg.2 (h n).2), mul_nonneg (Finset.sum_nonneg (s := Finset.range n) fun i _ => (h i).1) (h n).1]

theorem one_sub_pow_le_inv_one_add_mul (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : (1 - x) ^ n ≤ 1 / (1 + (n : ℝ) * x) := by
  rw [le_div_iff₀ (by positivity)]
  calc (1-x)^n * (1+(n:ℝ)*x) ≤ (1-x)^n * (1+x)^n :=
        mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith) n) (pow_nonneg (by linarith) n)
    _ ≤ 1 := by rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)

theorem add_inv_le_neg_two (x : ℝ) (hx : x < 0) : x + 1 / x ≤ -2 := by
  have := hx.ne
  linarith [div_nonpos_of_nonneg_of_nonpos (sq_nonneg (x+1)) hx.le, show x+1/x+2 = (x+1)^2/x by field_simp <;> ring]

theorem mul_add_le_sqrt_mul_sqrt (a b c d : ℝ) : a * c + b * d ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (a*d - b*c)]

theorem sum_sqrt_le_sqrt_three_mul (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : Real.sqrt a + Real.sqrt b + Real.sqrt c ≤ Real.sqrt (3 * (a + b + c)) := (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc, sq_nonneg (√a - √b), sq_nonneg (√b - √c), sq_nonneg (√a - √c)]))

theorem div_succ_lt_succ_div_succ (n : ℕ) : (n : ℝ) / ((n : ℝ) + 1) < ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem abs_cube_le_sq_of_abs_le_one (x : ℝ) (h : |x| ≤ 1) : |x ^ 3| ≤ x ^ 2 := by
  rw [abs_pow, ← sq_abs]
  nlinarith [mul_nonneg (sq_nonneg |x|) (sub_nonneg.2 h)]

theorem exp_neg_le_inv_one_add (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])

theorem sq_add_sq_sq_le_two_mul_fourth (a b : ℝ) : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by
  nlinarith [sq_nonneg (a^2 - b^2)]

theorem sum_inv_factorial_le_two_sub (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / ((Nat.factorial (i + 1) : ℕ) : ℝ) ≤ 2 - 2 / (2 : ℝ) ^ n := by
  have h : ∀ k : ℕ, 2 ^ k ≤ Nat.factorial (k + 1) := fun k => by
    induction k with
    | zero => simp
    | succ m ihm =>
      rw [Nat.factorial_succ (m + 1), pow_succ]
      linarith [Nat.mul_le_mul (by omega : 2 ≤ m + 1 + 1) ihm]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 : (1:ℝ) / ((Nat.factorial (k + 1) : ℕ) : ℝ) ≤ 1 / (2:ℝ) ^ k :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h k)
    have e : (2:ℝ) - 2 / (2 ^ k * 2) = 2 - 2 / 2 ^ k + 1 / 2 ^ k := by
      first
        | (field_simp; ring)
        | field_simp
    linarith

theorem one_div_lt_two_of_abs_sub_one_lt_half (x : ℝ) (h : |x - 1| < 1 / 2) : 1 / x < 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  rw [div_lt_iff₀ (by linarith)]
  linarith

theorem three_quarters_sq_add_le_sq_add_mul_add_sq (x y : ℝ) : 3 / 4 * (x + y) ^ 2 ≤ x ^ 2 + x * y + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

theorem abs_div_one_add_sq_le_half (x : ℝ) : |x / (1 + x ^ 2)| ≤ 1 / 2 := by
  have h : (0:ℝ) < 1 + x ^ 2 := by positivity
  rw [abs_div, abs_of_pos h, div_le_iff₀ h]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

theorem mediant_le_right (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) (h : a / b ≤ c / d) : (a + c) / (b + d) ≤ c / d := by
  rw [div_le_div_iff₀ hb hd] at h
  rw [div_le_div_iff₀ (add_pos hb hd) hd]
  nlinarith

theorem sqrt_add_sq_add_sq_le_add_sqrt (a b c d : ℝ) : Real.sqrt ((a + c) ^ 2 + (b + d) ^ 2) ≤ Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (c ^ 2 + d ^ 2) := by
  have hx := Real.sq_sqrt (by positivity : (0:ℝ) ≤ a ^ 2 + b ^ 2)
  have hy := Real.sq_sqrt (by positivity : (0:ℝ) ≤ c ^ 2 + d ^ 2)
  have key : a * c + b * d ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) := by
    rw [← Real.sqrt_mul (by positivity : (0:ℝ) ≤ a ^ 2 + b ^ 2)]
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (a * d - b * c)]))
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [key, hx, hy]⟩

theorem schur_inequality_degree_one (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ a * (a - b) * (a - c) + b * (b - a) * (b - c) + c * (c - a) * (c - b) := by
  suffices key : ∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x →
      0 ≤ x * (x - y) * (x - z) + y * (y - x) * (y - z) + z * (z - x) * (z - y) by
    rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
      rcases le_total a c with h3 | h3 <;>
      first
      | linarith [key a b c hc ‹_› ‹_›]
      | linarith [key a c b hb ‹_› ‹_›]
      | linarith [key b a c hc ‹_› ‹_›]
      | linarith [key b c a ha ‹_› ‹_›]
      | linarith [key c a b hb ‹_› ‹_›]
      | linarith [key c b a ha ‹_› ‹_›]
  intro x y z hz hzy hyx
  nlinarith [mul_nonneg (mul_nonneg hz (sub_nonneg.2 (hzy.trans hyx))) (sub_nonneg.2 hzy),
    mul_nonneg (sq_nonneg (x - y)) (by linarith : 0 ≤ x + y - z)]

theorem sum_inv_triple_prod_le_quarter (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2) * ((i : ℝ) + 3)) ≤ 1 / 4 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, (1:ℝ)/(((i:ℝ)+1)*((i:ℝ)+2)*((i:ℝ)+3)) = 1/4 - 1/(2*((m:ℝ)+1)*((m:ℝ)+2)) := by
    intro m
    induction m with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  rw [h n, sub_le_self_iff]
  positivity

theorem two_mul_alt_sum_le_sum_sq_three (x y z : ℝ) : 2 * x * y + 2 * y * z - 2 * x * z ≤ x ^ 2 + y ^ 2 + z ^ 2 := by linear_combination sq_nonneg (x - y + z)

theorem chebyshev_three_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) ≤ 3 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (b-c)]

theorem abs_cube_sub_three_mul_le_two (x : ℝ) (h : |x| ≤ 1) : |x ^ 3 - 3 * x| ≤ 2 := by
  rw [abs_le] at *
  obtain ⟨h1, h2⟩ := h
  constructor <;> nlinarith [sq_nonneg (x-1), sq_nonneg (x+1)]

theorem one_add_pow_le_exp_mul (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : (1 + x) ^ n ≤ Real.exp ((n : ℝ) * x) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) n

theorem two_mul_one_sub_inv_sqrt_le_log (x : ℝ) (hx : 0 < x) : 2 * (1 - 1 / Real.sqrt x) ≤ Real.log x := by
  have := Real.one_sub_inv_le_log_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at this
  rw [one_div]
  linarith

theorem central_binom_le_four_pow (n : ℕ) : (2 * n).choose n ≤ 4 ^ n := by simpa [pow_mul] using Nat.choose_le_two_pow (2 * n) n

theorem two_pow_mul_factorial_le_factorial_two_mul (n : ℕ) : 2 ^ n * n.factorial ≤ (2 * n).factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by ring, pow_succ]
    simp only [Nat.factorial_succ]
    nlinarith [Nat.mul_le_mul_left (2*k+2) ih, Nat.zero_le (k*k*(2*k).factorial), Nat.zero_le (k*(2*k).factorial)]

theorem one_sub_inv_succ_le_sum_inv_sq (n : ℕ) : 1 - 1 / ((n : ℝ) + 1) ≤ ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have : 1 / ((n:ℝ) + 1) - 1 / ((n:ℝ) + 1 + 1) ≤ 1 / ((n:ℝ) + 1) ^ 2 := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    linarith

theorem sq_sum_sq_three_le_three_mul_fourth (a b c : ℝ) : (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 ≤ 3 * (a ^ 4 + b ^ 4 + c ^ 4) := by
  nlinarith [sq_nonneg (a^2 - b^2), sq_nonneg (b^2 - c^2), sq_nonneg (c^2 - a^2)]

theorem pow_succ_add_pow_succ_le_add_pow_succ (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : a ^ (n + 1) + b ^ (n + 1) ≤ (a + b) ^ (n + 1) := pow_add_pow_le ha hb n.succ_ne_zero

theorem sq_le_two_pow_of_four_le (n : ℕ) (h : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith [Nat.mul_le_mul_right n hn]

theorem exp_one_lt_three : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]

theorem floor_mul_floor_le_floor_mul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : Int.floor x * Int.floor y ≤ Int.floor (x * y) := Int.le_floor.2 (by push_cast; exact mul_le_mul (Int.floor_le x) (Int.floor_le y) (Int.cast_nonneg (Int.floor_nonneg.2 hy)) hx)

theorem abs_sq_sub_sq_le_mul_abs_sub (a b : ℝ) : |a ^ 2 - b ^ 2| ≤ (|a| + |b|) * |a - b| := by
  rw [show a ^ 2 - b ^ 2 = (a + b) * (a - b) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le a b) (abs_nonneg _)

theorem min_le_sqrt_mul_le_max (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : min a b ≤ Real.sqrt (a * b) ∧ Real.sqrt (a * b) ≤ max a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact ⟨(Real.sqrt_mul_self ha).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith)), (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_mul_self hb)⟩
  · rw [min_eq_right h, max_eq_left h]
    exact ⟨(Real.sqrt_mul_self hb).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith)), (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_mul_self ha)⟩

theorem div_le_add_div_add_of_le (a b c : ℝ) (ha : 0 < a) (hab : a ≤ b) (hc : 0 ≤ c) : a / b ≤ (a + c) / (b + c) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg hc (sub_nonneg.2 hab)]

theorem geom_sum_le_card_mul_pow_of_one_le (x : ℝ) (hx : 1 ≤ x) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ (n : ℝ) * x ^ n := by
  simpa using Finset.sum_le_card_nsmul (Finset.range n) (x ^ ·) (x ^ n) fun i hi => pow_le_pow_right₀ hx (Finset.mem_range.mp hi).le

theorem sqrt_three_mul_pairs_le_sum (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : Real.sqrt (3 * (a * b + b * c + c * a)) ≤ a + b + c := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith [sq_nonneg (a-b), sq_nonneg (a+b-2*c)]⟩

theorem mul_exp_neg_le_exp_neg_one (x : ℝ) : x * Real.exp (-x) ≤ Real.exp (-1) := by
  have := Real.add_one_le_exp (x - 1)
  rw [show (-1:ℝ) = x - 1 + -x by ring, Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

theorem sum_mul_succ_le_cube_div_three (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) * ((i : ℝ) + 1) ≤ (n : ℝ) ^ 3 / 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith

theorem abs_sum_sub_sum_le_sum_abs_sub (a b : ℕ → ℝ) (n : ℕ) : |∑ i ∈ Finset.range n, a i - ∑ i ∈ Finset.range n, b i| ≤ ∑ i ∈ Finset.range n, |a i - b i| := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

theorem sum_le_cyclic_sq_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a + b + c ≤ a ^ 2 / b + b ^ 2 / c + c ^ 2 / a := by
  have h1 : ∀ x y : ℝ, 0 < y → 2*x - y ≤ x^2/y := by
    intro x y hy
    rw [le_div_iff₀ hy]
    nlinarith [sq_nonneg (x-y)]
  linarith [h1 a b hb, h1 b c hc, h1 c a ha]

theorem sq_sub_mul_add_sq_nonneg (a b : ℝ) : 0 ≤ a ^ 2 - a * b + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem nine_div_sum_le_sum_inv (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 9 / (a + b + c) ≤ 1 / a + 1 / b + 1 / c := by
  rw [div_add_div _ _ ha.ne' hb.ne', div_add_div _ _ (by positivity) hc.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (a - c)), mul_nonneg hc.le (sq_nonneg (a - b))]

theorem sqrt_succ_le_sqrt_add_one (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (x + 1) ≤ Real.sqrt x + 1 := by
  rw [Real.sqrt_le_iff]
  constructor <;> nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]

theorem log_factorial_le_mul_log (n : ℕ) : Real.log ((n.factorial : ℕ) : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow n)

theorem div_two_add_div_three_add_div_six_le (n : ℕ) : n / 2 + n / 3 + n / 6 ≤ n := by
  omega

theorem floor_sub_floor_le_floor_sub_add_one (x y : ℝ) : Int.floor x - Int.floor y ≤ Int.floor (x - y) + 1 := by
  have := Int.le_floor_add_floor (x - y) y
  rw [sub_add_cancel] at this
  omega

theorem two_mul_floor_half_le_floor (x : ℝ) : 2 * Int.floor (x / 2) ≤ Int.floor x := Int.le_floor.2 <| by
  push_cast
  linarith [Int.floor_le <| x / 2]

theorem abs_cube_sub_eight_le (x : ℝ) (h : |x - 2| < 1) : |x ^ 3 - 8| ≤ 19 * |x - 2| := by
  obtain ⟨ha, hb⟩ := abs_lt.mp h
  have hq0 : 0 ≤ x ^ 2 + 2 * x + 4 := by nlinarith [sq_nonneg (x + 1)]
  rw [show x ^ 3 - 8 = (x - 2) * (x ^ 2 + 2 * x + 4) by ring, abs_mul, abs_of_nonneg hq0]
  nlinarith [mul_le_mul_of_nonneg_left (show x ^ 2 + 2 * x + 4 ≤ 19 by nlinarith) (abs_nonneg (x - 2))]

theorem cube_le_cube_of_le (x y : ℝ) (h : x ≤ y) : x ^ 3 ≤ y ^ 3 := by
  nlinarith [mul_nonneg (sub_nonneg.2 h) (add_nonneg (sq_nonneg (x+y)) (add_nonneg (sq_nonneg x) (sq_nonneg y)))]

theorem pow_four_div_four_le_sum_cubes (n : ℕ) : (n : ℝ) ^ 4 / 4 ≤ ∑ i ∈ Finset.range (n + 1), (i : ℝ) ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [sq_nonneg (3*(k:ℝ)+2)]

end Inequalities
