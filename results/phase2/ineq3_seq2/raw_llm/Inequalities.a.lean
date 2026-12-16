import Mathlib

namespace Inequalities

theorem sq_sum_sq_three_le_three_mul_fourth (a b c : ℝ) : (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 ≤ 3 * (a ^ 4 + b ^ 4 + c ^ 4) := by
  nlinarith [sq_nonneg (a^2 - b^2), sq_nonneg (b^2 - c^2), sq_nonneg (a^2 - c^2)]

lemma add_mul_pow_succ_le_aux (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (a + b) * (a ^ (n + 1) + b ^ (n + 1)) ≤ 2 * (a ^ (n + 1 + 1) + b ^ (n + 1 + 1)) := by
  have h : 0 ≤ (b - a) * (b ^ (n + 1) - a ^ (n + 1)) := by
    rcases le_total a b with h | h
    · have := pow_le_pow_left₀ ha h (n + 1)
      exact mul_nonneg (by linarith) (by linarith)
    · have := pow_le_pow_left₀ hb h (n + 1)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  nlinarith [h, pow_succ a (n + 1), pow_succ b (n + 1)]

theorem add_pow_succ_le_two_pow_mul_add_pow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : (a + b) ^ (n + 1) ≤ 2 ^ n * (a ^ (n + 1) + b ^ (n + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have key := add_mul_pow_succ_le_aux a b ha hb n
    calc (a + b) ^ (n + 1 + 1) = (a + b) * (a + b) ^ (n + 1) := by ring
      _ ≤ (a + b) * (2 ^ n * (a ^ (n + 1) + b ^ (n + 1))) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = 2 ^ n * ((a + b) * (a ^ (n + 1) + b ^ (n + 1))) := by ring
      _ ≤ 2 ^ n * (2 * (a ^ (n + 1 + 1) + b ^ (n + 1 + 1))) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = 2 ^ (n + 1) * (a ^ (n + 1 + 1) + b ^ (n + 1 + 1)) := by ring

theorem mixed_fourth_le_sum_fourth (a b : ℝ) : a ^ 3 * b + a * b ^ 3 ≤ a ^ 4 + b ^ 4 := by
  have h1 : 0 ≤ (a - b) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ a ^ 2 + a * b + b ^ 2 := by
    nlinarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]
  have h := mul_nonneg h1 h2
  nlinarith [h]

theorem cube_le_cube_of_le (x y : ℝ) (h : x ≤ y) : x ^ 3 ≤ y ^ 3 := by
  have h2 : 0 ≤ y ^ 2 + x * y + x ^ 2 := by
    nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
  have h3 := mul_nonneg (sub_nonneg.2 h) h2
  nlinarith [h3]

theorem one_add_pow_le_exp_mul (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : (1 + x) ^ n ≤ Real.exp ((n : ℝ) * x) := by
  have h1 : 1 + x ≤ Real.exp x := by
    have := Real.add_one_le_exp x
    linarith
  have h2 : (1 + x) ^ n ≤ (Real.exp x) ^ n :=
    pow_le_pow_left₀ (by linarith) h1 n
  rw [Real.exp_nat_mul]
  exact h2

theorem two_pow_mul_factorial_le_factorial_two_mul (n : ℕ) : 2 ^ n * n.factorial ≤ (2 * n).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    rw [h]
    calc 2 ^ (n + 1) * (n + 1).factorial = 2 * (n + 1) * (2 ^ n * n.factorial) := by
          rw [pow_succ, Nat.factorial_succ n]; ring
      _ ≤ (2 * n + 1 + 1) * (2 * n + 1) * (2 * n).factorial :=
          Nat.mul_le_mul (by nlinarith) ih
      _ = (2 * n + 1 + 1).factorial := by
          rw [Nat.factorial_succ (2 * n + 1), Nat.factorial_succ (2 * n)]; ring

theorem floor_mul_floor_le_floor_mul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : Int.floor x * Int.floor y ≤ Int.floor (x * y) := by
  apply Int.le_floor.2
  push_cast
  have h1 : (0:ℝ) ≤ (Int.floor y : ℝ) := by
    exact_mod_cast Int.floor_nonneg.2 hy
  exact mul_le_mul (Int.floor_le x) (Int.floor_le y) h1 hx

theorem exp_neg_le_inv_one_add (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  have h1 : 1 + x ≤ Real.exp x := by
    have := Real.add_one_le_exp x
    linarith
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by linarith) h1

theorem floor_sub_floor_le_floor_sub_add_one (x y : ℝ) : Int.floor x - Int.floor y ≤ Int.floor (x - y) + 1 := by
  have h : Int.floor x - Int.floor y - 1 ≤ Int.floor (x - y) := by
    apply Int.le_floor.2
    push_cast
    have h1 := Int.floor_le x
    have h2 := Int.lt_floor_add_one y
    linarith
  omega

lemma sum_inv_mul_succ_eq_aux (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

theorem sum_inv_mul_succ_lt_one (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) < 1 := by
  rw [sum_inv_mul_succ_eq_aux]
  have : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

theorem abs_cube_sub_three_mul_le_two (x : ℝ) (h : |x| ≤ 1) : |x ^ 3 - 3 * x| ≤ 2 := by
  have h1 := abs_le.1 h
  obtain ⟨hl, hr⟩ := h1
  rw [abs_le]
  have a1 : 0 ≤ (2 - x) * (x + 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have a2 : 0 ≤ (x + 2) * (x - 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  constructor
  · nlinarith [a2]
  · nlinarith [a1]

lemma schur_aux_sorted (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) :
    0 ≤ x * (x - y) * (x - z) + y * (y - x) * (y - z) + z * (z - x) * (z - y) := by
  have h1 : 0 ≤ (x - y) ^ 2 * (x + y - z) := mul_nonneg (sq_nonneg _) (by linarith)
  have h2 : 0 ≤ z * ((x - z) * (y - z)) :=
    mul_nonneg hz (mul_nonneg (by linarith) (by linarith))
  nlinarith [h1, h2]

theorem schur_inequality_degree_one (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ a * (a - b) * (a - c) + b * (b - a) * (b - c) + c * (c - a) * (c - b) := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3 <;>
  first
  | nlinarith [schur_aux_sorted a b c ha hb hc (by assumption) (by assumption)]
  | nlinarith [schur_aux_sorted a c b ha hc hb (by assumption) (by assumption)]
  | nlinarith [schur_aux_sorted b a c hb ha hc (by assumption) (by assumption)]
  | nlinarith [schur_aux_sorted b c a hb hc ha (by assumption) (by assumption)]
  | nlinarith [schur_aux_sorted c a b hc ha hb (by assumption) (by assumption)]
  | nlinarith [schur_aux_sorted c b a hc hb ha (by assumption) (by assumption)]

theorem three_quarters_sq_add_le_sq_add_mul_add_sq (x y : ℝ) : 3 / 4 * (x + y) ^ 2 ≤ x ^ 2 + x * y + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

theorem div_two_add_div_three_add_div_six_le (n : ℕ) : n / 2 + n / 3 + n / 6 ≤ n := by
  omega

theorem avg_le_sqrt_avg_sq (a b : ℝ) : (a + b) / 2 ≤ Real.sqrt ((a ^ 2 + b ^ 2) / 2) := by
  have h : ((a + b) / 2) ^ 2 ≤ (a ^ 2 + b ^ 2) / 2 := by
    nlinarith [sq_nonneg (a - b)]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt h)

theorem add_inv_le_neg_two (x : ℝ) (hx : x < 0) : x + 1 / x ≤ -2 := by
  have hy : 1 / x < 0 := one_div_neg.2 hx
  have hxy : x * (1 / x) = 1 := mul_one_div_cancel hx.ne
  generalize 1 / x = y at hy hxy ⊢
  have hs : x + y < 0 := by linarith
  by_contra h
  have h' : 0 < x + y + 2 := by linarith
  nlinarith [mul_neg_of_neg_of_pos hs h', sq_nonneg (x + 1), sq_nonneg (y + 1)]

theorem am_gm_three_cube (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  have hs : 0 ≤ a + b + c := by linarith
  nlinarith [mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (c - a)),
    mul_nonneg hc (sq_nonneg (a - b)), mul_nonneg hs (sq_nonneg (a - b)),
    mul_nonneg hs (sq_nonneg (b - c)), mul_nonneg hs (sq_nonneg (c - a))]

theorem two_mul_floor_half_le_floor (x : ℝ) : 2 * Int.floor (x / 2) ≤ Int.floor x := by
  apply Int.le_floor.2
  push_cast
  have := Int.floor_le (x / 2)
  linarith

theorem convex_combination_sq_le (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t * a + (1 - t) * b) ^ 2 ≤ t * a ^ 2 + (1 - t) * b ^ 2 := by
  have h := mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (a - b))
  nlinarith [h]

theorem min_le_sqrt_mul_le_max (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : min a b ≤ Real.sqrt (a * b) ∧ Real.sqrt (a * b) ≤ max a b := by
  have hm0 : 0 ≤ min a b := le_min ha hb
  have hM0 : 0 ≤ max a b := le_trans ha (le_max_left a b)
  constructor
  · have h : (min a b) ^ 2 ≤ a * b := by
      rw [pow_two]
      exact mul_le_mul (min_le_left a b) (min_le_right a b) hm0 ha
    exact le_trans (le_abs_self _) (Real.abs_le_sqrt h)
  · rw [Real.sqrt_le_iff]
    refine ⟨hM0, ?_⟩
    rw [pow_two]
    exact mul_le_mul (le_max_left a b) (le_max_right a b) hb hM0

theorem sum_cube_le_pow_four_nat (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 3 ≤ n ^ 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : (n + 1) ^ 4 = n ^ 4 + 4 * n ^ 3 + 6 * n ^ 2 + 4 * n + 1 := by ring
    rw [h1]
    nlinarith [ih, Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 2), Nat.zero_le n]

theorem sqrt_succ_le_sqrt_add_one (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (x + 1) ≤ Real.sqrt x + 1 := by
  have h0 := Real.sqrt_nonneg x
  have h1 := Real.sq_sqrt hx
  rw [Real.sqrt_le_iff]
  constructor
  · linarith
  · nlinarith

theorem sum_le_cyclic_sq_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a + b + c ≤ a ^ 2 / b + b ^ 2 / c + c ^ 2 / a := by
  have key : ∀ x y : ℝ, 0 < y → 2 * x - y ≤ x ^ 2 / y := by
    intro x y hy
    rw [le_div_iff₀ hy]
    nlinarith [sq_nonneg (x - y)]
  have h1 := key a b hb
  have h2 := key b c hc
  have h3 := key c a ha
  linarith

theorem geom_sum_le_card_mul_pow_of_one_le (x : ℝ) (hx : 1 ≤ x) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ (n : ℝ) * x ^ n := by
  have h := Finset.sum_le_card_nsmul (Finset.range n) (fun i => x ^ i) (x ^ n) (by
    intro i hi
    exact pow_le_pow_right₀ hx (le_of_lt (Finset.mem_range.1 hi)))
  simpa [Finset.card_range, nsmul_eq_mul] using h

theorem abs_cube_sub_eight_le (x : ℝ) (h : |x - 2| < 1) : |x ^ 3 - 8| ≤ 19 * |x - 2| := by
  obtain ⟨hl, hr⟩ := abs_lt.1 h
  have e : x ^ 3 - 8 = (x - 2) * (x ^ 2 + 2 * x + 4) := by ring
  have hp : 0 ≤ x ^ 2 + 2 * x + 4 := by nlinarith [sq_nonneg x]
  have hq : x ^ 2 + 2 * x + 4 ≤ 19 := by
    nlinarith [mul_pos (by linarith : (0:ℝ) < 3 - x) (by linarith : (0:ℝ) < x + 3)]
  rw [e, abs_mul, abs_of_nonneg hp]
  have := mul_le_mul_of_nonneg_left hq (abs_nonneg (x - 2))
  linarith

theorem pow_succ_add_pow_succ_le_add_pow_succ (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : a ^ (n + 1) + b ^ (n + 1) ≤ (a + b) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left ih (add_nonneg ha hb)
    have h1 := mul_nonneg ha (pow_nonneg hb (n + 1))
    have h2 := mul_nonneg hb (pow_nonneg ha (n + 1))
    rw [pow_succ a (n + 1), pow_succ b (n + 1), pow_succ (a + b) (n + 1)]
    nlinarith [h, h1, h2]

theorem abs_sum_sub_sum_le_sum_abs_sub (a b : ℕ → ℝ) (n : ℕ) : |∑ i ∈ Finset.range n, a i - ∑ i ∈ Finset.range n, b i| ≤ ∑ i ∈ Finset.range n, |a i - b i| := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

theorem central_binom_le_four_pow (n : ℕ) : (2 * n).choose n ≤ 4 ^ n := by
  have h := Nat.sum_range_choose (2 * n)
  have h2 : (2 * n).choose n ≤ ∑ i ∈ Finset.range (2 * n + 1), (2 * n).choose i :=
    Finset.single_le_sum (f := fun i => (2 * n).choose i) (fun i _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  rw [h] at h2
  calc _ ≤ 2 ^ (2 * n) := h2
    _ = 4 ^ n := by rw [pow_mul]; norm_num

theorem two_mul_alt_sum_le_sum_sq_three (x y z : ℝ) : 2 * x * y + 2 * y * z - 2 * x * z ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
  nlinarith [sq_nonneg (x - y + z)]

theorem pow_four_div_four_le_sum_cubes (n : ℕ) : (n : ℝ) ^ 4 / 4 ≤ ∑ i ∈ Finset.range (n + 1), (i : ℝ) ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have h0 : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [ih, pow_nonneg h0 2, h0, pow_nonneg h0 3]

theorem abs_max_sub_max_le (a b c d : ℝ) : |max a b - max c d| ≤ max |a - c| |b - d| := by
  have h1 := le_max_left |a - c| |b - d|
  have h2 := le_max_right |a - c| |b - d|
  obtain ⟨h1l, h1r⟩ := abs_le.1 h1
  obtain ⟨h2l, h2r⟩ := abs_le.1 h2
  have e1 := le_max_left c d
  have e2 := le_max_right c d
  have e3 := le_max_left a b
  have e4 := le_max_right a b
  rw [abs_le]
  constructor
  · have : max c d ≤ max a b + max |a - c| |b - d| :=
      max_le (by linarith) (by linarith)
    linarith
  · have : max a b ≤ max c d + max |a - c| |b - d| :=
      max_le (by linarith) (by linarith)
    linarith

theorem abs_div_one_add_sq_le_half (x : ℝ) : |x / (1 + x ^ 2)| ≤ 1 / 2 := by
  have hp : (0:ℝ) < 1 + x ^ 2 := by positivity
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have := sq_abs x
  nlinarith [sq_nonneg (|x| - 1)]

end Inequalities
