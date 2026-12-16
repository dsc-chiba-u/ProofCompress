import Mathlib

namespace Inequalities

lemma sum_inv_mul_succ_closed (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem sum_inv_mul_succ_lt_one (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) < 1 := by
  rw [sum_inv_mul_succ_closed]
  exact sub_lt_self _ (by positivity)

theorem two_mul_alt_sum_le_sum_sq_three (x y z : ℝ) : 2 * x * y + 2 * y * z - 2 * x * z ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
  nlinarith [sq_nonneg (x - y + z)]

theorem abs_max_sub_max_le (a b c d : ℝ) : |max a b - max c d| ≤ max |a - c| |b - d| := abs_max_sub_max_le_max a b c d

theorem pow_succ_add_pow_succ_le_add_pow_succ (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : a ^ (n + 1) + b ^ (n + 1) ≤ (a + b) ^ (n + 1) := pow_add_pow_le ha hb n.succ_ne_zero

theorem two_mul_floor_half_le_floor (x : ℝ) : 2 * Int.floor (x / 2) ≤ Int.floor x := by
  apply Int.le_floor.mpr
  push_cast
  have := Int.floor_le (x / 2)
  linarith

theorem sum_cube_le_pow_four_nat (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 3 ≤ n ^ 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih, Nat.zero_le (n^3), Nat.zero_le (n^2)]

theorem exp_neg_le_inv_one_add (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])

theorem cube_le_cube_of_le (x y : ℝ) (h : x ≤ y) : x ^ 3 ≤ y ^ 3 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (x+y)), mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (x-y))]

theorem floor_sub_floor_le_floor_sub_add_one (x y : ℝ) : Int.floor x - Int.floor y ≤ Int.floor (x - y) + 1 := by
  have h : Int.floor x - Int.floor y - 1 ≤ Int.floor (x - y) := by
    apply Int.le_floor.mpr
    push_cast
    linarith [Int.floor_le x, Int.lt_floor_add_one y]
  omega

theorem sum_le_cyclic_sq_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a + b + c ≤ a ^ 2 / b + b ^ 2 / c + c ^ 2 / a := by
  have key : ∀ x y : ℝ, 0 < y → 2 * x - y ≤ x ^ 2 / y := fun x y hy => by
    rw [le_div_iff₀ hy]; nlinarith [sq_nonneg (x - y)]
  linarith [key a b hb, key b c hc, key c a ha]

theorem add_pow_succ_le_two_pow_mul_add_pow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : (a + b) ^ (n + 1) ≤ 2 ^ n * (a ^ (n + 1) + b ^ (n + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : 0 ≤ (a^(n+1)-b^(n+1))*(a-b) := by
      rcases le_total a b with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [pow_le_pow_left₀ ha h (n+1)]) (by linarith)
      · exact mul_nonneg (by linarith [pow_le_pow_left₀ hb h (n+1)]) (by linarith)
    rw [pow_succ, pow_succ 2, pow_succ a, pow_succ b]
    nlinarith [mul_le_mul_of_nonneg_right ih (add_nonneg ha hb), mul_le_mul_of_nonneg_left h0 (pow_nonneg (zero_le_two (α := ℝ)) n)]

theorem avg_le_sqrt_avg_sq (a b : ℝ) : (a + b) / 2 ≤ Real.sqrt ((a ^ 2 + b ^ 2) / 2) := (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (a - b)]))

theorem one_add_pow_le_exp_mul (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : (1 + x) ^ n ≤ Real.exp ((n : ℝ) * x) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) n

theorem geom_sum_le_card_mul_pow_of_one_le (x : ℝ) (hx : 1 ≤ x) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ (n : ℝ) * x ^ n := le_trans (Finset.sum_le_sum fun i hi => pow_le_pow_right₀ hx (Finset.mem_range.mp hi).le) (by simp)

theorem min_le_sqrt_mul_le_max (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : min a b ≤ Real.sqrt (a * b) ∧ Real.sqrt (a * b) ≤ max a b := ⟨(Real.sqrt_mul_self (le_min ha hb)).symm.trans_le (Real.sqrt_le_sqrt (mul_le_mul (min_le_left a b) (min_le_right a b) (le_min ha hb) ha)), (Real.sqrt_le_sqrt (mul_le_mul (le_max_left a b) (le_max_right a b) hb (ha.trans (le_max_left a b)))).trans_eq (Real.sqrt_mul_self (ha.trans (le_max_left a b)))⟩

theorem div_two_add_div_three_add_div_six_le (n : ℕ) : n / 2 + n / 3 + n / 6 ≤ n := by
  omega

theorem pow_four_div_four_le_sum_cubes (n : ℕ) : (n : ℝ) ^ 4 / 4 ≤ ∑ i ∈ Finset.range (n + 1), (i : ℝ) ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [sq_nonneg (n : ℝ), (n.cast_nonneg : (0 : ℝ) ≤ n)]

theorem two_pow_mul_factorial_le_factorial_two_mul (n : ℕ) : 2 ^ n * n.factorial ≤ (2 * n).factorial := Nat.two_pow_mul_factorial_le_factorial_two_mul n

theorem central_binom_le_four_pow (n : ℕ) : (2 * n).choose n ≤ 4 ^ n := by
  calc _ ≤ ∑ i ∈ Finset.range (2 * n + 1), (2 * n).choose i :=
        Finset.single_le_sum (f := fun i => (2 * n).choose i) (fun i _ => Nat.zero_le _)
          (Finset.mem_range.mpr (by omega))
    _ = 4 ^ n := by rw [Nat.sum_range_choose, pow_mul]; norm_num

theorem convex_combination_sq_le (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t * a + (1 - t) * b) ^ 2 ≤ t * a ^ 2 + (1 - t) * b ^ 2 := by
  nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg (a - b))]

lemma schur_aux_ordered_form (a b c : ℝ) (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a) : 0 ≤ (a - b) ^ 2 * (a + b - c) + c * ((a - c) * (b - c)) := add_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (mul_nonneg hc (mul_nonneg (by linarith) (by linarith)))

theorem schur_inequality_degree_one (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ a * (a - b) * (a - c) + b * (b - a) * (b - c) + c * (c - a) * (c - b) := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3 <;>
    first
    | nlinarith [schur_aux_ordered_form a b c hc (by linarith) (by linarith)]
    | nlinarith [schur_aux_ordered_form a c b hb (by linarith) (by linarith)]
    | nlinarith [schur_aux_ordered_form b a c hc (by linarith) (by linarith)]
    | nlinarith [schur_aux_ordered_form b c a ha (by linarith) (by linarith)]
    | nlinarith [schur_aux_ordered_form c a b hb (by linarith) (by linarith)]
    | nlinarith [schur_aux_ordered_form c b a ha (by linarith) (by linarith)]

theorem abs_div_one_add_sq_le_half (x : ℝ) : |x / (1 + x ^ 2)| ≤ 1 / 2 := by
  rw [abs_div, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x, le_abs_self (1 + x ^ 2)]

theorem abs_cube_sub_three_mul_le_two (x : ℝ) (h : |x| ≤ 1) : |x ^ 3 - 3 * x| ≤ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1)]

theorem am_gm_three_cube (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a), mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg hc ha]

theorem sqrt_succ_le_sqrt_add_one (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (x + 1) ≤ Real.sqrt x + 1 := by
  rw [Real.sqrt_le_iff]
  constructor <;> nlinarith [Real.sqrt_nonneg x, Real.sq_sqrt hx]

theorem floor_mul_floor_le_floor_mul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : Int.floor x * Int.floor y ≤ Int.floor (x * y) := Int.le_floor.mpr (by push_cast; exact mul_le_mul (Int.floor_le x) (Int.floor_le y) (by exact_mod_cast Int.floor_nonneg.mpr hy) hx)

theorem sq_sum_sq_three_le_three_mul_fourth (a b c : ℝ) : (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 ≤ 3 * (a ^ 4 + b ^ 4 + c ^ 4) := by
  nlinarith [sq_nonneg (2*a^2 - b^2 - c^2), sq_nonneg (b^2 - c^2)]

theorem mixed_fourth_le_sum_fourth (a b : ℝ) : a ^ 3 * b + a * b ^ 3 ≤ a ^ 4 + b ^ 4 := by
  nlinarith [sq_nonneg (a^2-b^2), sq_nonneg (a^2-a*b), sq_nonneg (a*b-b^2)]

theorem three_quarters_sq_add_le_sq_add_mul_add_sq (x y : ℝ) : 3 / 4 * (x + y) ^ 2 ≤ x ^ 2 + x * y + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

theorem abs_sum_sub_sum_le_sum_abs_sub (a b : ℕ → ℝ) (n : ℕ) : |∑ i ∈ Finset.range n, a i - ∑ i ∈ Finset.range n, b i| ≤ ∑ i ∈ Finset.range n, |a i - b i| := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs ..

theorem abs_cube_sub_eight_le (x : ℝ) (h : |x - 2| < 1) : |x ^ 3 - 8| ≤ 19 * |x - 2| := by
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have hq : x ^ 2 + 2 * x + 4 ≤ 19 := by nlinarith
  rw [show x ^ 3 - 8 = (x - 2) * (x ^ 2 + 2 * x + 4) by ring, abs_mul,
    abs_of_nonneg (by nlinarith [sq_nonneg (x + 1)] : (0:ℝ) ≤ x ^ 2 + 2 * x + 4)]
  nlinarith [abs_nonneg (x - 2)]

end Inequalities
