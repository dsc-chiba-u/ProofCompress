import Mathlib

namespace Inequalities

lemma sum_inv_mul_succ_closed (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = 1 - 1 / ((n : ℝ) + 1) := by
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
  rw [sum_inv_mul_succ_closed]
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

theorem two_mul_alt_sum_le_sum_sq_three (x y z : ℝ) : 2 * x * y + 2 * y * z - 2 * x * z ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
  nlinarith [sq_nonneg (x - y + z)]

theorem abs_max_sub_max_le (a b c d : ℝ) : |max a b - max c d| ≤ max |a - c| |b - d| := by
  have h1 : |a - c| ≤ max |a - c| |b - d| := le_max_left _ _
  have h2 : |b - d| ≤ max |a - c| |b - d| := le_max_right _ _
  rw [abs_le] at h1 h2
  have hc := le_max_left c d
  have hd := le_max_right c d
  have ha := le_max_left a b
  have hb := le_max_right a b
  have k1 : max a b ≤ max |a - c| |b - d| + max c d := by
    rw [max_le_iff]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have k2 : max c d ≤ max |a - c| |b - d| + max a b := by
    rw [max_le_iff]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rw [abs_le]
  constructor <;> linarith

theorem pow_succ_add_pow_succ_le_add_pow_succ (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : a ^ (n + 1) + b ^ (n + 1) ≤ (a + b) ^ (n + 1) := by
  exact pow_add_pow_le ha hb (Nat.succ_ne_zero n)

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
    have h : (n+1)^4 = n^4 + 4*n^3 + 6*n^2 + 4*n + 1 := by ring
    rw [h]
    nlinarith [ih, Nat.zero_le (n^3), Nat.zero_le (n^2), Nat.zero_le n]

theorem exp_neg_le_inv_one_add (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  have hpos : (0 : ℝ) < 1 + x := by linarith
  rw [le_div_iff₀ hpos]
  have h := Real.add_one_le_exp x
  have he : 0 < Real.exp (-x) := Real.exp_pos _
  have h2 : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add]; simp
  calc Real.exp (-x) * (1 + x) ≤ Real.exp (-x) * Real.exp x := by
        apply mul_le_mul_of_nonneg_left _ he.le
        linarith
    _ = 1 := h2

theorem cube_le_cube_of_le (x y : ℝ) (h : x ≤ y) : x ^ 3 ≤ y ^ 3 := by
  have h1 : 0 ≤ x^2 + x*y + y^2 := by
    nlinarith [sq_nonneg (x+y), sq_nonneg x, sq_nonneg y]
  have h2 := mul_nonneg (sub_nonneg.mpr h) h1
  nlinarith [h2]

theorem floor_sub_floor_le_floor_sub_add_one (x y : ℝ) : Int.floor x - Int.floor y ≤ Int.floor (x - y) + 1 := by
  have h : Int.floor x - Int.floor y - 1 ≤ Int.floor (x - y) := by
    apply Int.le_floor.mpr
    push_cast
    linarith [Int.floor_le x, Int.lt_floor_add_one y]
  omega

theorem sum_le_cyclic_sq_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a + b + c ≤ a ^ 2 / b + b ^ 2 / c + c ^ 2 / a := by
  have h1 : 2 * a - b ≤ a ^ 2 / b := by
    rw [le_div_iff₀ hb]
    nlinarith [sq_nonneg (a - b)]
  have h2 : 2 * b - c ≤ b ^ 2 / c := by
    rw [le_div_iff₀ hc]
    nlinarith [sq_nonneg (b - c)]
  have h3 : 2 * c - a ≤ c ^ 2 / a := by
    rw [le_div_iff₀ ha]
    nlinarith [sq_nonneg (c - a)]
  linarith

theorem add_pow_succ_le_two_pow_mul_add_pow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : (a + b) ^ (n + 1) ≤ 2 ^ n * (a ^ (n + 1) + b ^ (n + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have key : (a^(n+1)+b^(n+1))*(a+b) ≤ 2*(a^(n+1+1)+b^(n+1+1)) := by
      have h0 : 0 ≤ (a^(n+1)-b^(n+1))*(a-b) := by
        rcases le_total a b with h | h
        · have := pow_le_pow_left₀ ha h (n+1)
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        · have := pow_le_pow_left₀ hb h (n+1)
          exact mul_nonneg (by linarith) (by linarith)
      have e1 : a^(n+1+1) = a^(n+1)*a := pow_succ _ _
      have e2 : b^(n+1+1) = b^(n+1)*b := pow_succ _ _
      rw [e1, e2]
      nlinarith [h0]
    calc (a+b)^(n+1+1) = (a+b)^(n+1)*(a+b) := pow_succ _ _
      _ ≤ 2^n*(a^(n+1)+b^(n+1))*(a+b) := mul_le_mul_of_nonneg_right ih (by positivity)
      _ = 2^n*((a^(n+1)+b^(n+1))*(a+b)) := by ring
      _ ≤ 2^n*(2*(a^(n+1+1)+b^(n+1+1))) := mul_le_mul_of_nonneg_left key (by positivity)
      _ = 2^(n+1)*(a^(n+1+1)+b^(n+1+1)) := by ring

theorem avg_le_sqrt_avg_sq (a b : ℝ) : (a + b) / 2 ≤ Real.sqrt ((a ^ 2 + b ^ 2) / 2) := by
  have h : ((a + b) / 2) ^ 2 ≤ (a ^ 2 + b ^ 2) / 2 := by
    nlinarith [sq_nonneg (a - b)]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt h)

theorem one_add_pow_le_exp_mul (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : (1 + x) ^ n ≤ Real.exp ((n : ℝ) * x) := by
  have h := Real.add_one_le_exp x
  have h0 : (0:ℝ) ≤ 1 + x := by linarith
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ h0 (by linarith) n

theorem geom_sum_le_card_mul_pow_of_one_le (x : ℝ) (hx : 1 ≤ x) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ≤ (n : ℝ) * x ^ n := by
  calc ∑ i ∈ Finset.range n, x ^ i ≤ ∑ i ∈ Finset.range n, x ^ n := by
        apply Finset.sum_le_sum
        intro i hi
        exact pow_le_pow_right₀ hx (le_of_lt (Finset.mem_range.mp hi))
    _ = (n : ℝ) * x ^ n := by
        simp

theorem min_le_sqrt_mul_le_max (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : min a b ≤ Real.sqrt (a * b) ∧ Real.sqrt (a * b) ≤ max a b := by
  have hm : 0 ≤ min a b := le_min ha hb
  have hM : 0 ≤ max a b := le_trans ha (le_max_left a b)
  constructor
  · have h : min a b * min a b ≤ a * b :=
      mul_le_mul (min_le_left a b) (min_le_right a b) hm ha
    calc min a b = Real.sqrt (min a b * min a b) := (Real.sqrt_mul_self hm).symm
      _ ≤ Real.sqrt (a * b) := Real.sqrt_le_sqrt h
  · have h : a * b ≤ max a b * max a b :=
      mul_le_mul (le_max_left a b) (le_max_right a b) hb hM
    calc Real.sqrt (a * b) ≤ Real.sqrt (max a b * max a b) := Real.sqrt_le_sqrt h
      _ = max a b := Real.sqrt_mul_self hM

theorem div_two_add_div_three_add_div_six_le (n : ℕ) : n / 2 + n / 3 + n / 6 ≤ n := by
  omega

theorem pow_four_div_four_le_sum_cubes (n : ℕ) : (n : ℝ) ^ 4 / 4 ≤ ∑ i ∈ Finset.range (n + 1), (i : ℝ) ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [ih, hn, sq_nonneg (n : ℝ), pow_nonneg hn 3]

theorem two_pow_mul_factorial_le_factorial_two_mul (n : ℕ) : 2 ^ n * n.factorial ≤ (2 * n).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (2*(n+1)).factorial = (2*n+1+1)*((2*n+1)*(2*n).factorial) := by
      rw [show 2*(n+1) = (2*n+1)+1 by ring, Nat.factorial_succ (2*n+1), Nat.factorial_succ (2*n)]
    rw [h1, pow_succ, Nat.factorial_succ n]
    calc 2^n*2*((n+1)*n.factorial) = (2*(n+1))*(2^n*n.factorial) := by ring
      _ ≤ ((2*n+1+1)*(2*n+1))*(2*n).factorial := Nat.mul_le_mul (by nlinarith) ih
      _ = (2*n+1+1)*((2*n+1)*(2*n).factorial) := by ring

theorem central_binom_le_four_pow (n : ℕ) : (2 * n).choose n ≤ 4 ^ n := by
  have h := Nat.sum_range_choose (2 * n)
  have h2 : (2 * n).choose n ≤ ∑ i ∈ Finset.range (2 * n + 1), (2 * n).choose i :=
    Finset.single_le_sum (f := fun i => (2 * n).choose i) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  rw [h] at h2
  calc (2 * n).choose n ≤ 2 ^ (2 * n) := h2
    _ = 4 ^ n := by rw [pow_mul]; norm_num

theorem convex_combination_sq_le (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t * a + (1 - t) * b) ^ 2 ≤ t * a ^ 2 + (1 - t) * b ^ 2 := by
  have h := mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg (a - b))
  nlinarith [h]

lemma schur_aux_ordered_form (a b c : ℝ) (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a) : 0 ≤ (a - b) ^ 2 * (a + b - c) + c * ((a - c) * (b - c)) := by
  have h1 : 0 ≤ (a - b) ^ 2 * (a + b - c) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have h2 : 0 ≤ c * ((a - c) * (b - c)) :=
    mul_nonneg hc (mul_nonneg (by linarith) (by linarith))
  linarith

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
  have hpos : (0:ℝ) < 1 + x ^ 2 := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

theorem abs_cube_sub_three_mul_le_two (x : ℝ) (h : |x| ≤ 1) : |x ^ 3 - 3 * x| ≤ 2 := by
  rw [abs_le] at h ⊢
  obtain ⟨h1, h2⟩ := h
  constructor
  · nlinarith [mul_nonneg (sq_nonneg (x - 1)) (by linarith : (0:ℝ) ≤ x + 2)]
  · nlinarith [mul_nonneg (sq_nonneg (x + 1)) (by linarith : (0:ℝ) ≤ 2 - x)]

theorem am_gm_three_cube (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  have hs : 0 ≤ a + b + c := by linarith
  nlinarith [mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (c - a)),
    mul_nonneg hc (sq_nonneg (a - b)), mul_nonneg hs (sq_nonneg (a - b)),
    mul_nonneg hs (sq_nonneg (b - c)), mul_nonneg hs (sq_nonneg (c - a))]

theorem sqrt_succ_le_sqrt_add_one (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (x + 1) ≤ Real.sqrt x + 1 := by
  rw [Real.sqrt_le_iff]
  have h := Real.sqrt_nonneg x
  have h2 := Real.sq_sqrt hx
  constructor
  · linarith
  · nlinarith

theorem floor_mul_floor_le_floor_mul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : Int.floor x * Int.floor y ≤ Int.floor (x * y) := by
  apply Int.le_floor.mpr
  push_cast
  have h1 : (0:ℤ) ≤ Int.floor x := Int.floor_nonneg.mpr hx
  have h2 : (0:ℤ) ≤ Int.floor y := Int.floor_nonneg.mpr hy
  have h1' : (0:ℝ) ≤ (Int.floor x : ℝ) := by exact_mod_cast h1
  have h2' : (0:ℝ) ≤ (Int.floor y : ℝ) := by exact_mod_cast h2
  exact mul_le_mul (Int.floor_le x) (Int.floor_le y) h2' hx

theorem sq_sum_sq_three_le_three_mul_fourth (a b c : ℝ) : (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 ≤ 3 * (a ^ 4 + b ^ 4 + c ^ 4) := by
  nlinarith [sq_nonneg (a^2 - b^2), sq_nonneg (b^2 - c^2), sq_nonneg (c^2 - a^2)]

theorem mixed_fourth_le_sum_fourth (a b : ℝ) : a ^ 3 * b + a * b ^ 3 ≤ a ^ 4 + b ^ 4 := by
  have h1 : 0 ≤ a ^ 2 + a * b + b ^ 2 := by
    nlinarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]
  have h2 := mul_nonneg (sq_nonneg (a - b)) h1
  nlinarith [h2]

theorem three_quarters_sq_add_le_sq_add_mul_add_sq (x y : ℝ) : 3 / 4 * (x + y) ^ 2 ≤ x ^ 2 + x * y + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

theorem abs_sum_sub_sum_le_sum_abs_sub (a b : ℕ → ℝ) (n : ℕ) : |∑ i ∈ Finset.range n, a i - ∑ i ∈ Finset.range n, b i| ≤ ∑ i ∈ Finset.range n, |a i - b i| := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

theorem abs_cube_sub_eight_le (x : ℝ) (h : |x - 2| < 1) : |x ^ 3 - 8| ≤ 19 * |x - 2| := by
  have h' := abs_lt.mp h
  obtain ⟨h1, h2⟩ := h'
  have hq : x ^ 2 + 2 * x + 4 ≤ 19 := by nlinarith
  have hq0 : 0 ≤ x ^ 2 + 2 * x + 4 := by nlinarith [sq_nonneg (x + 1)]
  have e : x ^ 3 - 8 = (x - 2) * (x ^ 2 + 2 * x + 4) := by ring
  rw [e, abs_mul, abs_of_nonneg hq0]
  have := mul_le_mul_of_nonneg_left hq (abs_nonneg (x - 2))
  linarith

end Inequalities
