import Mathlib

namespace Inequalities

theorem am_gm_two_sqrt (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a * b) ≤ (a + b) / 2 := by rw [Real.sqrt_le_iff]; constructor <;> nlinarith [sq_nonneg (a - b)]

theorem abs_mul_le_half_sq_add_sq (a b : ℝ) : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a + b), sq_nonneg (a - b)]

theorem div_one_add_sq_le_half (x : ℝ) : x / (1 + x ^ 2) ≤ 1 / 2 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x - 1)]

theorem add_mul_inv_add_inv_ge_four (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 ≤ (a + b) * (1 / a + 1 / b) := by
  rw [div_add_div _ _ ha.ne' hb.ne', mul_div_assoc', le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a - b)]

theorem nesbitt_inequality (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 / 2 ≤ a / (b + c) + b / (a + c) + c / (a + b) := by
  rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (add_pos ha hb).le (sq_nonneg (a - b)), mul_nonneg (add_pos hb hc).le (sq_nonneg (b - c)), mul_nonneg (add_pos ha hc).le (sq_nonneg (a - c))]

theorem cube_add_ge_mixed (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b + a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by
  nlinarith [sq_nonneg (a - b)]

theorem exp_le_inv_one_sub (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le, Real.exp_pos x, (by simp [← Real.exp_add] : Real.exp x * Real.exp (-x) = 1)]

theorem pow_succ_le_pow_of_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : x ^ (n + 1) ≤ x ^ n := pow_le_pow_of_le_one h0 h1 n.le_succ

theorem abs_sin_add_cos_le_sqrt_two (x : ℝ) : |Real.sin x + Real.cos x| ≤ Real.sqrt 2 := by
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (Real.sin x - Real.cos x), Real.sin_sq_add_cos_sq x]

theorem sqrt_le_half_add_one (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ≤ (x + 1) / 2 := by nlinarith [sq_nonneg (Real.sqrt x - 1), Real.sq_sqrt hx]

theorem min_le_midpoint_le_max (a b : ℝ) : min a b ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ max a b := ⟨by linarith [min_le_left a b, min_le_right a b], by linarith [le_max_left a b, le_max_right a b]⟩

theorem titu_two_terms (a b x y : ℝ) (hx : 0 < x) (hy : 0 < y) : (a + b) ^ 2 / (x + y) ≤ a ^ 2 / x + b ^ 2 / y := by
  rw [div_add_div _ _ hx.ne' hy.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (a*y - b*x)]

theorem two_mul_abs_le_abs_add_add_abs_sub (a b : ℝ) : 2 * |a| ≤ |a + b| + |a - b| := by
  rw [← abs_two, ← abs_mul]
  convert abs_add_le (a + b) (a - b) using 2
  ring

theorem nat_fib_succ_le_two_mul_fib (n : ℕ) (hn : 1 ≤ n) : Nat.fib (n + 1) ≤ 2 * Nat.fib n := by
  obtain _ | m := n
  · omega
  rw [Nat.fib_add_two]
  have : Nat.fib m ≤ Nat.fib (m + 1) := Nat.fib_mono (by omega)
  omega

theorem sum_mul_le_sum_sq (x y z : ℝ) : x * y + y * z + z * x ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]

theorem three_mul_prod_le_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 3 * a * b * c ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sub_nonneg.2 (sum_mul_le_sum_sq a b c))]

theorem nat_sum_two_pow_lt (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := by
  induction n <;> simp_all [Finset.sum_range_succ, pow_succ] <;> omega

theorem sqrt_succ_sub_sqrt_le (x : ℝ) (hx : 0 < x) : Real.sqrt (x + 1) - Real.sqrt x ≤ 1 / (2 * Real.sqrt x) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (√(x + 1) - √x), Real.sq_sqrt hx.le, Real.sq_sqrt (by positivity : 0 ≤ x + 1)]

theorem quad_discriminant_le (a b c : ℝ) (ha : 0 < a) (h : ∀ x : ℝ, 0 ≤ a * x ^ 2 + b * x + c) : b ^ 2 ≤ 4 * a * c := by
  have := discrim_le_zero (a := a) (b := b) (c := c) fun x => by nlinarith [h x]
  rw [discrim] at this
  linarith

theorem one_sub_pow_le_inv_one_add_mul (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : (1 - x) ^ n ≤ 1 / (1 + (n : ℝ) * x) := by
  rw [le_div_iff₀ (by positivity)]
  calc _ ≤ (1-x)^n*(1+x)^n :=
        mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith) n) (pow_nonneg (by linarith) n)
    _ = (1-x^2)^n := by
        rw [← mul_pow]
        congr 1
        ring
    _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)

theorem nat_mul_succ_div_two_le_sq (n : ℕ) : n * (n + 1) / 2 ≤ n ^ 2 := Nat.div_le_of_le_mul (by rcases n with _ | k; simp; nlinarith [Nat.zero_le (k * k)])

theorem nat_sq_le_factorial (n : ℕ) (h : 4 ≤ n) : n ^ 2 ≤ n.factorial := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ]
    nlinarith [Nat.mul_le_mul_left (n+1) ((by nlinarith : n + 1 ≤ n ^ 2).trans ih)]

theorem two_le_exp_add_exp_neg (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]

theorem mul_mul_sum_le_fourth_pow_sum (a b c : ℝ) : a * b * c * (a + b + c) ≤ a ^ 4 + b ^ 4 + c ^ 4 := by
  nlinarith [sum_mul_le_sum_sq (a*b) (b*c) (c*a), sum_mul_le_sum_sq (a^2) (b^2) (c^2)]

theorem min_le_sqrt_mul_le_max (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : min a b ≤ Real.sqrt (a * b) ∧ Real.sqrt (a * b) ≤ max a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact ⟨(Real.sqrt_sq ha).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith)), (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hb)⟩
  · rw [min_eq_right h, max_eq_left h]
    exact ⟨(Real.sqrt_sq hb).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith)), (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq ha)⟩

theorem nat_two_pow_le_central_binom (n : ℕ) : 2 ^ n ≤ (2 * n).choose n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.centralBinom_eq_two_mul_choose] at *
    have h := Nat.succ_mul_centralBinom_succ n
    have h2 : (n+1) * (2 * n.centralBinom) ≤ (n+1) * (n+1).centralBinom := by
      nlinarith
    have := Nat.le_of_mul_le_mul_left h2 n.succ_pos
    rw [pow_succ]
    omega

theorem nat_two_mul_fib_le_fib_add_two (n : ℕ) : 2 * Nat.fib n ≤ Nat.fib (n + 2) := by rw [Nat.fib_add_two]; have := Nat.fib_mono (n.le_add_right 1); omega

theorem sum_geom_half_le_two (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i ≤ 2 := sum_geometric_two_le n

theorem sq_card_le_sum_mul_sum_inv (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (n : ℕ) : (n : ℝ) ^ 2 ≤ (∑ i ∈ Finset.range n, a i) * ∑ i ∈ Finset.range n, 1 / a i := by
  have e1 : ∀ i, Real.sqrt (a i) * (1 / Real.sqrt (a i)) = 1 :=
    fun i => mul_one_div_cancel (Real.sqrt_pos.2 (ha i)).ne'
  have e2 : ∀ i, Real.sqrt (a i) ^ 2 = a i := fun i => Real.sq_sqrt (ha i).le
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun i => Real.sqrt (a i)) (fun i => 1 / Real.sqrt (a i))
  simpa only [div_pow, one_pow, e1, e2, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using h

theorem sum_mul_sum_sq_le_three_mul_sum_cube (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) ≤ 3 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (a-c)]

theorem sqrt_le_half_sqrt_add_div (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) : Real.sqrt a ≤ Real.sqrt b / 2 + a / (2 * Real.sqrt b) := by
  have hs := Real.sqrt_pos.2 hb
  have h : 2 * Real.sqrt b * (a / (2 * Real.sqrt b)) = a := by field_simp
  nlinarith [sq_nonneg (Real.sqrt b - Real.sqrt a), Real.sq_sqrt ha]

theorem int_floor_add_le_add_floor_add_one (x y : ℝ) : ⌊x + y⌋ ≤ ⌊x⌋ + ⌊y⌋ + 1 := by linarith [Int.le_floor_add_floor x y]

theorem nat_choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2 ^ n := by exact Nat.choose_le_two_pow ..

theorem nat_one_add_mul_le_one_add_pow (x n : ℕ) : 1 + n * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    nlinarith [Nat.zero_le (k*x*x), Nat.zero_le x]

theorem rearrangement_two_terms (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : a * d + b * c ≤ a * c + b * d := by nlinarith

theorem two_mul_sum_le_sum_sq_add_three (a b c : ℝ) : 2 * (a + b + c) ≤ a ^ 2 + b ^ 2 + c ^ 2 + 3 := by
  nlinarith [sum_mul_le_sum_sq a 1 1, sum_mul_le_sum_sq b 1 1, sum_mul_le_sum_sq c 1 1]

theorem int_floor_add_floor_le_floor_add (x y : ℝ) : Int.floor x + Int.floor y ≤ Int.floor (x + y) := Int.le_floor_add x y

theorem abs_sin_sub_sin_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  have h1 := @Real.abs_sin_le_abs ((x - y) / 2)
  have h2 := Real.abs_cos_le_one ((x + y) / 2)
  have h3 : |(x - y) / 2| = |x - y| / 2 := by rw [abs_div, abs_two]
  rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_two]
  have h5 := mul_nonneg (sub_nonneg.mpr h2) (abs_nonneg (Real.sin ((x - y) / 2)))
  nlinarith [abs_nonneg (Real.sin ((x - y) / 2)), abs_nonneg (Real.cos ((x + y) / 2))]

theorem nine_le_one_add_inv_mul_of_add_eq_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + b = 1) : 9 ≤ (1 + 1 / a) * (1 + 1 / b) := by
  rw [one_add_div ha.ne', one_add_div hb.ne', div_mul_div_comm, le_div_iff₀ (mul_pos ha hb)]
  nlinarith [sq_nonneg (a - b)]

theorem third_le_sum_sq_of_sum_eq_one (a b c : ℝ) (h : a + b + c = 1) : 1 / 3 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

theorem abs_div_one_add_sq_le_half (x : ℝ) : |x / (1 + x ^ 2)| ≤ 1 / 2 := by
  rw [abs_div, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x, le_abs_self (1 + x^2)]

theorem exp_one_mul_le_exp (x : ℝ) : Real.exp 1 * x ≤ Real.exp x := by
  have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x - 1)) (Real.exp_pos 1).le
  rwa [sub_add_cancel, ← Real.exp_add, add_sub_cancel] at this

theorem sq_le_exp_of_nonneg (x : ℝ) (hx : 0 ≤ x) : x ^ 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  nlinarith [mul_nonneg hx (sq_nonneg (x - 3/2))]

theorem nat_sum_pow_le_pow_succ (n k : ℕ) : ∑ i ∈ Finset.range n, i ^ k ≤ n ^ (k + 1) := (Finset.sum_le_card_nsmul (Finset.range n) (· ^ k) (n ^ k) fun i hi => Nat.pow_le_pow_left (Finset.mem_range.mp hi).le k).trans (by simp [pow_succ'])

theorem nat_fib_le_factorial (n : ℕ) : Nat.fib n ≤ n.factorial := by
  have h : ∀ n : ℕ, Nat.fib n ≤ n.factorial ∧ Nat.fib (n+1) ≤ (n+1).factorial := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      show Nat.fib (k+2) ≤ (k+2).factorial
      have h1 := ih.1
      have h2 := ih.2
      rw [Nat.fib_add_two, Nat.factorial_succ (k+1)]
      rw [Nat.factorial_succ k] at h2 ⊢
      nlinarith [Nat.zero_le (k * (k+2) * k.factorial)]
  exact (h n).1

theorem nat_choose_le_factorial (n k : ℕ) : n.choose k ≤ n.factorial := by
  by_cases h : k ≤ n
  · exact Nat.le_of_dvd (Nat.factorial_pos n) ((dvd_mul_right _ _).trans (Dvd.intro _ (Nat.choose_mul_factorial_mul_factorial h)))
  · simp [Nat.choose_eq_zero_of_lt (not_le.mp h)]

theorem nat_two_pow_add_two_pow_le (a b : ℕ) : 2 ^ a + 2 ^ b ≤ 2 ^ (a + b) + 1 := by
  have hx := @Nat.one_le_two_pow a
  have hy := @Nat.one_le_two_pow b
  rw [pow_add]
  generalize 2 ^ a = x at *
  generalize 2 ^ b = y at *
  nlinarith

theorem exp_neg_le_one_sub_half (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp (-x) ≤ 1 - x / 2 := by
  have hm : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add]; simp
  refine le_of_mul_le_mul_right ?_ (Real.exp_pos x)
  rw [hm]
  nlinarith [mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg h0) (by linarith : (0:ℝ) ≤ 1 - x/2), mul_nonneg h0 (mul_nonneg (sub_nonneg.2 h1) (by linarith : (0:ℝ) ≤ 1 + x))]

theorem prod_le_one_twenty_seventh_of_sum_eq_one (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) : a * b * c ≤ 1 / 27 := by
  obtain rfl : c = 1 - a - b := by linarith
  nlinarith [mul_nonneg ha (sq_nonneg (b - (1 - a - b))), mul_nonneg hb (sq_nonneg (1 - a - b - a)), mul_nonneg hc (sq_nonneg (a - b)), sq_nonneg (a - b), sq_nonneg (b - (1 - a - b)), sq_nonneg (1 - a - b - a)]

theorem one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  linarith [Real.exp_one_lt_d9]

theorem add_inv_le_div_sq_add_div_sq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 1 / a + 1 / b ≤ a / b ^ 2 + b / a ^ 2 := by
  have h : a / b ^ 2 + b / a ^ 2 - (1 / a + 1 / b) = (a + b) * (a - b) ^ 2 / (a ^ 2 * b ^ 2) := by
    field_simp
    ring
  rw [← sub_nonneg, h]
  positivity

theorem abs_abs_sub_abs_le_abs_add (a b : ℝ) : |(|a| - |b|)| ≤ |a + b| := by simpa using abs_abs_sub_abs_le_abs_sub a (-b)

theorem cube_add_le_four_mul_cube_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  nlinarith [sq_nonneg (a - b)]

theorem le_exp_sub_one (x : ℝ) : x ≤ Real.exp (x - 1) := by linarith [Real.add_one_le_exp (x - 1)]

theorem quarter_le_sum_sq_four_of_sum_eq_one (a b c d : ℝ) (h : a + b + c + d = 1) : 1 / 4 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (c - d), sq_nonneg (a + b - c - d)]

theorem nat_sum_succ_le_sq (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) ≤ n ^ 2 := by induction n <;> simp [Finset.sum_range_succ] <;> nlinarith

theorem cube_div_three_sub_sq_div_two_le_sum_sq (n : ℕ) : (n : ℝ) ^ 3 / 3 - (n : ℝ) ^ 2 / 2 ≤ ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith

theorem cube_convex_combination (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t * a + (1 - t) * b) ^ 3 ≤ t * a ^ 3 + (1 - t) * b ^ 3 := by
  have hs : 0 ≤ 1 - t := sub_nonneg.2 h1
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg h0 hs) (sq_nonneg (a - b))) (add_nonneg (mul_nonneg h0 (by linarith : (0:ℝ) ≤ 2 * a + b)) (mul_nonneg hs (by linarith : (0:ℝ) ≤ a + 2 * b)))]

theorem abs_sub_le_one_sub_mul_of_abs_le_one (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a - b| ≤ 1 - a * b := by
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

theorem one_add_add_sq_add_cube_le_exp (x : ℝ) (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem log_two_bounds : 69 / 100 < Real.log 2 ∧ Real.log 2 < 7 / 10 := by constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem one_add_inv_pow_lt_three (n : ℕ) (hn : 1 ≤ n) : (1 + 1 / (n : ℝ)) ^ n < 3 := by
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc (1 + 1/(n:ℝ))^n ≤ (Real.exp (1/(n:ℝ)))^n :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1/(n:ℝ))]) n
    _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_one_div_cancel hn']
    _ < 3 := by linarith [Real.exp_one_lt_d9]

theorem nat_add_le_mul_add_one (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ a * b + 1 := by nlinarith

theorem nat_two_pow_lt_factorial (n : ℕ) (h : 4 ≤ n) : 2 ^ n < n.factorial := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ, Nat.factorial_succ]
    nlinarith [Nat.factorial_pos n]

theorem nat_sum_succ_le_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have := Nat.lt_two_pow_self (n := k)
    omega

end Inequalities
