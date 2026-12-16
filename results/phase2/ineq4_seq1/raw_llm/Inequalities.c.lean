import Mathlib

namespace Inequalities

theorem sqrt_one_add_le_one_add_half (x : ℝ) (hx : -1 ≤ x) : Real.sqrt (1 + x) ≤ 1 + x / 2 := by
  rw [Real.sqrt_le_iff]
  constructor
  · linarith
  · nlinarith [sq_nonneg x]

theorem int_le_add_one_of_cast_lt_add_two (m n : ℤ) (h : (m : ℝ) < n + 2) : m ≤ n + 1 := by
  have : m < n + 2 := by exact_mod_cast h
  omega

theorem nat_add_div_le_div_add_div_add_one (a b c : ℕ) (hc : 0 < c) : (a + b) / c ≤ a / c + b / c + 1 := by
  exact_mod_cast int_le_add_one_of_cast_lt_add_two ((a + b) / c : ℕ) ((a / c + b / c : ℕ)) (by rw [Nat.add_div hc]; split <;> push_cast <;> linarith)

theorem inv_two_mul_sqrt_succ_le_sqrt_succ_sub_sqrt (x : ℝ) (hx : 0 ≤ x) : 1 / (2 * Real.sqrt (x + 1)) ≤ Real.sqrt (x + 1) - Real.sqrt x := by
  have ha2 : Real.sqrt (x+1)^2 = x+1 := Real.sq_sqrt (by linarith)
  have hb2 : Real.sqrt x ^2 = x := Real.sq_sqrt hx
  have ha : 0 < Real.sqrt (x+1) := Real.sqrt_pos.mpr (by linarith)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt (x+1) - Real.sqrt x)]

theorem sum_inv_succ_le_card (n : ℕ) : ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ≤ (n : ℝ) := by
  have h := Finset.sum_le_card_nsmul (Finset.range n) (fun i : ℕ => 1 / ((i : ℝ) + 1)) 1 (by
    intro i _
    rw [div_le_one (by positivity)]
    have : (0:ℝ) ≤ i := Nat.cast_nonneg i
    linarith)
  simpa using h

theorem add_cube_le_four_mul_sum_cubes (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

theorem fib_add_three_le_three_mul_fib_succ (n : ℕ) : Nat.fib (n + 3) ≤ 3 * Nat.fib (n + 1) := by
  have h1 : Nat.fib (n+3) = Nat.fib (n+1) + Nat.fib (n+2) := Nat.fib_add_two
  have h2 : Nat.fib (n+2) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
  have h3 : Nat.fib n ≤ Nat.fib (n+1) := Nat.fib_mono (Nat.le_succ n)
  omega

theorem factorial_le_pow_self (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    calc (k+1).factorial = (k+1) * k.factorial := Nat.factorial_succ k
      _ ≤ (k+1) * (k+1)^k := Nat.mul_le_mul_left _ (ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) k))
      _ = (k+1)^(k+1) := (pow_succ' _ _).symm

theorem ceil_add_ceil_le_ceil_add_add_one (x y : ℝ) : ⌈x⌉ + ⌈y⌉ ≤ ⌈x + y⌉ + 1 := int_le_add_one_of_cast_lt_add_two _ _ (by push_cast; linarith [Int.ceil_lt_add_one x, Int.ceil_lt_add_one y, Int.le_ceil (x + y)])

theorem prod_one_add_le_exp_sum_gen {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) : ∏ i ∈ s, (1 + f i) ≤ Real.exp (∑ i ∈ s, f i) := by
  rw [Real.exp_sum]
  first
  | exact Finset.prod_le_prod₀ (fun i hi => by linarith [hf i hi]) (fun i _ => by linarith [Real.add_one_le_exp (f i)])
  | (gcongr with i hi; all_goals linarith [hf i hi, Real.add_one_le_exp (f i)])

theorem prod_one_add_le_exp_sum (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) : ∏ i ∈ Finset.range n, (1 + f i) ≤ Real.exp (∑ i ∈ Finset.range n, f i) := prod_one_add_le_exp_sum_gen _ f (fun i _ => hf i)

theorem G (x a : ℝ) : x * Real.exp (-a) ≤ Real.exp (x - 1 - a) := by
  rw [sub_eq_add_neg (x - 1), Real.exp_add]
  gcongr
  linarith [Real.add_one_le_exp (x - 1)]

theorem mul_exp_neg_le_exp_neg_one (x : ℝ) : x * Real.exp (-x) ≤ Real.exp (-1) := by
  simpa using G x x

theorem half_pow_le_inv_succ (n : ℕ) : (1 / 2 : ℝ) ^ n ≤ 1 / ((n : ℝ) + 1) := by
  have h : ∀ m : ℕ, (m : ℝ) + 1 ≤ 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      push_cast
      have : (0:ℝ) ≤ k := Nat.cast_nonneg k
      linarith
  rw [one_div_pow]
  apply one_div_le_one_div_of_le
  · positivity
  · exact h n

theorem pairwise_sum_le_third_of_add_eq_one (a b c : ℝ) (h : a + b + c = 1) : a * b + b * c + c * a ≤ 1 / 3 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem sqrt_sq_add_one_le_abs_add_one (x : ℝ) : Real.sqrt (x ^ 2 + 1) ≤ |x| + 1 := by
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith [sq_abs x, abs_nonneg x]

theorem mul_add_add_le_sq_add_sq_add_one (x y : ℝ) : x * y + x + y ≤ x ^ 2 + y ^ 2 + 1 := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x - 1), sq_nonneg (y - 1)]

theorem one_add_add_sq_div_two_le_exp (x : ℝ) (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  exact Real.quadratic_le_exp_of_nonneg hx

theorem one_add_inv_pow_lt_three (n : ℕ) (h : 1 ≤ n) : (1 + 1 / (n : ℝ)) ^ n < 3 := by
  have hn : (0:ℝ) < (n:ℝ) := Nat.cast_pos.mpr h
  have := prod_one_add_le_exp_sum_gen (Finset.range n) (fun _ => 1 / (n:ℝ)) (fun _ _ => by positivity)
  simp only [Finset.prod_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  rw [mul_one_div_cancel hn.ne'] at this
  linarith [Real.exp_one_lt_d9]

theorem cube_le_sq_of_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ^ 3 ≤ x ^ 2 := by
  nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h1)]

theorem four_div_add_le_inv_add_inv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 / (a + b) ≤ 1 / a + 1 / b := by
  rw [div_add_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (a - b)]

theorem two_le_div_add_div (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 ≤ a / b + b / a := by
  rw [div_add_div _ _ hb.ne' ha.ne', le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a - b)]

theorem self_le_exp_sub_one (x : ℝ) : x ≤ Real.exp (x - 1) := by
  simpa using G x 0

theorem rearrangement_two_terms (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) : a * d + b * c ≤ a * c + b * d := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)]

lemma sum_inv_mul_succ_eq_aux (n : ℕ) : ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = 1 - 1 / ((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : (k:ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k:ℝ) + 2 ≠ 0 := by positivity
    have h3 : (k:ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp <;> ring

theorem sum_inv_mul_succ_lt_one (n : ℕ) : ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) < 1 := by
  rw [sum_inv_mul_succ_eq_aux]
  have : 0 < 1 / ((n:ℝ)+1) := by positivity
  linarith

theorem sqrt_sq_add_sq_le_abs_add_abs (x y : ℝ) : Real.sqrt (x ^ 2 + y ^ 2) ≤ |x| + |y| := by
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith [sq_abs x, sq_abs y, mul_nonneg (abs_nonneg x) (abs_nonneg y)]

theorem sq_mul_one_sub_sq_le_sixteenth (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : (x * (1 - x)) ^ 2 ≤ 1 / 16 := by
  have h2 : 0 ≤ x * (1 - x) := mul_nonneg h0 (by linarith)
  have h3 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1/2)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h3) (add_nonneg h2 (by norm_num : (0:ℝ) ≤ 1/4))]

theorem two_sub_le_inv (x : ℝ) (hx : 0 < x) : 2 - x ≤ 1 / x := by
  rw [le_div_iff₀ hx]
  nlinarith [sq_nonneg (x - 1)]

theorem two_mul_sub_le_sq_div (a b : ℝ) (hb : 0 < b) : 2 * a - b ≤ a ^ 2 / b := by
  rw [le_div_iff₀ hb]
  nlinarith [sq_nonneg (a - b)]

theorem five_mul_le_two_pow_of_five_le (n : ℕ) (h : 5 ≤ n) : 5 * n ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    omega

theorem three_mul_sub_two_mul_le_cube_div_sq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) : 3 * a - 2 * b ≤ a ^ 3 / b ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg (a - b)) (by positivity : 0 ≤ a + 2 * b)]

lemma one_add_pow_mul_one_sub_le_one_aux (x : ℝ) (hx : 0 ≤ x) : ∀ n : ℕ, (n : ℝ) * x < 1 → (1 + x) ^ n * (1 - (n : ℝ) * x) ≤ 1 := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ k ih =>
    intro h
    push_cast at h ⊢
    have hk0 : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
    have hk : (k:ℝ) * x < 1 := by nlinarith
    have h1 := ih hk
    have hp : 0 ≤ (1 + x) ^ k := by positivity
    calc (1 + x) ^ (k+1) * (1 - ((k:ℝ) + 1) * x)
        = (1 + x) ^ k * ((1 + x) * (1 - ((k:ℝ) + 1) * x)) := by ring
      _ ≤ (1 + x) ^ k * (1 - (k:ℝ) * x) :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (mul_nonneg hk0 hx) hx, mul_nonneg hx hx]) hp
      _ ≤ 1 := h1

theorem one_add_pow_le_inv_one_sub_mul_nat (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (h : (n : ℝ) * x < 1) : (1 + x) ^ n ≤ 1 / (1 - (n : ℝ) * x) := by
  have h1 := one_add_pow_mul_one_sub_le_one_aux x hx n h
  rw [le_div_iff₀ (by linarith)]
  exact h1

theorem cube_mul_one_sub_le_27_div_256 (x : ℝ) : x ^ 3 * (1 - x) ≤ 27 / 256 := by
  have hq : 0 ≤ x ^ 2 + x / 2 + 3 / 16 := by nlinarith [sq_nonneg (x + 1/4)]
  nlinarith [mul_nonneg (sq_nonneg (x - 3/4)) hq]

theorem exp_neg_le_inv_one_add (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  have h := Real.add_one_le_exp x
  rw [Real.exp_neg, one_div]
  apply inv_anti₀
  · linarith
  · linarith

theorem sum_range_factorial_le_factorial (n : ℕ) : ∑ i ∈ Finset.range n, i.factorial ≤ n.factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have h1 : 1 ≤ k := hk
      nlinarith [ih, Nat.factorial_pos k]

end Inequalities
