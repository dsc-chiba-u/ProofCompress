import Mathlib

namespace NumberTheory

theorem sq_ne_sq_add_one_nat (n k : ℕ) (hn : 0 < n) : k ^ 2 ≠ n ^ 2 + 1 := by
  intro h
  rcases le_or_gt k n with h1 | h1
  · have := Nat.pow_le_pow_left h1 2
    nlinarith
  · have := Nat.pow_le_pow_left (Nat.succ_le_of_lt h1) 2
    nlinarith

theorem int_emod_bounds (a m : ℤ) (h : 0 < m := by omega) : 0 ≤ a % m ∧ a % m < m :=
  ⟨Int.emod_nonneg _ h.ne', Int.emod_lt_of_pos _ h⟩

lemma sq_mod_eight_aux_xyz (a : ℤ) : a^2 % 8 = 0 ∨ a^2 % 8 = 1 ∨ a^2 % 8 = 4 := by
  obtain ⟨_, _⟩ := int_emod_bounds a 8
  rw [pow_two, Int.mul_emod]
  interval_cases a % 8 <;> simp

theorem sum_three_squares_mod_eight_ne_seven (a b c : ℤ) : (a ^ 2 + b ^ 2 + c ^ 2) % 8 ≠ 7 := by
  have := sq_mod_eight_aux_xyz a
  have := sq_mod_eight_aux_xyz b
  have := sq_mod_eight_aux_xyz c
  omega

theorem square_last_digit_excluded (n : ℕ) : n ^ 2 % 10 ≠ 2 ∧ n ^ 2 % 10 ≠ 3 ∧ n ^ 2 % 10 ≠ 7 ∧ n ^ 2 % 10 ≠ 8 := by
  rw [Nat.pow_mod]
  have : n % 10 < 10 := by omega
  interval_cases n % 10 <;> decide

theorem prime_seven_thousand_nine_hundred_nineteen : Nat.Prime 7919 := by
  norm_num

theorem sq_add_sq_add_prod_sq (n : ℤ) : n ^ 2 + (n + 1) ^ 2 + (n * (n + 1)) ^ 2 = (n ^ 2 + n + 1) ^ 2 := by
  ring

theorem coprime_two_pow_add_one_sub_one (n : ℕ) (hn : 0 < n) : Nat.Coprime (2 ^ n + 1) (2 ^ n - 1) := by
  have h2 : 2 ∣ 2^n := dvd_pow_self 2 hn.ne'
  have hpos : 1 ≤ 2^n := Nat.one_le_two_pow
  rw [show 2^n+1 = 2 + (2^n-1) by omega, Nat.coprime_add_self_left, Nat.coprime_two_left, Nat.odd_iff]
  omega

theorem prime_dvd_sq_add_sq_of_mod_four_eq_three (p : ℕ) (hp : p.Prime) (h4 : p % 4 = 3) (a b : ℤ) (h : (p : ℤ) ∣ a ^ 2 + b ^ 2) : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  haveI := Fact.mk hp
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
  push_cast at h
  constructor <;> by_contra hc
  · exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq hc (y := (b : ZMod p)) (by linear_combination h) h4
  · exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hc (x := (a : ZMod p)) (by linear_combination h) h4

theorem fermat_number_five_dvd_641 : 641 ∣ 2 ^ (2 ^ 5) + 1 := by
  norm_num

theorem six_dvd_cube_add_eleven_mul (n : ℤ) : 6 ∣ n ^ 3 + 11 * n := by
  rw [Int.dvd_iff_emod_eq_zero]
  obtain ⟨_, _⟩ := int_emod_bounds n 6
  interval_cases h : n % 6 <;> simp [pow_succ, Int.add_emod, Int.mul_emod, h]

theorem sum_proper_divisors_28 : ∑ i ∈ Nat.properDivisors 28, i = 28 := by decide +kernel

theorem eleven_dvd_three_pow_five_mul_sub_one (n : ℕ) : (11 : ℤ) ∣ 3 ^ (5 * n) - 1 := by
  rw [pow_mul]
  simpa using (show (11:ℤ) ∣ 3^5 - 1 by norm_num).trans (sub_dvd_pow_sub_pow _ 1 n)

theorem carmichael_561 : ¬ Nat.Prime 561 ∧ 5 ^ 560 % 561 = 1 := by norm_num; decide +kernel

theorem not_prime_forty_one_poly : ¬ Nat.Prime (41 ^ 2 + 41 + 41) := by
  norm_num

theorem coprime_pow_pow_iff (a b m n : ℕ) (hm : 0 < m) (hn : 0 < n) : Nat.Coprime (a ^ m) (b ^ n) ↔ Nat.Coprime a b := by simp [hm, hn]

theorem thirteen_dvd_three_pow_three_mul_sub_one (n : ℕ) : (13 : ℤ) ∣ 3 ^ (3 * n) - 1 := by
  rw [pow_mul]
  exact dvd_trans (by norm_num) (sub_one_dvd_pow_sub_one _ n)

theorem prime_mod_four_one_or_three (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p % 4 = 1 ∨ p % 4 = 3 := by have := hp.eq_two_or_odd; omega

theorem sq_mod_three_zero_or_one (n : ℤ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h|h|h <;> simp [pow_two, Int.mul_emod, h]

theorem no_sq_eq_neg_one_zmod_eleven : ¬ ∃ x : ZMod 11, x ^ 2 = -1 := by decide

theorem four_pow_mod_three (n : ℕ) : 4 ^ n % 3 = 1 := by simp [Nat.pow_mod]

lemma sq_mod_five_aux_qq (n : ℤ) : n ^ 2 % 5 = 0 ∨ n ^ 2 % 5 = 1 ∨ n ^ 2 % 5 = 4 := by
  rcases (by omega : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4) with h|h|h|h|h <;> simp [pow_two, Int.mul_emod, h]

theorem sq_ne_five_mul_add_two : ¬ ∃ x y : ℤ, x ^ 2 = 5 * y + 2 := by
  rintro ⟨x, y, h⟩
  have h1 := sq_mod_five_aux_qq x
  omega

theorem not_three_dvd_sq_add_self_add_two (n : ℤ) : ¬ (3 : ℤ) ∣ n ^ 2 + n + 2 := by
  obtain h|h|h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  all_goals intro hd; rw [Int.dvd_iff_emod_eq_zero] at hd; simp [pow_two, Int.add_emod, Int.mul_emod, h] at hd

theorem chicken_mcnugget_three_five (n : ℕ) (h : 8 ≤ n) : ∃ a b : ℕ, 3 * a + 5 * b = n := ⟨(n - 5 * (2 * n % 3)) / 3, 2 * n % 3, by omega⟩

theorem linear_congruence_seven_mul_mod_ten (x : ℤ) : 7 * x ≡ 1 [ZMOD 10] ↔ x ≡ 3 [ZMOD 10] := by
  unfold Int.ModEq
  omega

theorem card_filter_dvd_Icc (n d : ℕ) : (Finset.filter (fun k => d ∣ k) (Finset.Icc 1 n)).card = n / d := Nat.Ioc_filter_dvd_card_eq_div n d

theorem minFac_ninety_one : Nat.minFac 91 = 7 := by norm_num

theorem mul_succ_ne_sq (n k : ℕ) (hn : 0 < n) : n * (n + 1) ≠ k ^ 2 := by
  intro h
  have h1 : n < k := by
    by_contra! hk
    have := Nat.pow_le_pow_left hk 2
    nlinarith
  have h2 : k < n + 1 := by
    by_contra! hk
    have := Nat.pow_le_pow_left hk 2
    nlinarith
  omega

lemma sq_mod_four_aux_zz (x : ℤ) : (x % 2 = 0 ∧ x^2 % 4 = 0) ∨ (x % 2 = 1 ∧ x^2 % 4 = 1) := by
  obtain ⟨_, _⟩ := int_emod_bounds x 4
  interval_cases h : x % 4 <;> simp [pow_two, Int.mul_emod, h] <;> omega

theorem four_dvd_sq_add_sq_imp_even (a b : ℤ) (h : (4 : ℤ) ∣ a ^ 2 + b ^ 2) : Even a ∧ Even b := by
  have ha := sq_mod_four_aux_zz a
  have hb := sq_mod_four_aux_zz b
  rw [Int.even_iff, Int.even_iff]
  omega

theorem card_divisors_thirty_six : (Nat.divisors 36).card = 9 := rfl

theorem gcd_add_two_mul_dvd_three (a b : ℕ) (h : Nat.Coprime a b) : Nat.gcd (a + 2 * b) (2 * a + b) ∣ 3 := by
  have h1 := Nat.gcd_dvd_left (a + 2 * b) (2 * a + b)
  have h2 := Nat.gcd_dvd_right (a + 2 * b) (2 * a + b)
  have h3 : _ ∣ 3 * a := (Nat.dvd_add_right h1).mp (by rw [show a + 2 * b + 3 * a = 2 * (2 * a + b) by ring]; exact h2.mul_left 2)
  have h4 : _ ∣ 3 * b := (Nat.dvd_add_right h2).mp (by rw [show 2 * a + b + 3 * b = 2 * (a + 2 * b) by ring]; exact h1.mul_left 2)
  have h5 := Nat.dvd_gcd h3 h4
  rwa [Nat.gcd_mul_left, h.gcd_eq_one, mul_one] at h5

theorem sum_divisors_thirty_six : ∑ d ∈ Nat.divisors 36, d = 91 := rfl

lemma cube_mod_nine_aux_qq (a : ℤ) : a^3 % 9 = 0 ∨ a^3 % 9 = 1 ∨ a^3 % 9 = 8 := by
  rcases (by omega : a % 9 = 0 ∨ a % 9 = 1 ∨ a % 9 = 2 ∨ a % 9 = 3 ∨ a % 9 = 4 ∨ a % 9 = 5 ∨ a % 9 = 6 ∨ a % 9 = 7 ∨ a % 9 = 8) with h|h|h|h|h|h|h|h|h <;> simp [pow_succ, Int.mul_emod, h]

theorem sum_three_cubes_mod_nine_ne_four_five (a b c : ℤ) : (a ^ 3 + b ^ 3 + c ^ 3) % 9 ≠ 4 ∧ (a ^ 3 + b ^ 3 + c ^ 3) % 9 ≠ 5 := by
  have := cube_mod_nine_aux_qq a
  have := cube_mod_nine_aux_qq b
  have := cube_mod_nine_aux_qq c
  omega

theorem coprime_two_pow_of_odd (k m : ℕ) (h : Odd m) : Nat.Coprime (2 ^ k) m := (Nat.coprime_two_left.2 h).pow_left k

end NumberTheory
