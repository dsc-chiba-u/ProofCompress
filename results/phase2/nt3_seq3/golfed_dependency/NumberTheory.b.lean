import Mathlib

namespace NumberTheory

theorem sum_proper_divisors_28 : ∑ i ∈ Nat.properDivisors 28, i = 28 := rfl

theorem gcd_add_two_mul_dvd_three (a b : ℕ) (h : Nat.Coprime a b) : Nat.gcd (a + 2 * b) (2 * a + b) ∣ 3 := by
  have h1 := Nat.gcd_dvd_left (a + 2 * b) (2 * a + b)
  have h2 := Nat.gcd_dvd_right (a + 2 * b) (2 * a + b)
  have h6 := Nat.dvd_gcd
    ((Nat.dvd_add_right h1).mp (by rw [show a + 2 * b + 3 * a = 2 * (2 * a + b) by ring]; exact h2.mul_left 2 : _ ∣ a + 2 * b + 3 * a))
    ((Nat.dvd_add_right h2).mp (by rw [show 2 * a + b + 3 * b = 2 * (a + 2 * b) by ring]; exact h1.mul_left 2 : _ ∣ 2 * a + b + 3 * b))
  rwa [Nat.gcd_mul_left, h.gcd_eq_one, mul_one] at h6

theorem pow_emod_rep (a m : ℤ) (hm : 0 < m := by norm_num) :
    ∃ r, 0 ≤ r ∧ r < m ∧ ∀ k, a ^ k % m = r ^ k % m :=
  ⟨a % m, a.emod_nonneg hm.ne', a.emod_lt_of_pos hm,
    fun k => ((Int.mod_modEq a m).pow k).symm⟩

lemma cube_mod_nine_aux (a : ℤ) : a ^ 3 % 9 = 0 ∨ a ^ 3 % 9 = 1 ∨ a ^ 3 % 9 = 8 := by
  obtain ⟨r, h0, h1, h⟩ := pow_emod_rep a 9
  interval_cases r <;> norm_num [h]

theorem sum_three_cubes_mod_nine_ne_four_five (a b c : ℤ) : (a ^ 3 + b ^ 3 + c ^ 3) % 9 ≠ 4 ∧ (a ^ 3 + b ^ 3 + c ^ 3) % 9 ≠ 5 := by
  have := cube_mod_nine_aux a
  have := cube_mod_nine_aux b
  have := cube_mod_nine_aux c
  omega

theorem mul_succ_ne_sq (n k : ℕ) (hn : 0 < n) : n * (n + 1) ≠ k ^ 2 := by
  intro h
  rcases le_or_gt k n with hk | hk
  · nlinarith [Nat.mul_le_mul hk hk]
  · nlinarith [Nat.mul_le_mul (Nat.succ_le_of_lt hk) (Nat.succ_le_of_lt hk)]

theorem no_sq_eq_neg_one_zmod_eleven : ¬ ∃ x : ZMod 11, x ^ 2 = -1 := by decide

theorem not_three_dvd_sq_add_self_add_two (n : ℤ) : ¬ (3 : ℤ) ∣ n ^ 2 + n + 2 := by
  obtain ⟨r, h0, h1, h⟩ := pow_emod_rep n 3
  have := h 2
  have := h 1
  interval_cases r <;> norm_num at * <;> omega

theorem prime_mod_four_one_or_three (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p % 4 = 1 ∨ p % 4 = 3 := by
  have := hp.eq_two_or_odd
  omega

theorem fermat_number_five_dvd_641 : 641 ∣ 2 ^ (2 ^ 5) + 1 := by
  norm_num

theorem prime_seven_thousand_nine_hundred_nineteen : Nat.Prime 7919 := by
  norm_num

theorem six_dvd_cube_add_eleven_mul (n : ℤ) : 6 ∣ n ^ 3 + 11 * n := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).1 (by push_cast; generalize (n : ZMod 6) = x; revert x; decide)

theorem linear_congruence_seven_mul_mod_ten (x : ℤ) : 7 * x ≡ 1 [ZMOD 10] ↔ x ≡ 3 [ZMOD 10] := by
  unfold Int.ModEq
  omega

lemma sq_mod_eight_aux (a : ℤ) : a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := by
  obtain ⟨r, h0, h1, h⟩ := pow_emod_rep a 8
  interval_cases r <;> norm_num [h]

theorem sum_three_squares_mod_eight_ne_seven (a b c : ℤ) : (a ^ 2 + b ^ 2 + c ^ 2) % 8 ≠ 7 := by
  have := sq_mod_eight_aux a
  have := sq_mod_eight_aux b
  have := sq_mod_eight_aux c
  omega

theorem thirteen_dvd_three_pow_three_mul_sub_one (n : ℕ) : (13 : ℤ) ∣ 3 ^ (3 * n) - 1 := by
  simpa [pow_mul] using ((show (1:ℤ) ≡ 27 [ZMOD 13] by decide).pow n).dvd

theorem sq_add_sq_add_prod_sq (n : ℤ) : n ^ 2 + (n + 1) ^ 2 + (n * (n + 1)) ^ 2 = (n ^ 2 + n + 1) ^ 2 := by
  ring

theorem card_filter_dvd_Icc (n d : ℕ) : (Finset.filter (fun k => d ∣ k) (Finset.Icc 1 n)).card = n / d := by
  rw [show Finset.Icc 1 n = Finset.Ioc 0 n by ext; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega]
  exact Nat.Ioc_filter_dvd_card_eq_div n d

theorem sq_ne_five_mul_add_two : ¬ ∃ x y : ℤ, x ^ 2 = 5 * y + 2 := by
  rintro ⟨x, y, h⟩
  have h2 : x ^ 2 % 5 = 2 := by omega
  obtain hx | hx | hx | hx | hx : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  all_goals simp [pow_two, Int.mul_emod, hx] at h2

theorem coprime_pow_pow_iff (a b m n : ℕ) (hm : 0 < m) (hn : 0 < n) : Nat.Coprime (a ^ m) (b ^ n) ↔ Nat.Coprime a b := by simp [*]

theorem sum_divisors_thirty_six : ∑ d ∈ Nat.divisors 36, d = 91 := rfl

theorem coprime_two_pow_add_one_sub_one (n : ℕ) (hn : 0 < n) : Nat.Coprime (2 ^ n + 1) (2 ^ n - 1) := by
  have h1 := Nat.one_le_two_pow (n := n)
  have h2 : 2 ∣ 2 ^ n := dvd_pow_self 2 hn.ne'
  rw [show 2 ^ n + 1 = 2 ^ n - 1 + 2 by omega, Nat.coprime_self_add_left,
    Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
  omega

theorem card_divisors_thirty_six : (Nat.divisors 36).card = 9 := rfl

theorem four_pow_mod_three (n : ℕ) : 4 ^ n % 3 = 1 := by simp [Nat.pow_mod]

theorem carmichael_561 : ¬ Nat.Prime 561 ∧ 5 ^ 560 % 561 = 1 := by
  refine ⟨by norm_num, ?_⟩
  have h : (5:ℕ) ^ 560 = (5 ^ 8) ^ 70 := pow_mul 5 8 70
  rw [h, Nat.pow_mod]
  norm_num

theorem coprime_two_pow_of_odd (k m : ℕ) (h : Odd m) : Nat.Coprime (2 ^ k) m := Nat.Coprime.pow_left k (Nat.coprime_two_left.2 h)

theorem eleven_dvd_three_pow_five_mul_sub_one (n : ℕ) : (11 : ℤ) ∣ 3 ^ (5 * n) - 1 := by
  rw [pow_mul]
  simpa using dvd_trans (by norm_num : (11:ℤ) ∣ 3^5 - 1) (sub_dvd_pow_sub_pow _ 1 n)

theorem sq_mod_three_zero_or_one (n : ℤ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  obtain ⟨r, h0, h1, h⟩ := pow_emod_rep n 3
  interval_cases r <;> norm_num [h]

theorem chicken_mcnugget_three_five (n : ℕ) (h : 8 ≤ n) : ∃ a b : ℕ, 3 * a + 5 * b = n := ⟨(n - 5 * (2 * n % 3)) / 3, 2 * n % 3, by omega⟩

theorem prime_dvd_sq_add_sq_of_mod_four_eq_three (p : ℕ) (hp : p.Prime) (h4 : p % 4 = 3) (a b : ℤ) (h : (p : ℤ) ∣ a ^ 2 + b ^ 2) : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  haveI := Fact.mk hp
  have eq : (a : ZMod p) ^ 2 = -(b : ZMod p) ^ 2 :=
    eq_neg_of_add_eq_zero_left (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h)
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨of_not_not fun ha => ZMod.mod_four_ne_three_of_sq_eq_neg_sq ha eq h4,
    of_not_not fun hb => ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hb eq h4⟩

theorem sq_ne_sq_add_one_nat (n k : ℕ) (hn : 0 < n) : k ^ 2 ≠ n ^ 2 + 1 := by
  intro h
  rcases le_or_gt k n with hk | hk
  · have := Nat.pow_le_pow_left hk 2
    omega
  · have : (n + 1) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hk 2
    nlinarith

theorem square_last_digit_excluded (n : ℕ) : n ^ 2 % 10 ≠ 2 ∧ n ^ 2 % 10 ≠ 3 ∧ n ^ 2 % 10 ≠ 7 ∧ n ^ 2 % 10 ≠ 8 := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt n (by norm_num : 10 > 0)
  interval_cases n % 10 <;> simp

theorem not_prime_forty_one_poly : ¬ Nat.Prime (41 ^ 2 + 41 + 41) := by
  norm_num

lemma sq_mod_four_aux (x : ℤ) : (x % 2 = 0 ∧ x ^ 2 % 4 = 0) ∨ (x % 2 = 1 ∧ x ^ 2 % 4 = 1) := by
  rcases Int.even_or_odd' x with ⟨k, rfl | rfl⟩ <;> ring_nf <;> omega

theorem four_dvd_sq_add_sq_imp_even (a b : ℤ) (h : (4 : ℤ) ∣ a ^ 2 + b ^ 2) : Even a ∧ Even b := by
  have ha := sq_mod_four_aux a
  have hb := sq_mod_four_aux b
  constructor <;> exact Int.even_iff.mpr (by omega)

theorem minFac_ninety_one : Nat.minFac 91 = 7 := by
  norm_num

end NumberTheory
