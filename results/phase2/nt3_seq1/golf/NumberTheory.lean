import Mathlib

namespace NumberTheory

theorem prime_mod_four_one_or_three (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p % 4 = 1 ∨ p % 4 = 3 := by
  obtain ⟨k, rfl⟩ := hp.odd_of_ne_two h
  omega

theorem coprime_two_pow_add_one_sub_one (n : ℕ) (hn : 0 < n) : Nat.Coprime (2 ^ n + 1) (2 ^ n - 1) := by
  have h2 : 2 ∣ 2 ^ n := dvd_pow_self 2 hn.ne'
  have h1 : 0 < 2 ^ n := by positivity
  rw [show 2 ^ n + 1 = 2 + (2 ^ n - 1) by omega, Nat.coprime_add_self_left, Nat.coprime_two_left, Nat.odd_iff]
  omega

theorem four_dvd_sq_add_sq_imp_even (a b : ℤ) (h : (4 : ℤ) ∣ a ^ 2 + b ^ 2) : Even a ∧ Even b := by
  obtain ⟨c, hc⟩ := h
  rcases Int.even_or_odd' a with ⟨k, rfl | rfl⟩ <;>
  rcases Int.even_or_odd' b with ⟨m, rfl | rfl⟩
  · exact ⟨⟨k, by ring⟩, ⟨m, by ring⟩⟩
  all_goals exfalso; ring_nf at hc; omega

theorem minFac_ninety_one : Nat.minFac 91 = 7 := by norm_num

theorem fermat_number_five_dvd_641 : 641 ∣ 2 ^ (2 ^ 5) + 1 := by
  norm_num

theorem prime_dvd_sq_add_sq_of_mod_four_eq_three (p : ℕ) (hp : p.Prime) (h4 : p % 4 = 3) (a b : ℤ) (h : (p : ℤ) ∣ a ^ 2 + b ^ 2) : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  haveI := Fact.mk hp
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  push_cast at hz
  have hb : (b : ZMod p) = 0 := by
    by_contra hb
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hb (x := (a : ZMod p)) (by linear_combination hz) h4
  simpa [← ZMod.intCast_zmod_eq_zero_iff_dvd, hb] using hz

theorem four_pow_mod_three (n : ℕ) : 4 ^ n % 3 = 1 := by simp [Nat.pow_mod]

theorem six_dvd_cube_add_eleven_mul (n : ℤ) : 6 ∣ n ^ 3 + 11 * n := by
  have key : ((n ^ 3 + 11 * n : ℤ) : ZMod 6) = 0 := by
    push_cast
    generalize (n : ZMod 6) = x
    revert x
    decide
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp key

theorem coprime_two_pow_of_odd (k m : ℕ) (h : Odd m) : Nat.Coprime (2 ^ k) m := (Nat.coprime_two_left.2 h).pow_left k

theorem eleven_dvd_three_pow_five_mul_sub_one (n : ℕ) : (11 : ℤ) ∣ 3 ^ (5 * n) - 1 := by rw [pow_mul, ← one_pow n]; exact dvd_trans (by norm_num) (sub_dvd_pow_sub_pow _ _ n)

theorem prime_seven_thousand_nine_hundred_nineteen : Nat.Prime 7919 := by
  norm_num

theorem square_last_digit_excluded (n : ℕ) : n ^ 2 % 10 ≠ 2 ∧ n ^ 2 % 10 ≠ 3 ∧ n ^ 2 % 10 ≠ 7 ∧ n ^ 2 % 10 ≠ 8 := by
  rw [Nat.pow_mod]
  have : n % 10 < 10 := by omega
  interval_cases n % 10 <;> decide

theorem sq_ne_five_mul_add_two : ¬ ∃ x y : ℤ, x ^ 2 = 5 * y + 2 := by
  rintro ⟨x, y, h⟩
  have := congrArg (Int.cast : ℤ → ZMod 5) h
  push_cast at this
  generalize (x : ZMod 5) = z, (y : ZMod 5) = w at this
  revert z w
  decide

theorem coprime_pow_pow_iff (a b m n : ℕ) (hm : 0 < m) (hn : 0 < n) : Nat.Coprime (a ^ m) (b ^ n) ↔ Nat.Coprime a b := by
  rw [Nat.coprime_pow_left_iff hm, Nat.coprime_pow_right_iff hn]

theorem linear_congruence_seven_mul_mod_ten (x : ℤ) : 7 * x ≡ 1 [ZMOD 10] ↔ x ≡ 3 [ZMOD 10] := by
  unfold Int.ModEq
  omega

theorem card_filter_dvd_Icc (n d : ℕ) : (Finset.filter (fun k => d ∣ k) (Finset.Icc 1 n)).card = n / d := Nat.Ioc_filter_dvd_card_eq_div n d

theorem sum_proper_divisors_28 : ∑ i ∈ Nat.properDivisors 28, i = 28 := by decide

lemma sq_mod_eight_cases_aux (a : ℤ) : a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := by
  rw [pow_two, Int.mul_emod]
  have : 0 ≤ a % 8 := by omega
  have : a % 8 < 8 := by omega
  interval_cases a % 8 <;> simp

theorem sum_three_squares_mod_eight_ne_seven (a b c : ℤ) : (a ^ 2 + b ^ 2 + c ^ 2) % 8 ≠ 7 := by
  have := sq_mod_eight_cases_aux a
  have := sq_mod_eight_cases_aux b
  have := sq_mod_eight_cases_aux c
  omega

lemma cube_mod_nine_cases_aux (a : ℤ) : a ^ 3 % 9 = 0 ∨ a ^ 3 % 9 = 1 ∨ a ^ 3 % 9 = 8 := by
  have := Int.emod_nonneg a (by norm_num : (9:ℤ) ≠ 0)
  have := Int.emod_lt_of_pos a (by norm_num : (0:ℤ) < 9)
  interval_cases h : a % 9 <;> simp [pow_succ, Int.mul_emod, h]

theorem sum_three_cubes_mod_nine_ne_four_five (a b c : ℤ) : (a ^ 3 + b ^ 3 + c ^ 3) % 9 ≠ 4 ∧ (a ^ 3 + b ^ 3 + c ^ 3) % 9 ≠ 5 := by
  have := cube_mod_nine_cases_aux a
  have := cube_mod_nine_cases_aux b
  have := cube_mod_nine_cases_aux c
  omega

theorem carmichael_561 : ¬ Nat.Prime 561 ∧ 5 ^ 560 % 561 = 1 := ⟨by norm_num, by decide +kernel⟩

theorem not_three_dvd_sq_add_self_add_two (n : ℤ) : ¬ (3 : ℤ) ∣ n ^ 2 + n + 2 := by
  intro h
  have hmod := Int.emod_eq_zero_of_dvd h
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h3 | h3 | h3 <;> simp [pow_two, Int.add_emod, Int.mul_emod, h3] at hmod

theorem sq_mod_three_zero_or_one (n : ℤ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;> simp [pow_two, Int.mul_emod, h]

theorem thirteen_dvd_three_pow_three_mul_sub_one (n : ℕ) : (13 : ℤ) ∣ 3 ^ (3 * n) - 1 := by
  simpa [pow_mul] using dvd_trans (by norm_num : (13:ℤ) ∣ 27 - 1) (sub_dvd_pow_sub_pow (27:ℤ) 1 n)

theorem chicken_mcnugget_three_five (n : ℕ) (h : 8 ≤ n) : ∃ a b : ℕ, 3 * a + 5 * b = n := ⟨(n - 5 * (2 * n % 3)) / 3, 2 * n % 3, by omega⟩

theorem card_divisors_thirty_six : (Nat.divisors 36).card = 9 := by decide

theorem gcd_add_two_mul_dvd_three (a b : ℕ) (h : Nat.Coprime a b) : Nat.gcd (a + 2 * b) (2 * a + b) ∣ 3 := by
  have h1 := Nat.gcd_dvd_left (a + 2 * b) (2 * a + b)
  have h2 := Nat.gcd_dvd_right (a + 2 * b) (2 * a + b)
  generalize Nat.gcd (a + 2 * b) (2 * a + b) = d at h1 h2 ⊢
  have h3 : d ∣ 3 * b := (Nat.dvd_add_right h2).mp (by rw [show 2 * a + b + 3 * b = 2 * (a + 2 * b) by ring]; exact h1.mul_left 2)
  have h4 : d ∣ 3 * a := (Nat.dvd_add_right h1).mp (by rw [show a + 2 * b + 3 * a = 2 * (2 * a + b) by ring]; exact h2.mul_left 2)
  simpa [Nat.gcd_mul_left, h.gcd_eq_one] using Nat.dvd_gcd h4 h3

theorem sq_ne_sq_add_one_nat (n k : ℕ) (hn : 0 < n) : k ^ 2 ≠ n ^ 2 + 1 := by
  intro h
  rcases le_or_gt k n with hk | hk
  · nlinarith [Nat.pow_le_pow_left hk 2]
  · nlinarith [Nat.pow_le_pow_left (Nat.succ_le_of_lt hk) 2]

theorem sum_divisors_thirty_six : ∑ d ∈ Nat.divisors 36, d = 91 := by decide

theorem sq_add_sq_add_prod_sq (n : ℤ) : n ^ 2 + (n + 1) ^ 2 + (n * (n + 1)) ^ 2 = (n ^ 2 + n + 1) ^ 2 := by
  ring

theorem no_sq_eq_neg_one_zmod_eleven : ¬ ∃ x : ZMod 11, x ^ 2 = -1 := by decide

theorem not_prime_forty_one_poly : ¬ Nat.Prime (41 ^ 2 + 41 + 41) := by norm_num

theorem mul_succ_ne_sq (n k : ℕ) (hn : 0 < n) : n * (n + 1) ≠ k ^ 2 := by
  intro h
  rcases le_or_gt k n with hk | hk <;> nlinarith [Nat.mul_le_mul hk hk]

end NumberTheory
