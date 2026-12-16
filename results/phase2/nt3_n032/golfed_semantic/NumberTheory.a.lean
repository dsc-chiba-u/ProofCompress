import Mathlib

namespace NumberTheory

theorem four_pow_mod_three (n : ℕ) : 4 ^ n % 3 = 1 := by simp [Nat.pow_mod]

theorem sq_mod_three_zero_or_one (n : ℤ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;> rw [pow_two, Int.mul_emod, h] <;> norm_num

theorem sum_proper_divisors_28 : ∑ i ∈ Nat.properDivisors 28, i = 28 := by decide

theorem not_three_dvd_sq_add_self_add_two (n : ℤ) : ¬ (3 : ℤ) ∣ n ^ 2 + n + 2 := by
  intro h
  have h3 : (n^2 + n + 2) % 3 = 0 := Int.emod_eq_zero_of_dvd h
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h0 | h0 | h0 <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, h0] at h3

theorem sum_three_squares_mod_eight_ne_seven (a b c : ℤ) : (a ^ 2 + b ^ 2 + c ^ 2) % 8 ≠ 7 := by
  have key : ∀ x : ℤ, x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4 := by
    intro x
    have := Int.emod_nonneg x (by norm_num : (8:ℤ) ≠ 0)
    have := Int.emod_lt_of_pos x (by norm_num : (0:ℤ) < 8)
    interval_cases h : x % 8 <;> simp [pow_two, Int.mul_emod, h]
  have := key a
  have := key b
  have := key c
  omega

theorem sum_three_cubes_mod_nine_ne_four_five (a b c : ℤ) : (a ^ 3 + b ^ 3 + c ^ 3) % 9 ≠ 4 ∧ (a ^ 3 + b ^ 3 + c ^ 3) % 9 ≠ 5 := by
  have h : ∀ x : ℤ, x^3 % 9 = 0 ∨ x^3 % 9 = 1 ∨ x^3 % 9 = 8 := by
    intro x
    rcases (by omega : x % 9 = 0 ∨ x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 3 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨ x % 9 = 6 ∨ x % 9 = 7 ∨ x % 9 = 8) with h | h | h | h | h | h | h | h | h <;>
      simp [pow_succ, Int.mul_emod, h]
  have := h a
  have := h b
  have := h c
  constructor <;> omega

theorem square_last_digit_excluded (n : ℕ) : n ^ 2 % 10 ≠ 2 ∧ n ^ 2 % 10 ≠ 3 ∧ n ^ 2 % 10 ≠ 7 ∧ n ^ 2 % 10 ≠ 8 := by
  rw [Nat.pow_mod]
  have : n % 10 < 10 := by omega
  interval_cases n % 10 <;> simp

theorem thirteen_dvd_three_pow_three_mul_sub_one (n : ℕ) : (13 : ℤ) ∣ 3 ^ (3 * n) - 1 := by simpa [pow_mul] using dvd_trans (by norm_num : (13:ℤ) ∣ 3^3 - 1) (sub_dvd_pow_sub_pow _ 1 n)

theorem sq_emod_cases (n x : ℤ) (hn : 0 < n) :
    ∃ r, 0 ≤ r ∧ r < n ∧ x % n = r ∧ x ^ 2 % n = r * r % n :=
  ⟨x % n, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hn, rfl, by rw [pow_two, Int.mul_emod]⟩

theorem prime_mod_four_one_or_three (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p % 4 = 1 ∨ p % 4 = 3 := by
  obtain ⟨r, h0, h1, h2, -⟩ := sq_emod_cases 4 p (by norm_num)
  have := hp.eq_two_or_odd
  omega

theorem fermat_number_five_dvd_641 : 641 ∣ 2 ^ (2 ^ 5) + 1 := by norm_num

theorem not_prime_forty_one_poly : ¬ Nat.Prime (41 ^ 2 + 41 + 41) := by
  norm_num

theorem coprime_two_pow_of_odd (k m : ℕ) (h : Odd m) : Nat.Coprime (2 ^ k) m := (Nat.coprime_two_left.2 h).pow_left k

theorem carmichael_561 : ¬ Nat.Prime 561 ∧ 5 ^ 560 % 561 = 1 := ⟨by norm_num, by rw [show 560 = 35 * 16 by rfl, pow_mul, Nat.pow_mod]; norm_num⟩

theorem gcd_add_two_mul_dvd_three (a b : ℕ) (h : Nat.Coprime a b) : Nat.gcd (a + 2 * b) (2 * a + b) ∣ 3 := by
  have h1 := Nat.gcd_dvd_left (a + 2 * b) (2 * a + b)
  have h2 := Nat.gcd_dvd_right (a + 2 * b) (2 * a + b)
  have h3 : _ ∣ 3 * b := (Nat.dvd_add_right h2).mp (by rw [show 2 * a + b + 3 * b = 2 * (a + 2 * b) by ring]; exact h1.mul_left 2)
  have h5 : _ ∣ 3 * a := (Nat.dvd_add_right h1).mp (by rw [show a + 2 * b + 3 * a = 2 * (2 * a + b) by ring]; exact h2.mul_left 2)
  simpa [Nat.gcd_mul_left, h.gcd_eq_one] using Nat.dvd_gcd h5 h3

theorem eleven_dvd_three_pow_five_mul_sub_one (n : ℕ) : (11 : ℤ) ∣ 3 ^ (5 * n) - 1 := by simpa [pow_mul] using (Int.ModEq.pow n (by decide : (3:ℤ)^5 ≡ 1 [ZMOD 11])).symm.dvd

theorem sq_add_sq_add_prod_sq (n : ℤ) : n ^ 2 + (n + 1) ^ 2 + (n * (n + 1)) ^ 2 = (n ^ 2 + n + 1) ^ 2 := by
  ring

theorem card_divisors_thirty_six : (Nat.divisors 36).card = 9 := by decide

theorem coprime_two_pow_add_one_sub_one (n : ℕ) (hn : 0 < n) : Nat.Coprime (2 ^ n + 1) (2 ^ n - 1) := by
  rw [show 2^n+1 = (2^n-1)+2 by have := @Nat.one_le_two_pow n; omega, Nat.coprime_self_add_left, Nat.coprime_two_left]
  exact Nat.Even.sub_odd Nat.one_le_two_pow (Nat.even_pow.2 ⟨even_two, hn.ne'⟩) odd_one

theorem coprime_pow_pow_iff (a b m n : ℕ) (hm : 0 < m) (hn : 0 < n) : Nat.Coprime (a ^ m) (b ^ n) ↔ Nat.Coprime a b := by
  rw [Nat.coprime_pow_left_iff hm, Nat.coprime_pow_right_iff hn]

theorem sq_ne_sq_add_one_nat (n k : ℕ) (hn : 0 < n) : k ^ 2 ≠ n ^ 2 + 1 := by
  intro h
  rcases Nat.lt_or_ge n k with hk | hk <;> nlinarith [Nat.pow_le_pow_left hk 2]

theorem mul_succ_ne_sq (n k : ℕ) (hn : 0 < n) : n * (n + 1) ≠ k ^ 2 := by
  intro h
  have : n < k := by nlinarith
  have : k < n + 1 := by nlinarith
  omega

theorem prime_dvd_sq_add_sq_of_mod_four_eq_three (p : ℕ) (hp : p.Prime) (h4 : p % 4 = 3) (a b : ℤ) (h : (p : ℤ) ∣ a ^ 2 + b ^ 2) : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  have _hres := sq_emod_cases 4 p (by norm_num)
  haveI := Fact.mk hp
  have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h
  push_cast at h0
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor <;> by_contra hne
  exacts [ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (x := (b : ZMod p)) (y := (a : ZMod p)) hne
      (by linear_combination h0) h4,
    ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (x := (a : ZMod p)) (y := (b : ZMod p)) hne
      (by linear_combination h0) h4]

theorem card_filter_dvd_Icc (n d : ℕ) : (Finset.filter (fun k => d ∣ k) (Finset.Icc 1 n)).card = n / d := Nat.Ioc_filter_dvd_card_eq_div n d

theorem sq_ne_five_mul_add_two : ¬ ∃ x y : ℤ, x ^ 2 = 5 * y + 2 := by
  rintro ⟨x, y, h⟩
  obtain ⟨r, h0, h1, h2, h3⟩ := sq_emod_cases 5 x (by norm_num)
  interval_cases r <;> omega

theorem no_sq_eq_neg_one_zmod_eleven : ¬ ∃ x : ZMod 11, x ^ 2 = -1 := by decide

theorem chicken_mcnugget_three_five (n : ℕ) (h : 8 ≤ n) : ∃ a b : ℕ, 3 * a + 5 * b = n := ⟨(n - 5 * (2 * n % 3)) / 3, 2 * n % 3, by omega⟩

theorem four_dvd_sq_add_sq_imp_even (a b : ℤ) (h : (4 : ℤ) ∣ a ^ 2 + b ^ 2) : Even a ∧ Even b := by
  obtain ⟨r, h0, h1, h2, h3⟩ := sq_emod_cases 4 a (by norm_num)
  obtain ⟨s, h4, h5, h6, h7⟩ := sq_emod_cases 4 b (by norm_num)
  rw [Int.even_iff, Int.even_iff]
  interval_cases r <;> interval_cases s <;> omega

theorem linear_congruence_seven_mul_mod_ten (x : ℤ) : 7 * x ≡ 1 [ZMOD 10] ↔ x ≡ 3 [ZMOD 10] := by
  unfold Int.ModEq
  omega

theorem six_dvd_cube_add_eleven_mul (n : ℤ) : 6 ∣ n ^ 3 + 11 * n := by
  apply Int.dvd_of_emod_eq_zero
  rcases (by omega : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5) with h | h | h | h | h | h <;>
  simp [pow_succ, Int.add_emod, Int.mul_emod, h]

theorem minFac_ninety_one : Nat.minFac 91 = 7 := by norm_num

theorem prime_seven_thousand_nine_hundred_nineteen : Nat.Prime 7919 := by
  norm_num

theorem sum_divisors_thirty_six : ∑ d ∈ Nat.divisors 36, d = 91 := by decide

end NumberTheory
