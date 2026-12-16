import Mathlib

namespace NumberTheory

theorem four_pow_mod_three (n : ℕ) : 4 ^ n % 3 = 1 := by simp [Nat.pow_mod]

theorem emod_cases (m : ℕ) (f : ℤ → ℤ) (P : ℤ → Prop) (n : ℤ)
    (hf : ∀ n, f n % m = f (n % m) % m := by intro n; simp [pow_succ, Int.add_emod, Int.mul_emod])
    (h : ∀ r : ℕ, r < m → P (f r % m) := by intro r hr; interval_cases r <;> norm_num)
    (hm : 0 < m := by norm_num) :
    P (f n % m) := by
  have := Int.emod_lt_of_pos n (by omega : (0:ℤ) < m)
  rw [hf, ← Int.toNat_of_nonneg (Int.emod_nonneg n (by omega : (m:ℤ) ≠ 0))]
  exact h _ (by omega)

theorem sq_mod_three_zero_or_one (n : ℤ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := emod_cases 3 (· ^ 2) (fun k => k = 0 ∨ k = 1) n

theorem sum_proper_divisors_28 : ∑ i ∈ Nat.properDivisors 28, i = 28 := by decide

theorem not_three_dvd_sq_add_self_add_two (n : ℤ) : ¬ (3 : ℤ) ∣ n ^ 2 + n + 2 := mt Int.emod_eq_zero_of_dvd (emod_cases 3 (fun n => n ^ 2 + n + 2) (· ≠ 0) n)

theorem sum_three_squares_mod_eight_ne_seven (a b c : ℤ) : (a ^ 2 + b ^ 2 + c ^ 2) % 8 ≠ 7 := by
  have key : ∀ x : ℤ, x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4 :=
    fun x => emod_cases 8 (· ^ 2) (fun y => y = 0 ∨ y = 1 ∨ y = 4) x
  have := key a
  have := key b
  have := key c
  omega

theorem sum_three_cubes_mod_nine_ne_four_five (a b c : ℤ) : (a ^ 3 + b ^ 3 + c ^ 3) % 9 ≠ 4 ∧ (a ^ 3 + b ^ 3 + c ^ 3) % 9 ≠ 5 := by
  have h : ∀ x : ℤ, x^3 % 9 = 0 ∨ x^3 % 9 = 1 ∨ x^3 % 9 = 8 :=
    fun x => emod_cases 9 (· ^ 3) (fun y => y = 0 ∨ y = 1 ∨ y = 8) x
  have := h a; have := h b; have := h c
  constructor <;> omega

theorem square_last_digit_excluded (n : ℕ) : n ^ 2 % 10 ≠ 2 ∧ n ^ 2 % 10 ≠ 3 ∧ n ^ 2 % 10 ≠ 7 ∧ n ^ 2 % 10 ≠ 8 := by
  have : n % 10 < 10 := by omega
  rw [Nat.pow_mod]
  interval_cases n % 10 <;> simp

theorem dvd_pow_sub_one_of_dvd_sub_one (m a : ℤ) (h : m ∣ a - 1) (n : ℕ) : m ∣ a ^ n - 1 := h.trans (sub_one_dvd_pow_sub_one a n)

theorem thirteen_dvd_three_pow_three_mul_sub_one (n : ℕ) : (13 : ℤ) ∣ 3 ^ (3 * n) - 1 := by
  rw [pow_mul]
  exact dvd_pow_sub_one_of_dvd_sub_one _ _ ⟨2, by norm_num⟩ n

theorem prime_mod_four_one_or_three (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p % 4 = 1 ∨ p % 4 = 3 := by
  obtain ⟨k, rfl⟩ := hp.odd_of_ne_two h
  omega

theorem fermat_number_five_dvd_641 : 641 ∣ 2 ^ (2 ^ 5) + 1 := by norm_num

theorem not_prime_forty_one_poly : ¬ Nat.Prime (41 ^ 2 + 41 + 41) := by
  norm_num

theorem coprime_two_pow_of_odd (k m : ℕ) (h : Odd m) : Nat.Coprime (2 ^ k) m := (Nat.coprime_two_left.2 h).pow_left k

theorem carmichael_561 : ¬ Nat.Prime 561 ∧ 5 ^ 560 % 561 = 1 := ⟨by norm_num, by decide +kernel⟩

theorem gcd_add_two_mul_dvd_three (a b : ℕ) (h : Nat.Coprime a b) : Nat.gcd (a + 2 * b) (2 * a + b) ∣ 3 := by
  have h1 := Nat.gcd_dvd_left (a + 2 * b) (2 * a + b)
  have h2 := Nat.gcd_dvd_right (a + 2 * b) (2 * a + b)
  have h3 : Nat.gcd (a + 2 * b) (2 * a + b) ∣ 3 * b :=
    (Nat.dvd_add_right h2).mp (by convert h1.mul_left 2 using 1; ring)
  have h5 : Nat.gcd (a + 2 * b) (2 * a + b) ∣ 3 * a :=
    (Nat.dvd_add_right h1).mp (by convert h2.mul_left 2 using 1; ring)
  simpa [Nat.gcd_mul_left, h.gcd_eq_one] using Nat.dvd_gcd h5 h3

theorem eleven_dvd_three_pow_five_mul_sub_one (n : ℕ) : (11 : ℤ) ∣ 3 ^ (5 * n) - 1 := by
  rw [pow_mul]
  exact dvd_pow_sub_one_of_dvd_sub_one _ _ ⟨22, by norm_num⟩ n

theorem sq_add_sq_add_prod_sq (n : ℤ) : n ^ 2 + (n + 1) ^ 2 + (n * (n + 1)) ^ 2 = (n ^ 2 + n + 1) ^ 2 := by
  ring

theorem card_divisors_thirty_six : (Nat.divisors 36).card = 9 := by decide

theorem coprime_two_pow_add_one_sub_one (n : ℕ) (hn : 0 < n) : Nat.Coprime (2 ^ n + 1) (2 ^ n - 1) := by
  have h2 : 2 ∣ 2 ^ n := dvd_pow_self 2 hn.ne'
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [show 2 ^ n + 1 = 2 + (2 ^ n - 1) by omega, Nat.coprime_add_self_left, Nat.coprime_two_left, Nat.odd_iff]
  omega

theorem coprime_pow_pow_iff (a b m n : ℕ) (hm : 0 < m) (hn : 0 < n) : Nat.Coprime (a ^ m) (b ^ n) ↔ Nat.Coprime a b := by
  rw [Nat.coprime_pow_left_iff hm, Nat.coprime_pow_right_iff hn]

theorem sq_ne_between_consec_sq (n k m : ℕ) (h1 : n ^ 2 < m) (h2 : m < (n + 1) ^ 2) :
    k ^ 2 ≠ m := by
  rintro rfl
  have := (Nat.pow_lt_pow_iff_left two_ne_zero).1 h1
  have := (Nat.pow_lt_pow_iff_left two_ne_zero).1 h2
  omega

theorem sq_ne_sq_add_one_nat (n k : ℕ) (hn : 0 < n) : k ^ 2 ≠ n ^ 2 + 1 := sq_ne_between_consec_sq n k _ (by omega) (by nlinarith)

theorem mul_succ_ne_sq (n k : ℕ) (hn : 0 < n) : n * (n + 1) ≠ k ^ 2 := fun h => sq_ne_between_consec_sq n k _ (by nlinarith) (by nlinarith) h.symm

theorem prime_dvd_sq_add_sq_of_mod_four_eq_three (p : ℕ) (hp : p.Prime) (h4 : p % 4 = 3) (a b : ℤ) (h : (p : ℤ) ∣ a ^ 2 + b ^ 2) : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  haveI := Fact.mk hp
  have h0 : ((a : ZMod p))^2 + (b : ZMod p)^2 = 0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (a^2+b^2) p).mpr h
  refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ?_,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp ?_⟩ <;> by_contra hne
  · exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (x := (b : ZMod p)) hne
      (by linear_combination h0) h4
  · exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (x := (a : ZMod p)) hne
      (by linear_combination h0) h4

theorem card_filter_dvd_Icc (n d : ℕ) : (Finset.filter (fun k => d ∣ k) (Finset.Icc 1 n)).card = n / d := Nat.Ioc_filter_dvd_card_eq_div n d

theorem sq_ne_five_mul_add_two : ¬ ∃ x y : ℤ, x ^ 2 = 5 * y + 2 := by
  rintro ⟨x, y, h⟩
  have := emod_cases 5 (· ^ 2) (· ≠ 2) x
  omega

theorem no_sq_eq_neg_one_zmod_eleven : ¬ ∃ x : ZMod 11, x ^ 2 = -1 := by decide

theorem chicken_mcnugget_three_five (n : ℕ) (h : 8 ≤ n) : ∃ a b : ℕ, 3 * a + 5 * b = n := ⟨(n - 5 * (2 * n % 3)) / 3, 2 * n % 3, by omega⟩

theorem four_dvd_sq_add_sq_imp_even (a b : ℤ) (h : (4 : ℤ) ∣ a ^ 2 + b ^ 2) : Even a ∧ Even b := by
  rw [Int.even_iff, Int.even_iff]
  rcases Int.even_or_odd' a with ⟨k, rfl | rfl⟩ <;> rcases Int.even_or_odd' b with ⟨m, rfl | rfl⟩ <;> ring_nf at h <;> omega

theorem linear_congruence_seven_mul_mod_ten (x : ℤ) : 7 * x ≡ 1 [ZMOD 10] ↔ x ≡ 3 [ZMOD 10] := by
  unfold Int.ModEq
  omega

theorem six_dvd_cube_add_eleven_mul (n : ℤ) : 6 ∣ n ^ 3 + 11 * n := Int.dvd_of_emod_eq_zero (emod_cases 6 (fun n => n ^ 3 + 11 * n) (· = 0) n)

theorem minFac_ninety_one : Nat.minFac 91 = 7 := by norm_num

theorem prime_seven_thousand_nine_hundred_nineteen : Nat.Prime 7919 := by
  norm_num

theorem sum_divisors_thirty_six : ∑ d ∈ Nat.divisors 36, d = 91 := by decide

end NumberTheory
