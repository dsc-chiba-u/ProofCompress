import Mathlib

namespace NumberTheory

theorem two_dvd_mul_succ (n : ℕ) : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd

theorem prime_mod_six_one_or_five (p : ℕ) (hp : p.Prime) (h : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have := hp.eq_one_or_self_of_dvd 2
  have := hp.eq_one_or_self_of_dvd 3
  omega

theorem lt_of_prime_dvd_factorial_add_one (p n : ℕ) (hp : p.Prime) (h : p ∣ Nat.factorial n + 1) : n < p := not_le.1 fun hn => hp.not_dvd_one ((Nat.dvd_add_right (Nat.dvd_factorial hp.pos hn)).1 h)

theorem seven_dvd_eight_pow_sub_one (n : ℕ) : (7 : ℤ) ∣ 8 ^ n - 1 := by simpa using sub_dvd_pow_sub_pow (8:ℤ) 1 n

theorem four_pow_mod_three (n : ℕ) : 4 ^ n % 3 = 1 := by simp [Nat.pow_mod]

theorem sq_mod_three_zero_or_one (n : ℤ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;> rw [pow_two, Int.mul_emod, h] <;> norm_num

theorem sum_proper_divisors_28 : ∑ i ∈ Nat.properDivisors 28, i = 28 := by decide

theorem coprime_consecutive_odds (n : ℕ) : Nat.Coprime (2 * n + 1) (2 * n + 3) := by
  rw [show 2*n+3 = 2*n+1+2 by ring, Nat.coprime_self_add_right, Nat.coprime_two_right]
  exact odd_two_mul_add_one n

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

theorem sum_mul_factorial_add_one (n : ℕ) : (∑ i ∈ Finset.range n, i * Nat.factorial i) + 1 = Nat.factorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ]
    linarith

theorem int_gcd_sq_add_one_dvd_two (n : ℤ) : (Int.gcd (n ^ 2 + 1) (n + 1) : ℤ) ∣ 2 := by
  rw [show (2:ℤ) = n^2+1 - (n+1)*(n-1) by ring]
  exact dvd_sub (Int.gcd_dvd_left ..) (dvd_mul_of_dvd_left (Int.gcd_dvd_right ..) _)

theorem prime_sq_mod_eight_of_ne_two (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p ^ 2 % 8 = 1 := by
  have := Nat.odd_iff.mp (hp.odd_of_ne_two h)
  have h8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases h8 with h8 | h8 | h8 | h8 <;> simp [Nat.pow_mod, h8]

theorem prime_mod_four_one_or_three (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p % 4 = 1 ∨ p % 4 = 3 := by
  have := hp.eq_two_or_odd
  omega

theorem prime_eq_sq_sub_sq_cases (p a b : ℕ) (hp : p.Prime) (h : a ^ 2 = b ^ 2 + p) : a = b + 1 ∧ p = 2 * b + 1 := by
  have := hp.two_le
  have hlt : b < a := by
    by_contra hc
    have := Nat.pow_le_pow_left (by omega : a ≤ b) 2
    omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have hp' : p = (k+1)*(2*b+k+1) := by nlinarith
  rw [hp'] at hp
  rcases Nat.prime_mul_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  obtain rfl : k = 0 := (by omega) <;> constructor <;> omega

theorem totient_mul_distinct_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : Nat.totient (p * q) = (p - 1) * (q - 1) := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hne), Nat.totient_prime hp, Nat.totient_prime hq]

theorem fermat_pseudoprime_341 : ¬ Nat.Prime 341 ∧ 2 ^ 340 % 341 = 1 := ⟨by norm_num, by rw [show (340:ℕ) = 10 * 34 from rfl, pow_mul, Nat.pow_mod]; norm_num⟩

theorem mersenne_eleven_not_prime : ¬ Nat.Prime (2 ^ 11 - 1) := by norm_num

theorem fermat_number_five_dvd_641 : 641 ∣ 2 ^ (2 ^ 5) + 1 := by norm_num

theorem odd_sq_add_odd_sq_mod_eight (a b : ℤ) (ha : Odd a) (hb : Odd b) : (a ^ 2 + b ^ 2) % 8 = 2 := by
  have h : ∀ x : ℤ, Odd x → x ^ 2 % 8 = 1 := by
    intro x hx
    have := Int.odd_iff.mp hx
    rw [pow_two, Int.mul_emod]
    rcases (by omega : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7) with h | h | h | h <;> rw [h] <;> norm_num
  have := h a ha
  have := h b hb
  omega

theorem modeq_inverse_unique (a x y n : ℤ) (hx : a * x ≡ 1 [ZMOD n]) (hy : a * y ≡ 1 [ZMOD n]) : x ≡ y [ZMOD n] := by
  simpa using (hy.symm.mul_left x).trans (show x * (a * y) ≡ 1 * y [ZMOD n] by rw [mul_left_comm, ← mul_assoc]; exact hx.mul_right y)

theorem prime_two_pow_thirteen_sub_one : Nat.Prime (2 ^ 13 - 1) := by
  norm_num

theorem not_prime_forty_one_poly : ¬ Nat.Prime (41 ^ 2 + 41 + 41) := by
  norm_num

theorem coprime_two_pow_of_odd (k m : ℕ) (h : Odd m) : Nat.Coprime (2 ^ k) m := (Nat.coprime_two_left.2 h).pow_left k

theorem gcd_1071_462 : Nat.gcd 1071 462 = 21 := rfl

theorem factorial_mul_factorial_dvd_factorial_two_mul (n : ℕ) : Nat.factorial n * Nat.factorial n ∣ Nat.factorial (2 * n) := two_mul n ▸ Nat.factorial_mul_factorial_dvd_factorial_add n n

theorem carmichael_561 : ¬ Nat.Prime 561 ∧ 5 ^ 560 % 561 = 1 := ⟨by norm_num, by rw [show 560 = 35 * 16 by rfl, pow_mul, Nat.pow_mod]; norm_num⟩

theorem zmod_seven_pow_six (a : ZMod 7) (h : a ≠ 0) : a ^ 6 = 1 := by revert a; decide

theorem gcd_add_two_mul_dvd_three (a b : ℕ) (h : Nat.Coprime a b) : Nat.gcd (a + 2 * b) (2 * a + b) ∣ 3 := by
  have h1 := Nat.gcd_dvd_left (a + 2 * b) (2 * a + b)
  have h2 := Nat.gcd_dvd_right (a + 2 * b) (2 * a + b)
  have h3 : _ ∣ 3 * b := (Nat.dvd_add_right h2).mp (by rw [show 2 * a + b + 3 * b = 2 * (a + 2 * b) by ring]; exact h1.mul_left 2)
  have h5 : _ ∣ 3 * a := (Nat.dvd_add_right h1).mp (by rw [show a + 2 * b + 3 * a = 2 * (2 * a + b) by ring]; exact h2.mul_left 2)
  simpa [Nat.gcd_mul_left, h.gcd_eq_one] using Nat.dvd_gcd h5 h3

theorem int_cancel_modeq_of_gcd_one (a b c m : ℤ) (h : a * c ≡ b * c [ZMOD m]) (hc : Int.gcd c m = 1) : a ≡ b [ZMOD m] := Int.modEq_iff_dvd.mpr ((Int.isCoprime_iff_gcd_eq_one.mpr hc).symm.dvd_of_dvd_mul_right (by rw [sub_mul]; exact Int.modEq_iff_dvd.mp h))

theorem eleven_dvd_three_pow_five_mul_sub_one (n : ℕ) : (11 : ℤ) ∣ 3 ^ (5 * n) - 1 := by simpa [pow_mul] using (Int.ModEq.pow n (by decide : (3:ℤ)^5 ≡ 1 [ZMOD 11])).symm.dvd

theorem sq_add_sq_add_prod_sq (n : ℤ) : n ^ 2 + (n + 1) ^ 2 + (n * (n + 1)) ^ 2 = (n ^ 2 + n + 1) ^ 2 := by
  ring

theorem exists_prime_gt_mod_four_eq_one (n : ℕ) : ∃ p : ℕ, p.Prime ∧ n < p ∧ p % 4 = 1 := let ⟨p, hp, hnp, h⟩ := Nat.exists_prime_gt_modEq_one n (by norm_num : (4:ℕ) ≠ 0)
  ⟨p, hp, hnp, h⟩

theorem card_divisors_thirty_six : (Nat.divisors 36).card = 9 := by decide

theorem coprime_two_pow_add_one_sub_one (n : ℕ) (hn : 0 < n) : Nat.Coprime (2 ^ n + 1) (2 ^ n - 1) := by
  rw [show 2^n+1 = (2^n-1)+2 by have := @Nat.one_le_two_pow n; omega, Nat.coprime_self_add_left, Nat.coprime_two_left]
  exact Nat.Even.sub_odd Nat.one_le_two_pow (Nat.even_pow.2 ⟨even_two, hn.ne'⟩) odd_one

theorem no_solution_sq_eq_three_sq_add_two : ¬ ∃ x y : ℤ, x ^ 2 = 3 * y ^ 2 + 2 := by
  rintro ⟨x, y, h⟩
  have h3 := Int.mul_emod x x 3
  rw [← sq x, h] at h3
  rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with h0 | h0 | h0 <;> rw [h0] at h3 <;> omega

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
  haveI := Fact.mk hp
  have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h
  push_cast at h0
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor <;> by_contra hne
  exacts [ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (x := (b : ZMod p)) (y := (a : ZMod p)) hne
      (by linear_combination h0) h4,
    ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (x := (a : ZMod p)) (y := (b : ZMod p)) hne
      (by linear_combination h0) h4]

theorem int_mul_pow_prime_sub_two_modeq_one (p : ℕ) (hp : p.Prime) (a : ℤ) (h : ¬ (p : ℤ) ∣ a) : a * a ^ (p - 2) ≡ 1 [ZMOD p] := by
  have key := Int.ModEq.pow_card_sub_one_eq_one hp ((Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd.mpr h).symm
  rwa [show p - 1 = p - 2 + 1 by have := hp.two_le; omega, pow_succ'] at key

theorem card_filter_dvd_Icc (n d : ℕ) : (Finset.filter (fun k => d ∣ k) (Finset.Icc 1 n)).card = n / d := Nat.Ioc_filter_dvd_card_eq_div n d

theorem lcm_one_to_ten : (Finset.Icc 1 10).lcm id = 2520 := by first | decide | rfl

theorem totient_two_mul_prime (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : Nat.totient (2 * p) = p - 1 := by
  rw [Nat.totient_mul ((Nat.coprime_primes Nat.prime_two hp).2 h.symm), Nat.totient_two, Nat.totient_prime hp, one_mul]

theorem six_dvd_cube_add_five_mul (n : ℤ) : 6 ∣ n ^ 3 + 5 * n := by
  rcases (by omega : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5) with h | h | h | h | h | h <;> simp [Int.dvd_iff_emod_eq_zero, h, pow_succ, Int.add_emod, Int.mul_emod]

theorem sq_ne_five_mul_add_two : ¬ ∃ x y : ℤ, x ^ 2 = 5 * y + 2 := by
  rintro ⟨x, y, h⟩
  have h2 : x ^ 2 % 5 = x % 5 * (x % 5) % 5 := by rw [pow_two, Int.mul_emod]
  rcases (by omega : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4) with h3 | h3 | h3 | h3 | h3 <;> rw [h3] at h2 <;> omega

theorem odd_sq_add_odd_sq_ne_sq (a b c : ℤ) (ha : Odd a) (hb : Odd b) : a ^ 2 + b ^ 2 ≠ c ^ 2 := by
  intro h
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨m, rfl⟩ := hb
  rcases Int.even_or_odd' c with ⟨n, rfl | rfl⟩ <;> ring_nf at h <;> omega

theorem two_mul_sum_range_succ (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
  rw [mul_comm, Finset.sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]

theorem no_sq_eq_neg_one_zmod_eleven : ¬ ∃ x : ZMod 11, x ^ 2 = -1 := by decide

theorem chicken_mcnugget_three_five (n : ℕ) (h : 8 ≤ n) : ∃ a b : ℕ, 3 * a + 5 * b = n := ⟨(n - 5 * (2 * n % 3)) / 3, 2 * n % 3, by omega⟩

theorem two_pow_mod_nine_cases (n : ℕ) : 2 ^ n % 9 = 1 ∨ 2 ^ n % 9 = 2 ∨ 2 ^ n % 9 = 4 ∨ 2 ^ n % 9 = 8 ∨ 2 ^ n % 9 = 7 ∨ 2 ^ n % 9 = 5 := by
  induction n <;> simp [pow_succ] <;> omega

theorem four_dvd_sq_add_sq_imp_even (a b : ℤ) (h : (4 : ℤ) ∣ a ^ 2 + b ^ 2) : Even a ∧ Even b := by
  have h' : (a ^ 2 + b ^ 2) % 4 = 0 := by omega
  rw [Int.add_emod, pow_two, pow_two, Int.mul_emod a a, Int.mul_emod b b] at h'
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rw [Int.even_iff, Int.even_iff]
  rcases ha with h1 | h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2 | h2 <;>
    simp [h1, h2] at h' <;> omega

theorem linear_congruence_seven_mul_mod_ten (x : ℤ) : 7 * x ≡ 1 [ZMOD 10] ↔ x ≡ 3 [ZMOD 10] := by
  unfold Int.ModEq
  omega

theorem six_dvd_cube_add_eleven_mul (n : ℤ) : 6 ∣ n ^ 3 + 11 * n := by
  apply Int.dvd_of_emod_eq_zero
  rcases (by omega : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5) with h | h | h | h | h | h <;>
  simp [pow_succ, Int.add_emod, Int.mul_emod, h]

theorem prime_dvd_two_pow_sub_two (p : ℕ) (hp : p.Prime) : p ∣ 2 ^ p - 2 := by
  haveI := Fact.mk hp
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.le_self_pow hp.ne_zero 2)]
  simp [ZMod.pow_card]

theorem minFac_ninety_one : Nat.minFac 91 = 7 := by norm_num

theorem prime_seven_thousand_nine_hundred_nineteen : Nat.Prime 7919 := by
  norm_num

theorem not_prime_thousand_and_one : ¬ Nat.Prime 1001 := by norm_num

theorem sum_divisors_thirty_six : ∑ d ∈ Nat.divisors 36, d = 91 := by decide

end NumberTheory
