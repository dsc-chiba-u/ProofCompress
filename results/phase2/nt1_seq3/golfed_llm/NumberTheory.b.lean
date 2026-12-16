import Mathlib

namespace NumberTheory

theorem minFac_sq_le_of_not_prime (n : ℕ) (h1 : 1 < n) (h : ¬ n.Prime) : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self h1.le h

theorem int_gcd_add_mul_self_right (a b k : ℤ) : Int.gcd a (b + k * a) = Int.gcd a b := Int.gcd_add_mul_right_right a b k

theorem totient_two_mul_of_odd (n : ℕ) (h : Odd n) : Nat.totient (2 * n) = Nat.totient n := by
  rw [Nat.totient_mul (Nat.coprime_two_left.2 h), Nat.totient_two, one_mul]

theorem eleven_dvd_ten_mul_add_iff (a b : ℤ) : (11 : ℤ) ∣ 10 * a + b ↔ (11 : ℤ) ∣ a - b := by omega

theorem twentyfour_dvd_odd_cube_sub_self (n : ℤ) (h : Odd n) : (24 : ℤ) ∣ n ^ 3 - n := by
  obtain ⟨k, hk⟩ := h
  have h3 : n % 24 = 1 ∨ n % 24 = 3 ∨ n % 24 = 5 ∨ n % 24 = 7 ∨ n % 24 = 9 ∨ n % 24 = 11 ∨ n % 24 = 13 ∨ n % 24 = 15 ∨ n % 24 = 17 ∨ n % 24 = 19 ∨ n % 24 = 21 ∨ n % 24 = 23 := by omega
  rcases h3 with h|h|h|h|h|h|h|h|h|h|h|h <;>
    simp [Int.dvd_iff_emod_eq_zero, Int.sub_emod, pow_succ, Int.mul_emod, h]

theorem pythagorean_triple_five_dvd_mul (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : 5 ∣ a * b * c := by
  have key : ∀ x y z : ZMod 5, x^2 + y^2 = z^2 → x * y * z = 0 := by decide
  have h' := congrArg (Int.cast : ℤ → ZMod 5) h
  push_cast at h'
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (a * b * c) 5).mp (by push_cast; exact key _ _ _ h')

theorem crt_exists_lt_mul (m n a b : ℕ) (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) : ∃ x : ℕ, x < m * n ∧ x ≡ a [MOD m] ∧ x ≡ b [MOD n] := ⟨_, Nat.chineseRemainder_lt_mul h a b hm.ne' hn.ne', (Nat.chineseRemainder h a b).2⟩

theorem eight_dvd_odd_sq_sub_one_nat (n : ℕ) (h : Odd n) : 8 ∣ n ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨m, hm⟩ := Nat.even_mul_succ_self k
  exact ⟨m, Nat.sub_eq_of_eq_add (by nlinarith [hm])⟩

theorem three_pow_six_mul_modeq_one_seven (n : ℕ) : 3 ^ (6 * n) ≡ 1 [MOD 7] := by
  simpa [pow_mul] using (show 3 ^ 6 ≡ 1 [MOD 7] by decide).pow n

theorem int_gcd_add_sub_dvd_two_mul_gcd (a b : ℤ) : Int.gcd (a + b) (a - b) ∣ 2 * Int.gcd a b := by
  have h1 : (Int.gcd (a + b) (a - b) : ℤ) ∣ a + b := Int.gcd_dvd_left ..
  have h2 : (Int.gcd (a + b) (a - b) : ℤ) ∣ a - b := Int.gcd_dvd_right ..
  have h5 : Int.gcd (a + b) (a - b) ∣ Int.gcd (2 * a) (2 * b) :=
    Int.dvd_gcd (by convert dvd_add h1 h2 using 1; ring) (by convert dvd_sub h1 h2 using 1; ring)
  simpa [Int.gcd_mul_left] using h5

theorem not_prime_cube_add_one (n : ℕ) (h : 1 < n) : ¬ Nat.Prime (n ^ 3 + 1) := by
  intro hp
  rcases (Nat.dvd_prime hp).mp (by simpa using Odd.nat_add_dvd_pow_add_pow n 1 (show Odd 3 by decide)) with h1 | h1 <;>
    nlinarith [pow_lt_pow_right₀ h (show 1 < 3 by norm_num)]

theorem sum_divisors_twenty_eight : ∑ d ∈ Nat.divisors 28, d = 56 := by decide

theorem six_forty_one_dvd_fermat_five : 641 ∣ 2 ^ 32 + 1 := by
  norm_num

theorem nine_dvd_iff_nine_dvd_digit_sum (n : ℕ) : 9 ∣ n ↔ 9 ∣ (Nat.digits 10 n).sum := Nat.nine_dvd_iff n

theorem primeFactors_pow_mul_insert {p a n : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hn : n ≠ 0) :
    (p ^ a * n).primeFactors = insert p n.primeFactors := by
  rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hn, Nat.primeFactors_prime_pow ha hp,
    Finset.insert_eq]

theorem primeFactors_threehundred_sixty : Nat.primeFactors 360 = {2, 3, 5} := by
  rw [show 360 = 2 ^ 3 * (3 ^ 2 * 5) by norm_num,
    primeFactors_pow_mul_insert Nat.prime_two three_ne_zero,
    primeFactors_pow_mul_insert Nat.prime_three two_ne_zero, Nat.prime_five.primeFactors] <;> decide

theorem mersenne_primality_examples : Nat.Prime (2 ^ 13 - 1) ∧ ¬ Nat.Prime (2 ^ 11 - 1) := by norm_num

theorem int_sq_ne_five_mul_sq_add_two (x y : ℤ) : x ^ 2 ≠ 5 * y ^ 2 + 2 := fun h => (by decide : ∀ a b : ZMod 5, a^2 ≠ 5*b^2+2) x y (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 5) h)

theorem odd_prime_mod_eight_cases (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by have := hp.eq_two_or_odd; omega

theorem three_dvd_of_three_dvd_sq (n : ℤ) (h : (3 : ℤ) ∣ n ^ 2) : (3 : ℤ) ∣ n := Int.prime_three.dvd_of_dvd_pow h

theorem exists_two_pow_mul_odd (n : ℕ) (h : n ≠ 0) : ∃ k m : ℕ, Odd m ∧ n = 2 ^ k * m := Nat.exists_eq_two_pow_mul_odd h

theorem chinese_remainder_exists (m n a b : ℕ) (h : Nat.Coprime m n) : ∃ x : ℕ, x ≡ a [MOD m] ∧ x ≡ b [MOD n] := ⟨_, (Nat.chineseRemainder h a b).2⟩

theorem repunit_sum_modeq_nine (n : ℕ) : ∑ i ∈ Finset.range n, 10 ^ i ≡ n [MOD 9] := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact ih.add (by simpa using (show 10 ≡ 1 [MOD 9] by decide).pow n)

theorem int_fourth_pow_mod_five_of_not_dvd (n : ℤ) (h : ¬ 5 ∣ n) : n ^ 4 % 5 = 1 := by
  rcases (by omega : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4) with h|h|h|h <;>
    simp [pow_succ, Int.mul_emod, h]

theorem prime_sq_mod_twelve (p : ℕ) (hp : p.Prime) (h : 3 < p) : p ^ 2 % 12 = 1 := by
  have := hp.eq_one_or_self_of_dvd 2
  have := hp.eq_one_or_self_of_dvd 3
  rcases (by omega : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11) with h|h|h|h <;>
    simp [pow_two, Nat.mul_mod, h]

theorem bezout_int_gcd_exists (a b : ℤ) : ∃ x y : ℤ, a * x + b * y = (Int.gcd a b : ℤ) := ⟨_, _, (Int.gcd_eq_gcd_ab a b).symm⟩

theorem card_divisors_sixty : (Nat.divisors 60).card = 12 := by decide

theorem totient_two_pow (k : ℕ) (hk : 0 < k) : Nat.totient (2 ^ k) = 2 ^ (k - 1) := by simp [Nat.totient_prime_pow Nat.prime_two hk]

theorem seven_dvd_ten_mul_add_iff (a b : ℤ) : (7 : ℤ) ∣ 10 * a + b ↔ (7 : ℤ) ∣ a - 2 * b := by omega

theorem three_dvd_four_pow_sub_one (n : ℕ) : 3 ∣ 4 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

theorem int_cube_mod_seven (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  have := Int.emod_nonneg n (by norm_num : (7:ℤ) ≠ 0)
  have := Int.emod_lt_of_pos n (by norm_num : (0:ℤ) < 7)
  interval_cases h : n % 7 <;> simp [pow_succ, Int.mul_emod, h]

theorem totient_two_mul_prime (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : Nat.totient (2 * p) = p - 1 := by
  rw [Nat.totient_mul ((Nat.coprime_primes Nat.prime_two hp).2 h.symm), Nat.totient_two, Nat.totient_prime hp, one_mul]

theorem primeFactors_mul_of_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) : (p * q).primeFactors = {p, q} := by
  simpa [hq.primeFactors] using primeFactors_pow_mul_insert hp one_ne_zero hq.ne_zero

end NumberTheory
