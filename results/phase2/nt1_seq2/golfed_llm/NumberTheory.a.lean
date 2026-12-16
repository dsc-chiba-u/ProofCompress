import Mathlib

namespace NumberTheory

theorem seven_dvd_ten_mul_add_iff (a b : ℤ) : (7 : ℤ) ∣ 10 * a + b ↔ (7 : ℤ) ∣ a - 2 * b := by omega

theorem sum_divisors_twenty_eight : ∑ d ∈ Nat.divisors 28, d = 56 := by decide +kernel

theorem pow_modEq_one {a m : ℕ} (h : a ≡ 1 [MOD m]) (n : ℕ) : a ^ n ≡ 1 [MOD m] := by
  simpa using h.pow n

theorem three_dvd_four_pow_sub_one (n : ℕ) : 3 ∣ 4 ^ n - 1 := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (pow_modEq_one (by decide) n))

theorem three_pow_six_mul_modeq_one_seven (n : ℕ) : 3 ^ (6 * n) ≡ 1 [MOD 7] := by rw [pow_mul]; exact pow_modEq_one (by decide) n

theorem nine_dvd_iff_nine_dvd_digit_sum (n : ℕ) : 9 ∣ n ↔ 9 ∣ (Nat.digits 10 n).sum := Nat.nine_dvd_iff n

theorem three_dvd_of_three_dvd_sq (n : ℤ) (h : (3 : ℤ) ∣ n ^ 2) : (3 : ℤ) ∣ n := Int.prime_three.dvd_of_dvd_pow h

theorem totient_two_pow (k : ℕ) (hk : 0 < k) : Nat.totient (2 ^ k) = 2 ^ (k - 1) := by simpa using Nat.totient_prime_pow Nat.prime_two hk

theorem eight_dvd_odd_sq_sub_one_nat (n : ℕ) (h : Odd n) : 8 ∣ n ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨m, hm⟩ := Nat.even_mul_succ_self k
  exact ⟨m, by rw [show (2*k+1)^2 = 4*(k*(k+1)) + 1 by ring, hm]; omega⟩

theorem int_gcd_add_sub_dvd_two_mul_gcd (a b : ℤ) : Int.gcd (a + b) (a - b) ∣ 2 * Int.gcd a b := by
  have hl := Int.gcd_dvd_left (a := a + b) (b := a - b)
  have hr := Int.gcd_dvd_right (a := a + b) (b := a - b)
  rw [show 2 * Int.gcd a b = Int.gcd (2*a) (2*b) by rw [Int.gcd_mul_left]; rfl]
  exact Int.dvd_gcd (by convert dvd_add hl hr using 1; ring) (by convert dvd_sub hl hr using 1; ring)

theorem minFac_sq_le_of_not_prime (n : ℕ) (h1 : 1 < n) (h : ¬ n.Prime) : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) h

theorem prime_sq_mod_twelve (p : ℕ) (hp : p.Prime) (h : 3 < p) : p ^ 2 % 12 = 1 := by
  have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).not.mpr (by omega)
  have h3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).not.mpr (by omega)
  rw [Nat.pow_mod]
  rcases (by omega : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11) with h | h | h | h <;> simp [h]

theorem repunit_sum_modeq_nine (n : ℕ) : ∑ i ∈ Finset.range n, 10 ^ i ≡ n [MOD 9] := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact ih.add (by rw [← one_pow k]; exact .pow k (by decide))

theorem int_cube_mod_seven (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  have h : n % 7 < 7 := by omega
  have h' : 0 ≤ n % 7 := by omega
  rw [pow_succ, pow_two, Int.mul_emod, Int.mul_emod n n]
  interval_cases n % 7 <;> simp

theorem int_sq_ne_five_mul_sq_add_two (x y : ℤ) : x ^ 2 ≠ 5 * y ^ 2 + 2 := by
  intro h
  rw [sq] at h
  have := Int.mul_emod x x 5
  have : 0 ≤ x % 5 := by omega
  have : x % 5 < 5 := by omega
  interval_cases x % 5 <;> omega

theorem six_forty_one_dvd_fermat_five : 641 ∣ 2 ^ 32 + 1 := by decide

theorem crt_exists_lt_mul (m n a b : ℕ) (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) : ∃ x : ℕ, x < m * n ∧ x ≡ a [MOD m] ∧ x ≡ b [MOD n] := ⟨_, Nat.chineseRemainder_lt_mul h a b hm.ne' hn.ne', (Nat.chineseRemainder h a b).2⟩

theorem bezout_int_gcd_exists (a b : ℤ) : ∃ x y : ℤ, a * x + b * y = (Int.gcd a b : ℤ) := ⟨_, _, (Int.gcd_eq_gcd_ab a b).symm⟩

theorem twentyfour_dvd_odd_cube_sub_self (n : ℤ) (h : Odd n) : (24 : ℤ) ∣ n ^ 3 - n := by
  obtain ⟨k, rfl⟩ := h
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).1
  push_cast
  generalize (k : ZMod 24) = x
  revert x
  decide

theorem chinese_remainder_exists (m n a b : ℕ) (h : Nat.Coprime m n) : ∃ x : ℕ, x ≡ a [MOD m] ∧ x ≡ b [MOD n] := ⟨_, (Nat.chineseRemainder h a b).2⟩

theorem mersenne_primality_examples : Nat.Prime (2 ^ 13 - 1) ∧ ¬ Nat.Prime (2 ^ 11 - 1) := by norm_num

lemma sq_mod_five_aux (x : ℤ) : x % 5 = 0 ∨ x ^ 2 % 5 = 1 ∨ x ^ 2 % 5 = 4 := by
  have h : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  rw [sq, Int.mul_emod]
  rcases h with h | h | h | h | h <;> simp [h]

theorem pythagorean_triple_five_dvd_mul (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : 5 ∣ a * b * c := by
  have key : 5 ∣ a ∨ 5 ∣ b ∨ 5 ∣ c := by
    rcases sq_mod_five_aux a with ha | ha | ha <;>
    rcases sq_mod_five_aux b with hb | hb | hb <;>
    rcases sq_mod_five_aux c with hc | hc | hc <;>
    omega
  rcases key with k | k | k
  exacts [(k.mul_right b).mul_right c, (k.mul_left a).mul_right c, k.mul_left _]

theorem card_divisors_sixty : (Nat.divisors 60).card = 12 := by decide +kernel

theorem not_prime_cube_add_one (n : ℕ) (h : 1 < n) : ¬ Nat.Prime (n ^ 3 + 1) := by
  intro hp
  have hd : n + 1 ∣ n ^ 3 + 1 := by
    simpa using Odd.nat_add_dvd_pow_add_pow n 1 (⟨1, by norm_num⟩ : Odd 3)
  rcases (Nat.dvd_prime hp).mp hd with h' | h'
  · omega
  · nlinarith [Nat.pow_lt_pow_right h (show 1 < 3 by norm_num)]

theorem primeFactors_threehundred_sixty : Nat.primeFactors 360 = {2, 3, 5} := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hd, _⟩
    rw [show (360 : ℕ) = 2 ^ 3 * 3 ^ 2 * 5 by norm_num] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · exact .inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
      · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h)))
    · exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h))
  · rintro (rfl | rfl | rfl) <;> norm_num

theorem primeFactors_mul_of_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) : (p * q).primeFactors = {p, q} := by
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors, Finset.insert_eq]

theorem eleven_dvd_ten_mul_add_iff (a b : ℤ) : (11 : ℤ) ∣ 10 * a + b ↔ (11 : ℤ) ∣ a - b := by omega

theorem totient_two_mul_prime (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : Nat.totient (2 * p) = p - 1 := by
  rw [Nat.totient_mul ((Nat.coprime_primes Nat.prime_two hp).mpr h.symm), Nat.totient_prime hp, Nat.totient_prime Nat.prime_two]
  simp

theorem int_gcd_add_mul_self_right (a b k : ℤ) : Int.gcd a (b + k * a) = Int.gcd a b := Int.gcd_add_mul_right_right a b k

theorem odd_prime_mod_eight_cases (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
  obtain ⟨k, rfl⟩ := hp.odd_of_ne_two h
  omega

theorem totient_two_mul_of_odd (n : ℕ) (h : Odd n) : Nat.totient (2 * n) = Nat.totient n := by
  rw [Nat.totient_mul (Nat.coprime_two_left.mpr h)]
  simp [Nat.totient_two]

theorem int_fourth_pow_mod_five_of_not_dvd (n : ℤ) (h : ¬ 5 ∣ n) : n ^ 4 % 5 = 1 := by
  rcases (by omega : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4) with h|h|h|h <;>
    simp [pow_succ, Int.mul_emod, h]

end NumberTheory
