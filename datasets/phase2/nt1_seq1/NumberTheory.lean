import Mathlib

namespace NumberTheory

theorem crt_exists_lt_mul (m n a b : ℕ) (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) : ∃ x : ℕ, x < m * n ∧ x ≡ a [MOD m] ∧ x ≡ b [MOD n] := by
  exact ⟨(Nat.chineseRemainder h a b : ℕ), Nat.chineseRemainder_lt_mul h a b hm.ne' hn.ne', (Nat.chineseRemainder h a b).2.1, (Nat.chineseRemainder h a b).2.2⟩

theorem three_dvd_of_three_dvd_sq (n : ℤ) (h : (3 : ℤ) ∣ n ^ 2) : (3 : ℤ) ∣ n := by
  have hp : Prime (3 : ℤ) := by
    have := Nat.prime_iff_prime_int.mp Nat.prime_three
    simpa using this
  exact hp.dvd_of_dvd_pow h

theorem totient_two_mul_prime (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : Nat.totient (2 * p) = p - 1 := by
  have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm h)
  rw [Nat.totient_mul hc, Nat.totient_prime hp, Nat.totient_two]
  simp

theorem primeFactors_mul_of_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) : (p * q).primeFactors = {p, q} := by
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
  first
    | rfl
    | simp [Finset.insert_eq]

theorem eight_dvd_odd_sq_sub_one_nat (n : ℕ) (h : Odd n) : 8 ∣ n ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := h
  have h2 : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
  obtain ⟨c, hc⟩ := h2
  have h3 : (2 * k + 1) ^ 2 = 8 * c + 1 := by nlinarith [hc]
  rw [h3, Nat.add_sub_cancel]
  exact Dvd.intro c rfl

theorem totient_two_pow (k : ℕ) (hk : 0 < k) : Nat.totient (2 ^ k) = 2 ^ (k - 1) := by
  rw [Nat.totient_prime_pow Nat.prime_two hk]
  simp

theorem chinese_remainder_exists (m n a b : ℕ) (h : Nat.Coprime m n) : ∃ x : ℕ, x ≡ a [MOD m] ∧ x ≡ b [MOD n] := by
  exact ⟨(Nat.chineseRemainder h a b : ℕ), (Nat.chineseRemainder h a b).2.1, (Nat.chineseRemainder h a b).2.2⟩

theorem int_gcd_add_sub_dvd_two_mul_gcd (a b : ℤ) : Int.gcd (a + b) (a - b) ∣ 2 * Int.gcd a b := by
  have h1 : ((Int.gcd (a + b) (a - b) : ℕ) : ℤ) ∣ a + b := Int.gcd_dvd_left ..
  have h2 : ((Int.gcd (a + b) (a - b) : ℕ) : ℤ) ∣ a - b := Int.gcd_dvd_right ..
  have h2a : ((Int.gcd (a + b) (a - b) : ℕ) : ℤ) ∣ 2 * a := by
    have e : 2 * a = (a + b) + (a - b) := by ring
    rw [e]; exact dvd_add h1 h2
  have h2b : ((Int.gcd (a + b) (a - b) : ℕ) : ℤ) ∣ 2 * b := by
    have e : 2 * b = (a + b) - (a - b) := by ring
    rw [e]; exact dvd_sub h1 h2
  have h3 := Int.dvd_gcd h2a h2b
  have h4 : Int.gcd (2 * a) (2 * b) = 2 * Int.gcd a b := by
    rw [Int.gcd_mul_left]; rfl
  rw [h4] at h3
  exact_mod_cast h3

theorem int_fourth_pow_mod_five_of_not_dvd (n : ℤ) (h : ¬ 5 ∣ n) : n ^ 4 % 5 = 1 := by
  have h5 : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h5 with h | h | h | h <;> simp [pow_succ, Int.mul_emod, h]

theorem prime_sq_mod_twelve (p : ℕ) (hp : p.Prime) (h : 3 < p) : p ^ 2 % 12 = 1 := by
  have h2 : ¬ 2 ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
  have h3 : ¬ 3 ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  have h5 : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  rw [pow_two, Nat.mul_mod]
  rcases h5 with h | h | h | h <;> simp [h]

theorem three_pow_six_mul_modeq_one_seven (n : ℕ) : 3 ^ (6 * n) ≡ 1 [MOD 7] := by
  have h : 3 ^ 6 ≡ 1 [MOD 7] := by decide
  have := h.pow n
  rw [one_pow] at this
  rw [pow_mul]
  exact this

theorem three_dvd_four_pow_sub_one (n : ℕ) : 3 ∣ 4 ^ n - 1 := by
  first
    | simpa using nat_sub_dvd_pow_sub_pow 4 1 n
    | (have h : 4 ^ n ≡ 1 ^ n [MOD 3] := Nat.ModEq.pow n (by decide)
       rw [one_pow] at h
       exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))).mp h.symm)

theorem mersenne_primality_examples : Nat.Prime (2 ^ 13 - 1) ∧ ¬ Nat.Prime (2 ^ 11 - 1) := by
  constructor
  · norm_num
  · first
      | norm_num
      | (intro h
         have h23 : 23 ∣ 2 ^ 11 - 1 := by norm_num
         have := h.eq_one_or_self_of_dvd 23 h23
         norm_num at this)

theorem int_sq_ne_five_mul_sq_add_two (x y : ℤ) : x ^ 2 ≠ 5 * y ^ 2 + 2 := by
  intro h
  have h1 : x ^ 2 % 5 = 2 := by
    rw [h]; omega
  have h5 : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  rcases h5 with h' | h' | h' | h' | h' <;> simp [pow_two, Int.mul_emod, h'] at h1

theorem not_prime_cube_add_one (n : ℕ) (h : 1 < n) : ¬ Nat.Prime (n ^ 3 + 1) := by
  intro hp
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hd : (k + 3) ∣ (k + 2) ^ 3 + 1 := ⟨k ^ 2 + 3 * k + 3, by ring⟩
  rcases hp.eq_one_or_self_of_dvd (k + 3) hd with h | h
  · omega
  · nlinarith [Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 2), Nat.zero_le k]

theorem primeFactors_threehundred_sixty : Nat.primeFactors 360 = {2, 3, 5} := by
  first
    | decide
    | (simp [Nat.primeFactors]; try decide)
    | (have h : (360 : ℕ) = (2 ^ 3 * 3 ^ 2) * 5 := by norm_num
       rw [h, Nat.primeFactors_mul (by norm_num) (by norm_num),
         Nat.primeFactors_mul (by norm_num) (by norm_num),
         Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
         Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three,
         Nat.Prime.primeFactors (by norm_num : Nat.Prime 5)]
       decide)

theorem minFac_sq_le_of_not_prime (n : ℕ) (h1 : 1 < n) (h : ¬ n.Prime) : n.minFac ^ 2 ≤ n := by
  exact Nat.minFac_sq_le_self (by omega) h

theorem sum_divisors_twenty_eight : ∑ d ∈ Nat.divisors 28, d = 56 := by
  decide

theorem totient_two_mul_of_odd (n : ℕ) (h : Odd n) : Nat.totient (2 * n) = Nat.totient n := by
  have hc : Nat.Coprime 2 n := by
    first
      | exact (Nat.coprime_two_left_iff_odd).mpr h
      | exact Nat.coprime_two_left.mpr h
      | exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
          have := Nat.odd_iff.mp h
          omega)
  rw [Nat.totient_mul hc, Nat.totient_two, one_mul]

theorem repunit_sum_modeq_nine (n : ℕ) : ∑ i ∈ Finset.range n, 10 ^ i ≡ n [MOD 9] := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h : 10 ^ k ≡ 1 ^ k [MOD 9] := Nat.ModEq.pow k (by decide)
    rw [one_pow] at h
    exact ih.add h

theorem pythagorean_triple_five_dvd_mul (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : 5 ∣ a * b * c := by
  by_contra hne
  have ha : ¬ (5 : ℤ) ∣ a := fun hd => hne (Dvd.dvd.mul_right (Dvd.dvd.mul_right hd b) c)
  have hb : ¬ (5 : ℤ) ∣ b := fun hd => hne (Dvd.dvd.mul_right (Dvd.dvd.mul_left hd a) c)
  have hc : ¬ (5 : ℤ) ∣ c := fun hd => hne (Dvd.dvd.mul_left hd _)
  have key : ∀ n : ℤ, ¬ (5 : ℤ) ∣ n → (n ^ 2 % 5 = 1 ∨ n ^ 2 % 5 = 4) := by
    intro n hn
    have h5 : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases h5 with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]
  have fa := key a ha
  have fb := key b hb
  have fc := key c hc
  omega

theorem bezout_int_gcd_exists (a b : ℤ) : ∃ x y : ℤ, a * x + b * y = (Int.gcd a b : ℤ) := by
  exact ⟨Int.gcdA a b, Int.gcdB a b, (Int.gcd_eq_gcd_ab a b).symm⟩

theorem six_forty_one_dvd_fermat_five : 641 ∣ 2 ^ 32 + 1 := by
  norm_num

theorem card_divisors_sixty : (Nat.divisors 60).card = 12 := by
  decide

theorem exists_two_pow_mul_odd (n : ℕ) (h : n ≠ 0) : ∃ k m : ℕ, Odd m ∧ n = 2 ^ k * m := by
  revert h
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h
    rcases Nat.even_or_odd n with ⟨j, hj⟩ | ho
    · obtain ⟨k, m, hm, hk⟩ := ih j (by omega) (by omega)
      refine ⟨k + 1, m, hm, ?_⟩
      rw [hj, hk]
      ring
    · exact ⟨0, n, ho, by simp⟩

theorem int_gcd_add_mul_self_right (a b k : ℤ) : Int.gcd a (b + k * a) = Int.gcd a b := by
  first
    | exact Int.gcd_add_mul_right_right a b k
    | (apply Nat.dvd_antisymm
       · have h1 : ((Int.gcd a (b + k * a) : ℕ) : ℤ) ∣ a := Int.gcd_dvd_left ..
         have h2 : ((Int.gcd a (b + k * a) : ℕ) : ℤ) ∣ b + k * a := Int.gcd_dvd_right ..
         have h3 : ((Int.gcd a (b + k * a) : ℕ) : ℤ) ∣ b := by
           have := dvd_sub h2 (Dvd.dvd.mul_left h1 k)
           simpa using this
         have := Int.dvd_gcd h1 h3
         exact_mod_cast this
       · have h1 : ((Int.gcd a b : ℕ) : ℤ) ∣ a := Int.gcd_dvd_left ..
         have h2 : ((Int.gcd a b : ℕ) : ℤ) ∣ b := Int.gcd_dvd_right ..
         have h3 : ((Int.gcd a b : ℕ) : ℤ) ∣ b + k * a :=
           dvd_add h2 (Dvd.dvd.mul_left h1 k)
         have := Int.dvd_gcd h1 h3
         exact_mod_cast this)

theorem seven_dvd_ten_mul_add_iff (a b : ℤ) : (7 : ℤ) ∣ 10 * a + b ↔ (7 : ℤ) ∣ a - 2 * b := by
  constructor
  · intro h
    omega
  · intro h
    omega

theorem odd_prime_mod_eight_cases (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
  have h2 : ¬ 2 ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd 2 hd with h' | h' <;> omega
  omega

theorem nine_dvd_iff_nine_dvd_digit_sum (n : ℕ) : 9 ∣ n ↔ 9 ∣ (Nat.digits 10 n).sum := by
  first
    | exact Nat.nine_dvd_iff n
    | exact (Nat.modEq_nine_digits_sum n).dvd_iff (dvd_refl 9)

theorem twentyfour_dvd_odd_cube_sub_self (n : ℤ) (h : Odd n) : (24 : ℤ) ∣ n ^ 3 - n := by
  have hk : n % 2 = 1 := by
    obtain ⟨k, hk⟩ := h
    omega
  have h24 : n % 24 = 1 ∨ n % 24 = 3 ∨ n % 24 = 5 ∨ n % 24 = 7 ∨ n % 24 = 9 ∨ n % 24 = 11 ∨ n % 24 = 13 ∨ n % 24 = 15 ∨ n % 24 = 17 ∨ n % 24 = 19 ∨ n % 24 = 21 ∨ n % 24 = 23 := by
    omega
  rw [Int.dvd_iff_emod_eq_zero]
  rcases h24 with h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp [pow_succ, Int.sub_emod, Int.mul_emod, h]

theorem int_cube_mod_seven (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  have h7 : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rcases h7 with h | h | h | h | h | h | h <;>
    first
      | (simp [pow_succ, Int.mul_emod, h]; done)
      | (simp [pow_succ, Int.mul_emod, h] <;> omega)

theorem eleven_dvd_ten_mul_add_iff (a b : ℤ) : (11 : ℤ) ∣ 10 * a + b ↔ (11 : ℤ) ∣ a - b := by
  constructor
  · intro h
    omega
  · intro h
    omega

end NumberTheory
