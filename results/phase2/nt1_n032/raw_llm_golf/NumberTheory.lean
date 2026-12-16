import Mathlib

namespace NumberTheory

theorem crt_gen (m n a b : ℕ) (h : Nat.Coprime m n) : ∃ x : ℕ, (m ≠ 0 → n ≠ 0 → x < m * n) ∧ x ≡ a [MOD m] ∧ x ≡ b [MOD n] := ⟨Nat.chineseRemainder h a b, Nat.chineseRemainder_lt_mul h a b, (Nat.chineseRemainder h a b).2⟩

theorem chinese_remainder_exists (m n a b : ℕ) (h : Nat.Coprime m n) : ∃ x : ℕ, x ≡ a [MOD m] ∧ x ≡ b [MOD n] := ⟨_, (Nat.chineseRemainder h a b).2⟩

theorem bezout_int_gcd_exists (a b : ℤ) : ∃ x y : ℤ, a * x + b * y = (Int.gcd a b : ℤ) := ⟨_, _, (Int.gcd_eq_gcd_ab a b).symm⟩

theorem minFac_sq_le_of_not_prime (n : ℕ) (h1 : 1 < n) (h : ¬ n.Prime) : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) h

theorem sq_mod_five_cases (n : ℤ) : (n % 5 = 0 ∧ n ^ 2 % 5 = 0) ∨ n ^ 2 % 5 = 1 ∨ n ^ 2 % 5 = 4 := by
  have h2 : n^2 % 5 = (n%5)*(n%5) % 5 := by rw [pow_two, Int.mul_emod]
  rcases (by omega : n%5=0 ∨ n%5=1 ∨ n%5=2 ∨ n%5=3 ∨ n%5=4) with h|h|h|h|h <;> rw [h] at h2 <;> omega

theorem pythagorean_triple_five_dvd_mul (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : 5 ∣ a * b * c := by
  have key : 5 ∣ a ∨ 5 ∣ b ∨ 5 ∣ c := by
    rcases sq_mod_five_cases a with ⟨ha, -⟩ | ha | ha <;>
      rcases sq_mod_five_cases b with ⟨hb, -⟩ | hb | hb <;>
      rcases sq_mod_five_cases c with ⟨hc, -⟩ | hc | hc <;> omega
  rcases key with k|k|k <;> simp [k, Dvd.dvd.mul_right, Dvd.dvd.mul_left]

theorem sum_divisors_twenty_eight : ∑ d ∈ Nat.divisors 28, d = 56 := rfl

theorem totient_two_mul_of_odd (n : ℕ) (h : Odd n) : Nat.totient (2 * n) = Nat.totient n := by
  rw [Nat.totient_mul (Nat.coprime_two_left.2 h), Nat.totient_two, one_mul]

theorem pow_modEq_one_of_modEq_one {a m : ℕ} (h : a ≡ 1 [MOD m]) (n : ℕ) :
    a ^ n ≡ 1 [MOD m] := by
  simpa using h.pow n

theorem three_dvd_four_pow_sub_one (n : ℕ) : 3 ∣ 4 ^ n - 1 := by simpa using Nat.sub_dvd_pow_sub_pow 4 1 n

theorem six_forty_one_dvd_fermat_five : 641 ∣ 2 ^ 32 + 1 := by
  norm_num

theorem crt_exists_lt_mul (m n a b : ℕ) (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) : ∃ x : ℕ, x < m * n ∧ x ≡ a [MOD m] ∧ x ≡ b [MOD n] := let ⟨x, h1, h2⟩ := crt_gen m n a b h
  ⟨x, h1 hm.ne' hn.ne', h2⟩

theorem eight_dvd_odd_sq_sub_one_int (n : ℤ) (h : Odd n) : 8 ∣ n ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨r, hr⟩ := Int.even_mul_succ_self k
  use r
  linear_combination 4 * hr

theorem eight_dvd_odd_sq_sub_one_nat (n : ℕ) (h : Odd n) : 8 ∣ n ^ 2 - 1 := Int.natCast_dvd_natCast.mp (by push_cast [Nat.cast_sub (Nat.one_le_pow _ _ h.pos)]; exact eight_dvd_odd_sq_sub_one_int n (by exact_mod_cast h))

theorem int_cube_mod_seven (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  have h3 : (n % 7) ^ 3 % 7 = n ^ 3 % 7 := ((Int.mod_modEq n 7).pow 3)
  rw [← h3]
  rcases (by omega : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6) with h | h | h | h | h | h | h <;> simp [h]

theorem int_fourth_pow_mod_five_of_not_dvd (n : ℤ) (h : ¬ 5 ∣ n) : n ^ 4 % 5 = 1 := by
  rcases (by omega : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4) with hr | hr | hr | hr <;>
    simp [pow_succ, Int.mul_emod, hr]

theorem repunit_sum_modeq_nine (n : ℕ) : ∑ i ∈ Finset.range n, 10 ^ i ≡ n [MOD 9] := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact ih.add (pow_modEq_one_of_modEq_one (by decide) k)

theorem int_gcd_add_mul_self_right (a b k : ℤ) : Int.gcd a (b + k * a) = Int.gcd a b := by simp

theorem prime_sq_mod_twelve (p : ℕ) (hp : p.Prime) (h : 3 < p) : p ^ 2 % 12 = 1 := by
  have h2 := hp.eq_one_or_self_of_dvd 2
  have h3 := hp.eq_one_or_self_of_dvd 3
  have : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  rw [Nat.pow_mod]
  rcases this with h | h | h | h <;> simp [h]

theorem nine_dvd_iff_nine_dvd_digit_sum (n : ℕ) : 9 ∣ n ↔ 9 ∣ (Nat.digits 10 n).sum := Nat.nine_dvd_iff n

theorem exists_two_pow_mul_odd (n : ℕ) (h : n ≠ 0) : ∃ k m : ℕ, Odd m ∧ n = 2 ^ k * m := Nat.exists_eq_two_pow_mul_odd h

theorem three_dvd_of_three_dvd_sq (n : ℤ) (h : (3 : ℤ) ∣ n ^ 2) : (3 : ℤ) ∣ n := Int.prime_three.dvd_of_dvd_pow h

theorem int_sq_ne_five_mul_sq_add_two (x y : ℤ) : x ^ 2 ≠ 5 * y ^ 2 + 2 := by
  have := sq_mod_five_cases x
  omega

theorem seven_dvd_ten_mul_add_iff (a b : ℤ) : (7 : ℤ) ∣ 10 * a + b ↔ (7 : ℤ) ∣ a - 2 * b := by
  omega

theorem eleven_dvd_ten_mul_add_iff (a b : ℤ) : (11 : ℤ) ∣ 10 * a + b ↔ (11 : ℤ) ∣ a - b := by omega

theorem totient_two_pow (k : ℕ) (hk : 0 < k) : Nat.totient (2 ^ k) = 2 ^ (k - 1) := by simp [Nat.totient_prime_pow Nat.prime_two hk]

theorem primeFactors_threehundred_sixty : Nat.primeFactors 360 = {2, 3, 5} := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hd, _⟩
    have h : p ∣ 2^3*3^2*5 := by
      norm_num
      exact hd
    rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
      · have := hp.dvd_of_dvd_pow h
        left
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this
      · have := hp.dvd_of_dvd_pow h
        right; left
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 this
    · right; right
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 h
  · rintro (rfl|rfl|rfl) <;> norm_num

theorem mersenne_primality_examples : Nat.Prime (2 ^ 13 - 1) ∧ ¬ Nat.Prime (2 ^ 11 - 1) := by norm_num

theorem twentyfour_dvd_odd_cube_sub_self (n : ℤ) (h : Odd n) : (24 : ℤ) ∣ n ^ 3 - n := by
  rw [show n ^ 3 - n = n * (n ^ 2 - 1) by ring]
  have h8 := (eight_dvd_odd_sq_sub_one_int n h).mul_left n
  have h3 : (3 : ℤ) ∣ n * (n ^ 2 - 1) := by
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;>
      simp [Int.dvd_iff_emod_eq_zero, pow_succ, Int.sub_emod, Int.mul_emod, h]
  generalize n * (n ^ 2 - 1) = m at *
  omega

theorem card_divisors_sixty : (Nat.divisors 60).card = 12 := by first | decide | rfl

theorem totient_two_mul_prime (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : Nat.totient (2 * p) = p - 1 := by
  rw [Nat.totient_mul ((Nat.coprime_primes Nat.prime_two hp).2 h.symm), Nat.totient_prime hp, Nat.totient_two, one_mul]

theorem not_prime_cube_add_one (n : ℕ) (h : 1 < n) : ¬ Nat.Prime (n ^ 3 + 1) := by
  intro hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rcases hp.eq_one_or_self_of_dvd (m + 3) ⟨m^2 + 3*m + 3, by ring⟩ with h | h <;>
    nlinarith [Nat.zero_le (m^3), Nat.zero_le (m^2)]

theorem int_gcd_add_sub_dvd_two_mul_gcd (a b : ℤ) : Int.gcd (a + b) (a - b) ∣ 2 * Int.gcd a b := by
  have ha : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ a + b := Int.gcd_dvd_left ..
  have hb : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ a - b := Int.gcd_dvd_right ..
  have h := Int.dvd_gcd (dvd_add ha hb) (dvd_sub ha hb)
  rw [show a + b + (a - b) = 2 * a by ring, show a + b - (a - b) = 2 * b by ring,
    Int.gcd_mul_left] at h
  simpa using h

theorem primeFactors_mul_of_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) : (p * q).primeFactors = {p, q} := by
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors, Finset.insert_eq]

theorem three_pow_six_mul_modeq_one_seven (n : ℕ) : 3 ^ (6 * n) ≡ 1 [MOD 7] := pow_mul 3 6 n ▸ pow_modEq_one_of_modEq_one (by decide) n

theorem odd_prime_mod_eight_cases (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
  have := hp.eq_two_or_odd
  omega

end NumberTheory
