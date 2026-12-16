import Mathlib

namespace NumberTheory

theorem crt_gen (m n a b : ℕ) (h : Nat.Coprime m n) : ∃ x : ℕ, (m ≠ 0 → n ≠ 0 → x < m * n) ∧ x ≡ a [MOD m] ∧ x ≡ b [MOD n] :=
  ⟨(Nat.chineseRemainder h a b).1, fun hm hn => Nat.chineseRemainder_lt_mul h a b hm hn, (Nat.chineseRemainder h a b).2⟩

theorem chinese_remainder_exists (m n a b : ℕ) (h : Nat.Coprime m n) : ∃ x : ℕ, x ≡ a [MOD m] ∧ x ≡ b [MOD n] := by
  obtain ⟨x, _, h2⟩ := crt_gen m n a b h
  exact ⟨x, h2⟩

theorem bezout_int_gcd_exists (a b : ℤ) : ∃ x y : ℤ, a * x + b * y = (Int.gcd a b : ℤ) := by
  exact ⟨Int.gcdA a b, Int.gcdB a b, (Int.gcd_eq_gcd_ab a b).symm⟩

theorem minFac_sq_le_of_not_prime (n : ℕ) (h1 : 1 < n) (h : ¬ n.Prime) : n.minFac ^ 2 ≤ n := by
  exact Nat.minFac_sq_le_self (by omega) h

theorem sq_mod_five_cases (n : ℤ) : (n % 5 = 0 ∧ n ^ 2 % 5 = 0) ∨ n ^ 2 % 5 = 1 ∨ n ^ 2 % 5 = 4 := by
  have h2 : n^2 % 5 = (n%5)*(n%5) % 5 := by rw [pow_two, Int.mul_emod]
  have h3 : n%5=0 ∨ n%5=1 ∨ n%5=2 ∨ n%5=3 ∨ n%5=4 := by omega
  rcases h3 with h3|h3|h3|h3|h3 <;> rw [h3] at h2 <;> omega

theorem pythagorean_triple_five_dvd_mul (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : 5 ∣ a * b * c := by
  have key : 5 ∣ a ∨ 5 ∣ b ∨ 5 ∣ c := by
    rcases sq_mod_five_cases a with ⟨ha, -⟩ | ha | ha <;>
      rcases sq_mod_five_cases b with ⟨hb, -⟩ | hb | hb <;>
      rcases sq_mod_five_cases c with ⟨hc, -⟩ | hc | hc <;> omega
  rcases key with k|k|k
  · exact (k.mul_right b).mul_right c
  · exact (k.mul_left a).mul_right c
  · exact k.mul_left _

theorem sum_divisors_twenty_eight : ∑ d ∈ Nat.divisors 28, d = 56 := by
  decide

theorem totient_two_mul_of_odd (n : ℕ) (h : Odd n) : Nat.totient (2 * n) = Nat.totient n := by
  have h2 : Nat.Coprime 2 n := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro hd
    have := Nat.odd_iff.mp h
    omega
  rw [Nat.totient_mul h2, Nat.totient_two, one_mul]

theorem pow_modEq_one_of_modEq_one {a m : ℕ} (h : a ≡ 1 [MOD m]) (n : ℕ) :
    a ^ n ≡ 1 [MOD m] := by
  simpa using h.pow n

theorem three_dvd_four_pow_sub_one (n : ℕ) : 3 ∣ 4 ^ n - 1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))).mp
    (pow_modEq_one_of_modEq_one (by decide) n).symm

theorem six_forty_one_dvd_fermat_five : 641 ∣ 2 ^ 32 + 1 := by
  norm_num

theorem crt_exists_lt_mul (m n a b : ℕ) (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) : ∃ x : ℕ, x < m * n ∧ x ≡ a [MOD m] ∧ x ≡ b [MOD n] := by
  obtain ⟨x, h1, h2⟩ := crt_gen m n a b h
  exact ⟨x, h1 hm.ne' hn.ne', h2⟩

theorem eight_dvd_odd_sq_sub_one_int (n : ℤ) (h : Odd n) : 8 ∣ n ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨r, hr⟩ := Int.even_mul_succ_self k
  exact ⟨r, by linear_combination 4 * hr⟩

theorem eight_dvd_odd_sq_sub_one_nat (n : ℕ) (h : Odd n) : 8 ∣ n ^ 2 - 1 := by
  have h1 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ h.pos
  have := eight_dvd_odd_sq_sub_one_int n (by exact_mod_cast h)
  exact Int.natCast_dvd_natCast.mp (by push_cast [Nat.cast_sub h1]; exact this)

theorem int_cube_mod_seven (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  have h3 : (n % 7) ^ 3 % 7 = n ^ 3 % 7 := ((Int.mod_modEq n 7).pow 3)
  rw [← h3]
  have h : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rcases h with h | h | h | h | h | h | h <;> rw [h] <;> norm_num

theorem int_fourth_pow_mod_five_of_not_dvd (n : ℤ) (h : ¬ 5 ∣ n) : n ^ 4 % 5 = 1 := by
  have e : n^4 % 5 = (n^2%5)*(n^2%5)%5 := by
    rw [show n^4 = n^2*n^2 by ring, Int.mul_emod]
  rcases sq_mod_five_cases n with ⟨h1, -⟩ | h1 | h1
  · omega
  all_goals (rw [h1] at e; omega)

theorem repunit_sum_modeq_nine (n : ℕ) : ∑ i ∈ Finset.range n, 10 ^ i ≡ n [MOD 9] := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h : 10 ^ k ≡ 1 [MOD 9] := by
      have := Nat.ModEq.pow k (show 10 ≡ 1 [MOD 9] from by decide)
      simpa using this
    exact Nat.ModEq.add ih h

theorem int_gcd_add_mul_self_right (a b k : ℤ) : Int.gcd a (b + k * a) = Int.gcd a b := by
  first
    | exact Int.gcd_add_mul_right_right a b k
    | exact Int.gcd_add_mul_self a b k
    | simp

theorem prime_sq_mod_twelve (p : ℕ) (hp : p.Prime) (h : 3 < p) : p ^ 2 % 12 = 1 := by
  have h2 : p % 2 ≠ 0 := by
    intro h0
    have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
  have h3 : p % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  have : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  rw [Nat.pow_mod]
  rcases this with h | h | h | h <;> simp [h]

theorem nine_dvd_iff_nine_dvd_digit_sum (n : ℕ) : 9 ∣ n ↔ 9 ∣ (Nat.digits 10 n).sum := by
  first
  | exact Nat.nine_dvd_iff n
  | exact (Nat.nine_dvd_iff n)
  | exact (by
      have h := Nat.modEq_nine_digits_sum n
      constructor
      · intro h1
        exact (Nat.modEq_zero_iff_dvd).1 (h.symm.trans ((Nat.modEq_zero_iff_dvd).2 h1))
      · intro h1
        exact (Nat.modEq_zero_iff_dvd).1 (h.trans ((Nat.modEq_zero_iff_dvd).2 h1)))

theorem exists_two_pow_mul_odd (n : ℕ) (h : n ≠ 0) : ∃ k m : ℕ, Odd m ∧ n = 2 ^ k * m := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨j, hj⟩ := he
      have hj0 : j ≠ 0 := by omega
      have hlt : j < n := by omega
      obtain ⟨k, m, hm, hk⟩ := ih j hlt hj0
      refine ⟨k + 1, m, hm, ?_⟩
      rw [hj, hk, pow_succ]
      ring
    · exact ⟨0, n, ho, by simp⟩

theorem three_dvd_of_three_dvd_sq (n : ℤ) (h : (3 : ℤ) ∣ n ^ 2) : (3 : ℤ) ∣ n := by
  have hp : Prime (3 : ℤ) := by
    exact_mod_cast Nat.prime_iff_prime_int.mp Nat.prime_three
  exact hp.dvd_of_dvd_pow h

theorem int_sq_ne_five_mul_sq_add_two (x y : ℤ) : x ^ 2 ≠ 5 * y ^ 2 + 2 := by
  intro h
  rcases sq_mod_five_cases x with h1|h1|h1 <;> omega

theorem dvd_ten_mul_add_iff_gen (n k a b : ℤ) (h : n ∣ 10 * k + 1) :
    n ∣ 10 * a + b ↔ n ∣ a - k * b :=
  ⟨fun h1 => by convert h1.linear_comb h (-k) a using 1; ring,
   fun h1 => by convert h1.linear_comb h 10 b using 1; ring⟩

theorem seven_dvd_ten_mul_add_iff (a b : ℤ) : (7 : ℤ) ∣ 10 * a + b ↔ (7 : ℤ) ∣ a - 2 * b := dvd_ten_mul_add_iff_gen 7 2 a b (by norm_num)

theorem eleven_dvd_ten_mul_add_iff (a b : ℤ) : (11 : ℤ) ∣ 10 * a + b ↔ (11 : ℤ) ∣ a - b := by simpa using dvd_ten_mul_add_iff_gen 11 1 a b (by norm_num)

theorem totient_two_pow (k : ℕ) (hk : 0 < k) : Nat.totient (2 ^ k) = 2 ^ (k - 1) := by
  rw [Nat.totient_prime_pow Nat.prime_two hk]
  simp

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

theorem mersenne_primality_examples : Nat.Prime (2 ^ 13 - 1) ∧ ¬ Nat.Prime (2 ^ 11 - 1) := by
  refine ⟨?_, ?_⟩
  · norm_num
  · norm_num

theorem twentyfour_dvd_odd_cube_sub_self (n : ℤ) (h : Odd n) : (24 : ℤ) ∣ n ^ 3 - n := by
  have h8 : (8 : ℤ) ∣ n ^ 3 - n := by
    rw [show n ^ 3 - n = n * (n ^ 2 - 1) by ring]
    exact (eight_dvd_odd_sq_sub_one_int n h).mul_left n
  have h3 : (3 : ℤ) ∣ n ^ 3 - n := by
    have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases this with h | h | h <;>
      simp [Int.dvd_iff_emod_eq_zero, pow_succ, Int.sub_emod, Int.mul_emod, h]
  rw [show (24 : ℤ) = 3 * 8 by norm_num]
  exact IsCoprime.mul_dvd (by rw [Int.isCoprime_iff_gcd_eq_one]; rfl) h3 h8

theorem card_divisors_sixty : (Nat.divisors 60).card = 12 := by
  first
    | decide
    | rfl
    | simp [Nat.divisors]

theorem totient_two_mul_prime (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : Nat.totient (2 * p) = p - 1 := by
  have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm h)
  rw [Nat.totient_mul hc, Nat.totient_prime hp, Nat.totient_two, one_mul]

theorem not_prime_cube_add_one (n : ℕ) (h : 1 < n) : ¬ Nat.Prime (n ^ 3 + 1) := by
  intro hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hd : (m + 2 + 1) ∣ (m + 2) ^ 3 + 1 := ⟨m^2 + 3*m + 3, by ring⟩
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h2
  · omega
  · have h3 : 0 ≤ m ^ 3 := Nat.zero_le _
    have h4 : 0 ≤ m ^ 2 := Nat.zero_le _
    nlinarith [h3, h4]

theorem int_gcd_add_sub_dvd_two_mul_gcd (a b : ℤ) : Int.gcd (a + b) (a - b) ∣ 2 * Int.gcd a b := by
  have ha : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ a + b := Int.gcd_dvd_left ..
  have hb : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ a - b := Int.gcd_dvd_right ..
  have h1 : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ 2 * a := by
    have := dvd_add ha hb
    have e : a + b + (a - b) = 2 * a := by ring
    rwa [e] at this
  have h2 : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ 2 * b := by
    have := dvd_sub ha hb
    have e : a + b - (a - b) = 2 * b := by ring
    rwa [e] at this
  have h3 : Int.gcd (a+b) (a-b) ∣ Int.gcd (2*a) (2*b) :=
    Int.dvd_gcd h1 h2
  rw [Int.gcd_mul_left] at h3
  simpa using h3

theorem primeFactors_mul_of_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) : (p * q).primeFactors = {p, q} := by
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
  all_goals (ext x; simp)

theorem three_pow_six_mul_modeq_one_seven (n : ℕ) : 3 ^ (6 * n) ≡ 1 [MOD 7] := by
  rw [pow_mul]
  exact pow_modEq_one_of_modEq_one (by decide) n

theorem odd_prime_mod_eight_cases (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
  have h2 : ¬ 2 ∣ p := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 2 hd with h1 | h1 <;> omega
  omega

end NumberTheory
