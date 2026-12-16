import Mathlib

namespace NumberTheory

theorem seven_dvd_ten_mul_add_iff (a b : ℤ) : (7 : ℤ) ∣ 10 * a + b ↔ (7 : ℤ) ∣ a - 2 * b := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨12 * k - (17 * a + 2 * b), by linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨10 * k + 3 * b, by linarith⟩

theorem sum_divisors_twenty_eight : ∑ d ∈ Nat.divisors 28, d = 56 := by
  first
  | decide
  | rfl
  | (have h : Nat.divisors 28 = {1, 2, 4, 7, 14, 28} := by decide +kernel
     rw [h]; rfl)
  | decide +kernel

theorem three_dvd_four_pow_sub_one (n : ℕ) : 3 ∣ 4 ^ n - 1 := by
  first
  | simpa using nat_sub_dvd_pow_sub_pow 4 1 n
  | (have h : 4 ≡ 1 [MOD 3] := by decide
     have h2 := (h.pow n).symm
     rw [one_pow] at h2
     exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))).mp h2)

theorem three_pow_six_mul_modeq_one_seven (n : ℕ) : 3 ^ (6 * n) ≡ 1 [MOD 7] := by
  rw [pow_mul]
  have h : 3 ^ 6 ≡ 1 [MOD 7] := by
    first
    | decide
    | (unfold Nat.ModEq; norm_num)
  have h2 := h.pow n
  rw [one_pow] at h2
  exact h2

theorem nine_dvd_iff_nine_dvd_digit_sum (n : ℕ) : 9 ∣ n ↔ 9 ∣ (Nat.digits 10 n).sum := by
  first
  | exact Nat.nine_dvd_iff n
  | exact (Nat.modEq_nine_digits_sum n).dvd_iff (dvd_refl 9)

theorem three_dvd_of_three_dvd_sq (n : ℤ) (h : (3 : ℤ) ∣ n ^ 2) : (3 : ℤ) ∣ n := by
  have hp : Prime (3 : ℤ) := by
    first
    | exact Int.prime_three
    | exact Nat.prime_iff_prime_int.mp Nat.prime_three
    | (have := Nat.prime_iff_prime_int.mp Nat.prime_three
       simpa using this)
  exact hp.dvd_of_dvd_pow h

theorem totient_two_pow (k : ℕ) (hk : 0 < k) : Nat.totient (2 ^ k) = 2 ^ (k - 1) := by
  have h := Nat.totient_prime_pow Nat.prime_two hk
  simpa using h

theorem eight_dvd_odd_sq_sub_one_nat (n : ℕ) (h : Odd n) : 8 ∣ n ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨m, hm⟩ := Nat.even_mul_succ_self k
  have h1 : (2*k+1)^2 = 4*(k*(k+1)) + 1 := by ring
  rw [h1, hm]
  exact ⟨m, by omega⟩

theorem int_gcd_add_sub_dvd_two_mul_gcd (a b : ℤ) : Int.gcd (a + b) (a - b) ∣ 2 * Int.gcd a b := by
  have hl := Int.gcd_dvd_left (a := a + b) (b := a - b)
  have hr := Int.gcd_dvd_right (a := a + b) (b := a - b)
  have h1 : ((Int.gcd (a + b) (a - b) : ℕ) : ℤ) ∣ 2 * a := by
    have := dvd_add hl hr
    have e : a + b + (a - b) = 2 * a := by ring
    rw [e] at this
    exact this
  have h2 : ((Int.gcd (a + b) (a - b) : ℕ) : ℤ) ∣ 2 * b := by
    have := dvd_sub hl hr
    have e : a + b - (a - b) = 2 * b := by ring
    rw [e] at this
    exact this
  have h : Int.gcd (a + b) (a - b) ∣ Int.gcd (2 * a) (2 * b) :=
    Int.dvd_gcd h1 h2
  have h3 : Int.gcd (2 * a) (2 * b) = 2 * Int.gcd a b := by
    rw [Int.gcd_mul_left]; rfl
  rw [h3] at h
  exact h

theorem minFac_sq_le_of_not_prime (n : ℕ) (h1 : 1 < n) (h : ¬ n.Prime) : n.minFac ^ 2 ≤ n := by
  exact Nat.minFac_sq_le_self (by omega) h

theorem prime_sq_mod_twelve (p : ℕ) (hp : p.Prime) (h : 3 < p) : p ^ 2 % 12 = 1 := by
  have h2 : ¬ 2 ∣ p := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    omega
  have h3 : ¬ 3 ∣ p := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    omega
  have h : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  rw [Nat.pow_mod]
  rcases h with h | h | h | h <;> simp [h]

theorem repunit_sum_modeq_nine (n : ℕ) : ∑ i ∈ Finset.range n, 10 ^ i ≡ n [MOD 9] := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h : 10 ≡ 1 [MOD 9] := by decide
    have h2 := h.pow k
    rw [one_pow] at h2
    exact ih.add h2

theorem int_cube_mod_seven (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  have h : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  have e : n ^ 3 = n * n * n := by ring
  rw [e, Int.mul_emod, Int.mul_emod n n]
  rcases h with h | h | h | h | h | h | h <;> simp [h]

theorem int_sq_ne_five_mul_sq_add_two (x y : ℤ) : x ^ 2 ≠ 5 * y ^ 2 + 2 := by
  intro h
  have e : x ^ 2 = x * x := by ring
  rw [e] at h
  have hm : (x * x) % 5 = ((x % 5) * (x % 5)) % 5 := Int.mul_emod _ _ _
  have h5 : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  rcases h5 with h5 | h5 | h5 | h5 | h5 <;> rw [h5] at hm <;> omega

theorem six_forty_one_dvd_fermat_five : 641 ∣ 2 ^ 32 + 1 := by
  first
  | norm_num
  | decide
  | exact ⟨6700417, by norm_num⟩

theorem crt_exists_lt_mul (m n a b : ℕ) (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) : ∃ x : ℕ, x < m * n ∧ x ≡ a [MOD m] ∧ x ≡ b [MOD n] := by
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder h a b
  have hmod : k % (m * n) ≡ k [MOD m * n] := Nat.mod_modEq k (m * n)
  refine ⟨k % (m * n), Nat.mod_lt _ (Nat.mul_pos hm hn), ?_, ?_⟩
  · exact (Nat.ModEq.of_mul_right n hmod).trans hk1
  · exact (Nat.ModEq.of_mul_left m hmod).trans hk2

theorem bezout_int_gcd_exists (a b : ℤ) : ∃ x y : ℤ, a * x + b * y = (Int.gcd a b : ℤ) := by
  exact ⟨Int.gcdA a b, Int.gcdB a b, (Int.gcd_eq_gcd_ab a b).symm⟩

theorem twentyfour_dvd_odd_cube_sub_self (n : ℤ) (h : Odd n) : (24 : ℤ) ∣ n ^ 3 - n := by
  obtain ⟨k, hk⟩ := h
  have hc : n % 24 = 1 ∨ n % 24 = 3 ∨ n % 24 = 5 ∨ n % 24 = 7 ∨ n % 24 = 9 ∨ n % 24 = 11 ∨ n % 24 = 13 ∨ n % 24 = 15 ∨ n % 24 = 17 ∨ n % 24 = 19 ∨ n % 24 = 21 ∨ n % 24 = 23 := by omega
  rw [Int.dvd_iff_emod_eq_zero]
  have e : n ^ 3 - n = n * n * n - n := by ring
  rw [e, Int.sub_emod, Int.mul_emod, Int.mul_emod n n]
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]

theorem chinese_remainder_exists (m n a b : ℕ) (h : Nat.Coprime m n) : ∃ x : ℕ, x ≡ a [MOD m] ∧ x ≡ b [MOD n] := by
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder h a b
  exact ⟨k, hk1, hk2⟩

theorem mersenne_primality_examples : Nat.Prime (2 ^ 13 - 1) ∧ ¬ Nat.Prime (2 ^ 11 - 1) := by
  constructor
  · norm_num
  · first
    | norm_num
    | (intro h
       have h23 : (23 : ℕ) ∣ 2 ^ 11 - 1 := by norm_num
       have := h.eq_one_or_self_of_dvd 23 h23
       omega)

lemma sq_mod_five_aux (x : ℤ) : x % 5 = 0 ∨ x ^ 2 % 5 = 1 ∨ x ^ 2 % 5 = 4 := by
  have h : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  have e : x ^ 2 = x * x := by ring
  rw [e, Int.mul_emod]
  rcases h with h | h | h | h | h <;> simp [h]

theorem pythagorean_triple_five_dvd_mul (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : 5 ∣ a * b * c := by
  have key : 5 ∣ a ∨ 5 ∣ b ∨ 5 ∣ c := by
    rcases sq_mod_five_aux a with ha | ha | ha <;>
    rcases sq_mod_five_aux b with hb | hb | hb <;>
    rcases sq_mod_five_aux c with hc | hc | hc <;>
    first
    | (left; omega)
    | (right; left; omega)
    | (right; right; omega)
    | (exfalso; omega)
  rcases key with k | k | k
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left k b) c
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right k a) c
  · exact dvd_mul_of_dvd_right k _

theorem card_divisors_sixty : (Nat.divisors 60).card = 12 := by
  first
  | decide +kernel
  | rfl
  | decide
  | (simp [Nat.divisors]; decide)

theorem not_prime_cube_add_one (n : ℕ) (h : 1 < n) : ¬ Nat.Prime (n ^ 3 + 1) := by
  intro hp
  have hd : n + 1 ∣ n ^ 3 + 1 := by
    simpa using Odd.nat_add_dvd_pow_add_pow n 1 (⟨1, by norm_num⟩ : Odd 3)
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · omega
  · have e : n ^ 3 = n * n * n := by ring
    have h2 : n * n ≥ 4 := by nlinarith
    have h3 : n ^ 3 = n := by omega
    rw [e] at h3
    nlinarith

theorem primeFactors_threehundred_sixty : Nat.primeFactors 360 = {2, 3, 5} := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hd, _⟩
    have e : (360 : ℕ) = 2 ^ 3 * 3 ^ 2 * 5 := by norm_num
    rw [e] at hd
    rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
    · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
      · left
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
      · right; left
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h)
    · right; right
      exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h
  · rintro (rfl | rfl | rfl) <;> refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem primeFactors_mul_of_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) : (p * q).primeFactors = {p, q} := by
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
  ext x
  simp

theorem eleven_dvd_ten_mul_add_iff (a b : ℤ) : (11 : ℤ) ∣ 10 * a + b ↔ (11 : ℤ) ∣ a - b := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨a - k, by linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨a - k, by linarith⟩

theorem totient_two_mul_prime (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : Nat.totient (2 * p) = p - 1 := by
  have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm h)
  rw [Nat.totient_mul hc, Nat.totient_prime hp, Nat.totient_prime Nat.prime_two]
  simp

theorem int_gcd_add_mul_self_right (a b k : ℤ) : Int.gcd a (b + k * a) = Int.gcd a b := by
  first
  | exact Int.gcd_add_mul_right_right a b k
  | (apply Nat.dvd_antisymm
     · have h1 := Int.gcd_dvd_left (a := a) (b := b + k * a)
       have h2 := Int.gcd_dvd_right (a := a) (b := b + k * a)
       refine Int.dvd_gcd h1 ?_
       have := dvd_sub h2 (dvd_mul_of_dvd_right h1 k)
       simpa using this
     · have h1 := Int.gcd_dvd_left (a := a) (b := b)
       have h2 := Int.gcd_dvd_right (a := a) (b := b)
       exact Int.dvd_gcd h1 (dvd_add h2 (dvd_mul_of_dvd_right h1 k)))

theorem odd_prime_mod_eight_cases (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
  have h2 : ¬ 2 ∣ p := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    omega
  omega

theorem totient_two_mul_of_odd (n : ℕ) (h : Odd n) : Nat.totient (2 * n) = Nat.totient n := by
  have hc : Nat.Coprime 2 n := by
    first
    | exact (Nat.coprime_two_left_iff_odd).mpr h
    | exact Nat.coprime_two_left.mpr h
    | (obtain ⟨k, rfl⟩ := h
       simp [Nat.coprime_mul_iff_right])
  rw [Nat.totient_mul hc]
  simp [Nat.totient_two]

theorem int_fourth_pow_mod_five_of_not_dvd (n : ℤ) (h : ¬ 5 ∣ n) : n ^ 4 % 5 = 1 := by
  have h0 : n % 5 ≠ 0 := by
    intro h0
    apply h
    exact Int.dvd_of_emod_eq_zero h0
  have hc : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  have h' : n ≡ (n % 5) [ZMOD 5] := (Int.mod_modEq n 5).symm
  have h4 := h'.pow 4
  unfold Int.ModEq at h4
  rw [h4]
  rcases hc with hc | hc | hc | hc <;> rw [hc] <;> norm_num

end NumberTheory
