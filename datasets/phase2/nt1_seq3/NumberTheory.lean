import Mathlib

namespace NumberTheory

theorem minFac_sq_le_of_not_prime (n : ℕ) (h1 : 1 < n) (h : ¬ n.Prime) : n.minFac ^ 2 ≤ n := by
  exact Nat.minFac_sq_le_self (by omega) h

theorem int_gcd_add_mul_self_right (a b k : ℤ) : Int.gcd a (b + k * a) = Int.gcd a b := by
  first
  | exact Int.gcd_add_mul_right_right a b k
  | (apply Nat.dvd_antisymm
     · rw [← Int.natCast_dvd_natCast]
       have h1 : (Int.gcd a (b + k * a) : ℤ) ∣ a := Int.gcd_dvd_left ..
       have h2 : (Int.gcd a (b + k * a) : ℤ) ∣ b + k * a := Int.gcd_dvd_right ..
       exact Int.dvd_gcd h1 ((dvd_add_left (dvd_mul_of_dvd_right h1 k)).mp h2)
     · rw [← Int.natCast_dvd_natCast]
       have h1 : (Int.gcd a b : ℤ) ∣ a := Int.gcd_dvd_left ..
       have h2 : (Int.gcd a b : ℤ) ∣ b := Int.gcd_dvd_right ..
       exact Int.dvd_gcd h1 (dvd_add h2 (dvd_mul_of_dvd_right h1 k)))

theorem totient_two_mul_of_odd (n : ℕ) (h : Odd n) : Nat.totient (2 * n) = Nat.totient n := by
  have hc : Nat.Coprime 2 n := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    have := Nat.odd_iff.mp h
    omega
  rw [Nat.totient_mul hc, Nat.totient_two, one_mul]

theorem eleven_dvd_ten_mul_add_iff (a b : ℤ) : (11 : ℤ) ∣ 10 * a + b ↔ (11 : ℤ) ∣ a - b := by
  constructor
  · intro h
    have e : a - b = 11 * a - (10 * a + b) := by ring
    rw [e]
    exact dvd_sub (dvd_mul_right _ _) h
  · intro h
    have e : 10 * a + b = 11 * a - (a - b) := by ring
    rw [e]
    exact dvd_sub (dvd_mul_right _ _) h

theorem twentyfour_dvd_odd_cube_sub_self (n : ℤ) (h : Odd n) : (24 : ℤ) ∣ n ^ 3 - n := by
  obtain ⟨k, hk⟩ := h
  have h2 : n % 2 = 1 := by omega
  have h3 : n % 24 = 1 ∨ n % 24 = 3 ∨ n % 24 = 5 ∨ n % 24 = 7 ∨ n % 24 = 9 ∨ n % 24 = 11 ∨ n % 24 = 13 ∨ n % 24 = 15 ∨ n % 24 = 17 ∨ n % 24 = 19 ∨ n % 24 = 21 ∨ n % 24 = 23 := by omega
  rcases h3 with h|h|h|h|h|h|h|h|h|h|h|h <;>
    simp [Int.dvd_iff_emod_eq_zero, Int.sub_emod, pow_succ, Int.mul_emod, h]

theorem pythagorean_triple_five_dvd_mul (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : 5 ∣ a * b * c := by
  have key : ∀ x y z : ZMod 5, x^2 + y^2 = z^2 → x * y * z = 0 := by decide
  have h' := congrArg (Int.cast : ℤ → ZMod 5) h
  push_cast at h'
  have h2 := key _ _ _ h'
  have h3 : ((a * b * c : ℤ) : ZMod 5) = 0 := by
    push_cast
    exact h2
  have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a * b * c) 5).mp h3
  exact_mod_cast h4

theorem crt_exists_lt_mul (m n a b : ℕ) (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) : ∃ x : ℕ, x < m * n ∧ x ≡ a [MOD m] ∧ x ≡ b [MOD n] := by
  exact ⟨(Nat.chineseRemainder h a b : ℕ), Nat.chineseRemainder_lt_mul h a b hm.ne' hn.ne',
    (Nat.chineseRemainder h a b).2.1, (Nat.chineseRemainder h a b).2.2⟩

theorem eight_dvd_odd_sq_sub_one_nat (n : ℕ) (h : Odd n) : 8 ∣ n ^ 2 - 1 := by
  obtain ⟨k, hk⟩ := h
  subst hk
  have e : (2*k+1)^2 - 1 = 4*(k*(k+1)) := by
    apply Nat.sub_eq_of_eq_add
    ring
  rw [e]
  obtain ⟨m, hm⟩ := Nat.even_mul_succ_self k
  rw [hm]
  exact ⟨m, by omega⟩

theorem three_pow_six_mul_modeq_one_seven (n : ℕ) : 3 ^ (6 * n) ≡ 1 [MOD 7] := by
  rw [pow_mul]
  have h : 3 ^ 6 ≡ 1 [MOD 7] := by
    unfold Nat.ModEq
    norm_num
  simpa using h.pow n

theorem int_gcd_add_sub_dvd_two_mul_gcd (a b : ℤ) : Int.gcd (a + b) (a - b) ∣ 2 * Int.gcd a b := by
  have h1 : (Int.gcd (a + b) (a - b) : ℤ) ∣ a + b := Int.gcd_dvd_left ..
  have h2 : (Int.gcd (a + b) (a - b) : ℤ) ∣ a - b := Int.gcd_dvd_right ..
  have h3 : (Int.gcd (a + b) (a - b) : ℤ) ∣ 2 * a := by
    have e : 2 * a = (a + b) + (a - b) := by ring
    rw [e]
    exact dvd_add h1 h2
  have h4 : (Int.gcd (a + b) (a - b) : ℤ) ∣ 2 * b := by
    have e : 2 * b = (a + b) - (a - b) := by ring
    rw [e]
    exact dvd_sub h1 h2
  have h5 : Int.gcd (a + b) (a - b) ∣ Int.gcd (2 * a) (2 * b) := Int.dvd_gcd h3 h4
  have h6 : Int.gcd (2 * a) (2 * b) = 2 * Int.gcd a b := by
    rw [Int.gcd_mul_left]
    first
    | rfl
    | simp
  rw [h6] at h5
  exact h5

theorem not_prime_cube_add_one (n : ℕ) (h : 1 < n) : ¬ Nat.Prime (n ^ 3 + 1) := by
  intro hp
  have hd : n + 1 ∣ n ^ 3 + 1 := by
    have := Odd.nat_add_dvd_pow_add_pow n 1 (show Odd 3 by decide)
    simpa using this
  rcases (Nat.dvd_prime hp).mp hd with h1 | h1
  · omega
  · have e : n ^ 3 = n * n * n := by ring
    have h2 : n ^ 3 = n := by omega
    rw [e] at h2
    nlinarith

theorem sum_divisors_twenty_eight : ∑ d ∈ Nat.divisors 28, d = 56 := by
  first
  | decide
  | rfl
  | simp [Nat.divisors]
  | norm_num [Nat.divisors]

theorem six_forty_one_dvd_fermat_five : 641 ∣ 2 ^ 32 + 1 := by
  norm_num

theorem nine_dvd_iff_nine_dvd_digit_sum (n : ℕ) : 9 ∣ n ↔ 9 ∣ (Nat.digits 10 n).sum := by
  first
  | exact Nat.nine_dvd_iff n
  | exact (Nat.ModEq.dvd_iff (Nat.modEq_nine_digits_sum n) (dvd_refl 9))

theorem primeFactors_threehundred_sixty : Nat.primeFactors 360 = {2, 3, 5} := by
  have h : (360 : ℕ) = 2 ^ 3 * 3 ^ 2 * 5 := by norm_num
  rw [h, Nat.primeFactors_mul (by norm_num : (2 ^ 3 * 3 ^ 2 : ℕ) ≠ 0) (by norm_num : (5 : ℕ) ≠ 0),
    Nat.primeFactors_mul (by norm_num : (2 ^ 3 : ℕ) ≠ 0) (by norm_num : (3 ^ 2 : ℕ) ≠ 0),
    Nat.primeFactors_prime_pow (by norm_num : (3 : ℕ) ≠ 0) Nat.prime_two,
    Nat.primeFactors_prime_pow (by norm_num : (2 : ℕ) ≠ 0) Nat.prime_three,
    Nat.Prime.primeFactors (by norm_num : Nat.Prime 5)]
  first
  | decide
  | (ext x; simp; omega)

theorem mersenne_primality_examples : Nat.Prime (2 ^ 13 - 1) ∧ ¬ Nat.Prime (2 ^ 11 - 1) := by
  constructor
  · norm_num
  · first
    | norm_num
    | (intro h
       have h23 : 23 ∣ 2 ^ 11 - 1 := by norm_num
       have := (Nat.dvd_prime h).mp h23
       norm_num at this)

theorem int_sq_ne_five_mul_sq_add_two (x y : ℤ) : x ^ 2 ≠ 5 * y ^ 2 + 2 := by
  have key : ∀ x y : ZMod 5, x^2 ≠ 5 * y^2 + 2 := by decide
  intro h
  have h' := congrArg (Int.cast : ℤ → ZMod 5) h
  push_cast at h'
  exact key _ _ h'

theorem odd_prime_mod_eight_cases (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
  rcases hp.eq_two_or_odd with h2 | h2
  · exact absurd h2 h
  · omega

theorem three_dvd_of_three_dvd_sq (n : ℤ) (h : (3 : ℤ) ∣ n ^ 2) : (3 : ℤ) ∣ n := by
  have hp : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  exact hp.dvd_of_dvd_pow h

theorem exists_two_pow_mul_odd (n : ℕ) (h : n ≠ 0) : ∃ k m : ℕ, Odd m ∧ n = 2 ^ k * m := by
  first
  | exact Nat.exists_eq_two_pow_mul_odd h
  | (induction n using Nat.strong_induction_on with
     | _ n ih =>
      rcases Nat.even_or_odd n with he | ho
      · obtain ⟨j, hj⟩ := he
        have hj0 : j ≠ 0 := by omega
        have hjl : j < n := by omega
        obtain ⟨k, m, hm, hkm⟩ := ih j hjl hj0
        refine ⟨k + 1, m, hm, ?_⟩
        have e : 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := by ring
        rw [e]
        omega
      · exact ⟨0, n, ho, by simp⟩)

theorem chinese_remainder_exists (m n a b : ℕ) (h : Nat.Coprime m n) : ∃ x : ℕ, x ≡ a [MOD m] ∧ x ≡ b [MOD n] := by
  exact ⟨(Nat.chineseRemainder h a b : ℕ), (Nat.chineseRemainder h a b).2.1, (Nat.chineseRemainder h a b).2.2⟩

theorem repunit_sum_modeq_nine (n : ℕ) : ∑ i ∈ Finset.range n, 10 ^ i ≡ n [MOD 9] := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h : 10 ≡ 1 [MOD 9] := by
      unfold Nat.ModEq
      norm_num
    have h2 : 10 ^ n ≡ 1 [MOD 9] := by
      simpa using h.pow n
    exact ih.add h2

theorem int_fourth_pow_mod_five_of_not_dvd (n : ℤ) (h : ¬ 5 ∣ n) : n ^ 4 % 5 = 1 := by
  have h5 : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by
    have : ¬ (n % 5 = 0) := fun h0 => h (by omega)
    omega
  rcases h5 with h|h|h|h <;>
    simp [pow_succ, Int.mul_emod, h]

theorem prime_sq_mod_twelve (p : ℕ) (hp : p.Prime) (h : 3 < p) : p ^ 2 % 12 = 1 := by
  have h2 : ¬ 2 ∣ p := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    omega
  have h3 : ¬ 3 ∣ p := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    omega
  have h12 : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  rcases h12 with h|h|h|h <;>
    simp [pow_two, Nat.mul_mod, h]

theorem bezout_int_gcd_exists (a b : ℤ) : ∃ x y : ℤ, a * x + b * y = (Int.gcd a b : ℤ) := by
  exact ⟨Int.gcdA a b, Int.gcdB a b, (Int.gcd_eq_gcd_ab a b).symm⟩

theorem card_divisors_sixty : (Nat.divisors 60).card = 12 := by
  first
  | decide
  | rfl
  | simp [Nat.divisors]
  | (rw [show Nat.divisors 60 = {1,2,3,4,5,6,10,12,15,20,30,60} by decide]; rfl)

theorem totient_two_pow (k : ℕ) (hk : 0 < k) : Nat.totient (2 ^ k) = 2 ^ (k - 1) := by
  rw [Nat.totient_prime_pow Nat.prime_two hk]
  simp

theorem seven_dvd_ten_mul_add_iff (a b : ℤ) : (7 : ℤ) ∣ 10 * a + b ↔ (7 : ℤ) ∣ a - 2 * b := by
  constructor
  · intro h
    have e : a - 2 * b = 5 * (10 * a + b) - 7 * (7 * a + b) := by ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_right _ _)
  · intro h
    have e : 10 * a + b = 10 * (a - 2 * b) + 7 * (3 * b) := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_right _ _)

theorem three_dvd_four_pow_sub_one (n : ℕ) : 3 ∣ 4 ^ n - 1 := by
  first
  | (have h := nat_sub_dvd_pow_sub_pow 4 1 n
     simpa using h)
  | (induction n with
     | zero => simp
     | succ n ih =>
       have hp : 0 < 4 ^ n := by positivity
       have e : 4 ^ (n+1) = 4 * 4 ^ n := by ring
       rw [e]
       obtain ⟨c, hc⟩ := ih
       exact ⟨4 * c + 1, by omega⟩)

theorem int_cube_mod_seven (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  have h7 : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rcases h7 with h|h|h|h|h|h|h <;>
    simp [pow_succ, Int.mul_emod, h]

theorem totient_two_mul_prime (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : Nat.totient (2 * p) = p - 1 := by
  have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (fun h' => h h'.symm)
  rw [Nat.totient_mul hc, Nat.totient_two, Nat.totient_prime hp, one_mul]

theorem primeFactors_mul_of_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) : (p * q).primeFactors = {p, q} := by
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
  rfl

end NumberTheory
