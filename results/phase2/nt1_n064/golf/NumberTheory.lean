import Mathlib

namespace NumberTheory

theorem dvd_of_dvd_add_of_dvd_left (a b c : ℤ) (h : a ∣ b + c) (hb : a ∣ b) : a ∣ c := (dvd_add_right hb).1 h

theorem prime_dvd_factorial_add_one_lt (n p : ℕ) (hp : p.Prime) (h : p ∣ n.factorial + 1) : n < p := not_le.1 fun hle => hp.not_dvd_one ((Nat.dvd_add_right (Nat.dvd_factorial hp.pos hle)).mp h)

theorem prime_gt_three_mod_six (p : ℕ) (hp : p.Prime) (h : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have := hp.eq_one_or_self_of_dvd 2
  have := hp.eq_one_or_self_of_dvd 3
  omega

theorem int_gcd_add_sub_dvd_two (a b : ℤ) (h : Int.gcd a b = 1) : Int.gcd (a + b) (a - b) ∣ 2 := by
  have hl : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ a + b := Int.gcd_dvd_left ..
  have hr : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ a - b := Int.gcd_dvd_right ..
  have h1 : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ 2 * a := by
    rw [show 2 * a = (a + b) + (a - b) by ring]
    exact dvd_add hl hr
  have h2 : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ 2 * b := by
    rw [show 2 * b = (a + b) - (a - b) by ring]
    exact dvd_sub hl hr
  have h3 : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ ((Int.gcd (2*a) (2*b) : ℕ) : ℤ) := by
    first
      | exact Int.dvd_gcd h1 h2
      | exact Int.dvd_coe_gcd h1 h2
  rw [Int.gcd_mul_left, h] at h3
  exact Int.natCast_dvd_natCast.mp h3

theorem chinese_remainder_exists (m n a b : ℕ) (h : Nat.Coprime m n) : ∃ x : ℕ, x ≡ a [MOD m] ∧ x ≡ b [MOD n] := ⟨_, (Nat.chineseRemainder h a b).2⟩

theorem bezout_int_gcd_exists (a b : ℤ) : ∃ x y : ℤ, a * x + b * y = (Int.gcd a b : ℤ) := ⟨_, _, (Int.gcd_eq_gcd_ab a b).symm⟩

theorem minFac_sq_le_of_not_prime (n : ℕ) (h1 : 1 < n) (h : ¬ n.Prime) : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self h1.le h

theorem sophie_germain_not_prime (n : ℕ) (h : 1 < n) : ¬ Nat.Prime (n ^ 4 + 4) := by
  intro hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show (m + 1) ^ 4 + 4 = (m ^ 2 + 1) * (m ^ 2 + 4 * m + 5) by ring, Nat.prime_mul_iff] at hp
  rcases hp with ⟨_, h2⟩ | ⟨_, h1⟩ <;> nlinarith

theorem pythagorean_triple_five_dvd_mul (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : 5 ∣ a * b * c := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).1
  have := congrArg (Int.cast : ℤ → ZMod 5) h
  push_cast at *
  generalize (a : ZMod 5) = x at *
  generalize (b : ZMod 5) = y at *
  generalize (c : ZMod 5) = z at *
  revert x y z
  decide

theorem sum_divisors_twenty_eight : ∑ d ∈ Nat.divisors 28, d = 56 := rfl

theorem totient_two_mul_of_odd (n : ℕ) (h : Odd n) : Nat.totient (2 * n) = Nat.totient n := by rw [Nat.totient_mul (Nat.coprime_two_left.2 h), Nat.totient_two, one_mul]

theorem three_dvd_four_pow_sub_one (n : ℕ) : 3 ∣ 4 ^ n - 1 := by simpa using Nat.sub_dvd_pow_sub_pow 4 1 n

theorem six_forty_one_dvd_fermat_five : 641 ∣ 2 ^ 32 + 1 := by
  norm_num

theorem bezout_nat_coprime (a b : ℕ) (h : Nat.Coprime a b) : ∃ x y : ℤ, (a : ℤ) * x + (b : ℤ) * y = 1 := ⟨_, _, (Nat.gcd_eq_gcd_ab a b).symm.trans (by simp [h.gcd_eq_one])⟩

theorem three_dvd_prime_sq_add_two (p : ℕ) (hp : p.Prime) (h : 3 < p) : 3 ∣ p ^ 2 + 2 := by
  have := hp.eq_one_or_self_of_dvd 3
  have h0 : p % 3 = 1 ∨ p % 3 = 2 := by
    by_contra h'
    rcases this (by omega) with h2 | h2 <;> omega
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, Nat.pow_mod]
  rcases h0 with h0 | h0 <;> norm_num [h0]

theorem nat_pow_prime_modeq_self (p a : ℕ) (hp : p.Prime) : a ^ p ≡ a [MOD p] := by
  haveI := Fact.mk hp
  simp [← ZMod.natCast_eq_natCast_iff, ZMod.pow_card]

theorem crt_exists_lt_mul (m n a b : ℕ) (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) : ∃ x : ℕ, x < m * n ∧ x ≡ a [MOD m] ∧ x ≡ b [MOD n] := ⟨_, Nat.chineseRemainder_lt_mul h a b hm.ne' hn.ne', (Nat.chineseRemainder h a b).2⟩

theorem gcd_succ_sq_add_one_dvd_two (n : ℕ) : Nat.gcd (n + 1) (n ^ 2 + 1) ∣ 2 := by
  have h1 := Nat.gcd_dvd_left (n+1) (n^2+1)
  refine (Nat.dvd_add_right (h1.mul_left (n+1))).mp ?_
  convert dvd_add (Nat.gcd_dvd_right (n+1) (n^2+1)) (h1.mul_left 2) using 1
  ring

theorem prime_triple_p_add_two_add_four (p : ℕ) (hp : p.Prime) (h2 : (p + 2).Prime) (h4 : (p + 4).Prime) : p = 3 := by
  have := hp.two_le
  rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h | h | h
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (by omega); omega
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h2).1 (by omega); omega
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h4).1 (by omega); omega

theorem sum_divisors_mul_of_coprime (m n : ℕ) (h : Nat.Coprime m n) : ∑ d ∈ (m * n).divisors, d = (∑ d ∈ m.divisors, d) * (∑ d ∈ n.divisors, d) := by
  simpa [ArithmeticFunction.sigma_one_apply] using (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h

theorem odd_prime_mod_four_cases (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p % 4 = 1 ∨ p % 4 = 3 := by have := hp.eq_two_or_odd; omega

theorem eight_dvd_odd_sq_sub_one_nat (n : ℕ) (h : Odd n) : 8 ∣ n ^ 2 - 1 := Nat.eight_dvd_sq_sub_one_of_odd h

theorem fermat_numbers_coprime (m n : ℕ) (h : m ≠ n) : Nat.Coprime (2 ^ (2 ^ m) + 1) (2 ^ (2 ^ n) + 1) := by
  first
    | exact Nat.coprime_fermatNumber_fermatNumber h
    | exact Nat.coprime_fermatNumber_fermatNumber h.symm

theorem totient_prime_sq (p : ℕ) (hp : p.Prime) : Nat.totient (p ^ 2) = p * (p - 1) := by simpa using Nat.totient_prime_pow_succ hp 1

theorem int_cube_sum_mod_nine_ne (x y z : ℤ) : (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 4 ∧ (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 5 := by
  have h : ∀ a : ℤ, a^3 % 9 = 0 ∨ a^3 % 9 = 1 ∨ a^3 % 9 = 8 := fun a => by
    have := Int.emod_nonneg a (by norm_num : (9:ℤ) ≠ 0)
    have := Int.emod_lt_of_pos a (by norm_num : (0:ℤ) < 9)
    rw [show a^3 % 9 = (a % 9)^3 % 9 by simp [pow_succ, Int.mul_emod]]
    interval_cases a % 9 <;> simp
  have := h x
  have := h y
  have := h z
  omega

theorem int_cube_mod_seven (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  have h3 : (n % 7) ^ 3 % 7 = n ^ 3 % 7 := ((Int.mod_modEq n 7).pow 3)
  rw [← h3]
  have : n % 7 < 7 := by omega
  have : 0 ≤ n % 7 := by omega
  interval_cases n % 7 <;> norm_num

theorem int_fourth_pow_mod_five_of_not_dvd (n : ℤ) (h : ¬ 5 ∣ n) : n ^ 4 % 5 = 1 := by
  rcases (by omega : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4) with hr | hr | hr | hr <;>
    simp [pow_succ, Int.mul_emod, hr]

theorem coprime_two_mul_add_one_self (n : ℕ) : Nat.Coprime (2 * n + 1) n := by simp

theorem lcm_self_add_two_of_odd (n : ℕ) (h : Odd n) : Nat.lcm n (n + 2) = n * (n + 2) := Nat.Coprime.lcm_eq_mul (by
  have a := Nat.gcd_dvd_left n (n+2)
  rcases (Nat.dvd_prime Nat.prime_two).1 ((Nat.dvd_add_right a).1 (Nat.gcd_dvd_right n (n+2))) with hg | hg
  · exact hg
  · rw [hg] at a
    obtain ⟨k, hk⟩ := h
    omega)

theorem repunit_sum_modeq_nine (n : ℕ) : ∑ i ∈ Finset.range n, 10 ^ i ≡ n [MOD 9] := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact ih.add (by simpa using Nat.ModEq.pow k (show 10 ≡ 1 [MOD 9] by decide))

theorem add_dvd_odd_pow_add_pow (a b : ℤ) (n : ℕ) : a + b ∣ a ^ (2 * n + 1) + b ^ (2 * n + 1) := Odd.add_dvd_pow_add_pow a b (odd_two_mul_add_one n)

theorem int_gcd_add_mul_self_right (a b k : ℤ) : Int.gcd a (b + k * a) = Int.gcd a b := Int.gcd_add_mul_right_right a b k

theorem totient_even_of_two_lt (n : ℕ) (h : 2 < n) : Even (Nat.totient n) := Nat.totient_even h

theorem prime_sq_mod_twelve (p : ℕ) (hp : p.Prime) (h : 3 < p) : p ^ 2 % 12 = 1 := by
  have h2 := hp.eq_one_or_self_of_dvd 2
  have h3 := hp.eq_one_or_self_of_dvd 3
  have : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
    by_cases a : 2 ∣ p <;> by_cases b : 3 ∣ p <;> simp_all <;> omega
  rw [Nat.pow_mod]
  rcases this with h | h | h | h <;> simp [h]

theorem nine_dvd_iff_nine_dvd_digit_sum (n : ℕ) : 9 ∣ n ↔ 9 ∣ (Nat.digits 10 n).sum := Nat.nine_dvd_iff n

theorem int_sq_sub_sq_ne_four_mul_add_two (x y k : ℤ) : x ^ 2 - y ^ 2 ≠ 4 * k + 2 := by
  have sq : ∀ z : ℤ, z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := fun z => by
    obtain h | h | h | h : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
    all_goals simp [pow_two, Int.mul_emod, h]
  have := sq x
  have := sq y
  omega

theorem exists_two_pow_mul_odd (n : ℕ) (h : n ≠ 0) : ∃ k m : ℕ, Odd m ∧ n = 2 ^ k * m := Nat.exists_eq_two_pow_mul_odd h

theorem three_dvd_of_three_dvd_sq (n : ℤ) (h : (3 : ℤ) ∣ n ^ 2) : (3 : ℤ) ∣ n := Int.prime_three.dvd_of_dvd_pow h

theorem coprime_mul_iff_left_nat (a b c : ℕ) : Nat.Coprime (a * b) c ↔ Nat.Coprime a c ∧ Nat.Coprime b c := Nat.coprime_mul_iff_left

theorem int_sq_ne_five_mul_sq_add_two (x y : ℤ) : x ^ 2 ≠ 5 * y ^ 2 + 2 := by
  intro h
  have h2 : x^2 % 5 = (x%5)*(x%5) % 5 := by rw [pow_two, Int.mul_emod]
  rcases (by omega : x%5=0 ∨ x%5=1 ∨ x%5=2 ∨ x%5=3 ∨ x%5=4) with h3|h3|h3|h3|h3 <;> rw [h3] at h2 <;> omega

theorem seven_dvd_ten_mul_add_iff (a b : ℤ) : (7 : ℤ) ∣ 10 * a + b ↔ (7 : ℤ) ∣ a - 2 * b := by
  omega

theorem eleven_dvd_ten_mul_add_iff (a b : ℤ) : (11 : ℤ) ∣ 10 * a + b ↔ (11 : ℤ) ∣ a - b := by omega

theorem totient_two_pow (k : ℕ) (hk : 0 < k) : Nat.totient (2 ^ k) = 2 ^ (k - 1) := by simp [Nat.totient_prime_pow Nat.prime_two hk]

theorem not_squarefree_prime_sq (p : ℕ) (hp : p.Prime) : ¬ Squarefree (p ^ 2) := fun h => hp.ne_one (Nat.isUnit_iff.mp (h p (by rw [pow_two])))

theorem carmichael_561_fermat_two : ¬ Nat.Prime 561 ∧ 2 ^ 560 ≡ 1 [MOD 561] := ⟨by norm_num, by decide +kernel⟩

theorem primeFactors_threehundred_sixty : Nat.primeFactors 360 = {2, 3, 5} := by
  rw [show 360 = 2^3*3^2*5 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three, Nat.prime_five.primeFactors] <;> decide

theorem five_pow_modeq_one_four (n : ℕ) : 5 ^ n ≡ 1 [MOD 4] := by simpa using (by decide : 5 ≡ 1 [MOD 4]).pow n

theorem forty_two_dvd_pow_seven_sub_self (n : ℤ) : 42 ∣ n ^ 7 - n := by
  have h : ∀ x : ZMod 42, x ^ 7 - x = 0 := by decide
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ (7 : ℕ) - n) 42).mp (by push_cast; exact h n)

theorem perfect_twenty_eight : Nat.Perfect 28 := ⟨by decide, by decide⟩

theorem mersenne_primality_examples : Nat.Prime (2 ^ 13 - 1) ∧ ¬ Nat.Prime (2 ^ 11 - 1) := by norm_num

theorem int_sq_mod_nine (n : ℤ) : n ^ 2 % 9 = 0 ∨ n ^ 2 % 9 = 1 ∨ n ^ 2 % 9 = 4 ∨ n ^ 2 % 9 = 7 := by
  rw [pow_two, Int.mul_emod]
  have : 0 ≤ n % 9 := by omega
  have : n % 9 < 9 := by omega
  interval_cases n % 9 <;> omega

theorem prime_mod_three_cases (p : ℕ) (hp : p.Prime) (h : p ≠ 3) : p % 3 = 1 ∨ p % 3 = 2 := by
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).not.2 (Ne.symm h)
  omega

theorem two_dvd_fib_iff_three_dvd (n : ℕ) : 2 ∣ Nat.fib n ↔ 3 ∣ n := by
  constructor
  · intro h2
    have hg := Nat.fib_gcd 3 n
    rw [Nat.gcd_eq_left (show Nat.fib 3 ∣ Nat.fib n from h2)] at hg
    rcases (Nat.dvd_prime Nat.prime_three).1 (Nat.gcd_dvd_left 3 n) with h1 | h3
    · rw [h1] at hg
      exact absurd hg (by decide)
    · rw [← h3]; exact Nat.gcd_dvd_right 3 n
  · exact fun h3 => Nat.fib_dvd 3 n h3

theorem twentyfour_dvd_odd_cube_sub_self (n : ℤ) (h : Odd n) : (24 : ℤ) ∣ n ^ 3 - n := by
  obtain ⟨k, rfl⟩ := h
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).1
  push_cast
  generalize (k : ZMod 24) = x
  revert x
  decide

theorem card_divisors_sixty : (Nat.divisors 60).card = 12 := by decide

theorem gcd_1071_462 : Nat.gcd 1071 462 = 21 := rfl

theorem totient_two_mul_prime (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : Nat.totient (2 * p) = p - 1 := by
  rw [Nat.totient_mul ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm h)), Nat.totient_prime hp, Nat.totient_two, one_mul]

theorem not_prime_cube_add_one (n : ℕ) (h : 1 < n) : ¬ Nat.Prime (n ^ 3 + 1) := by
  intro hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rcases hp.eq_one_or_self_of_dvd (m + 3) ⟨m^2 + 3*m + 3, by ring⟩ with h1 | h2 <;>
    nlinarith [Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2)]

theorem int_gcd_add_sub_dvd_two_mul_gcd (a b : ℤ) : Int.gcd (a + b) (a - b) ∣ 2 * Int.gcd a b := by
  have ha : (Int.gcd (a+b) (a-b) : ℤ) ∣ a + b := Int.gcd_dvd_left ..
  have hb : (Int.gcd (a+b) (a-b) : ℤ) ∣ a - b := Int.gcd_dvd_right ..
  have h : Int.gcd (a+b) (a-b) ∣ Int.gcd (2*a) (2*b) :=
    Int.dvd_gcd (by convert dvd_add ha hb using 1; ring) (by convert dvd_sub ha hb using 1; ring)
  rw [Int.gcd_mul_left] at h
  simpa using h

theorem four_dvd_sum_three_squares_imp (x y z : ℤ) (h : 4 ∣ x ^ 2 + y ^ 2 + z ^ 2) : 2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z := by
  have key : ∀ a : ℤ, 2 ∣ a ∧ a^2 % 4 = 0 ∨ a^2 % 4 = 1 := by
    intro a
    rcases Int.even_or_odd' a with ⟨k, rfl | rfl⟩ <;> ring_nf <;> omega
  have := key x
  have := key y
  have := key z
  omega

theorem primeFactors_mul_of_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) : (p * q).primeFactors = {p, q} := by
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors, ← Finset.insert_eq]

theorem three_pow_six_mul_modeq_one_seven (n : ℕ) : 3 ^ (6 * n) ≡ 1 [MOD 7] := by
  rw [pow_mul]
  simpa using (show 3 ^ 6 ≡ 1 [MOD 7] by decide).pow n

theorem seven_pow_four_mul_succ_mod_ten (n : ℕ) : 7 ^ (4 * n + 1) % 10 = 7 := by rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num

theorem odd_prime_mod_eight_cases (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
  have := Nat.odd_iff.1 (hp.odd_of_ne_two h)
  omega

end NumberTheory
