import Mathlib

namespace NumberTheory

theorem two_dvd_mul_succ (n : ℕ) : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd

theorem sq_mod_four_zero_or_one (n : ℤ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  rw [pow_two, Int.mul_emod]
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h <;> simp [h]

theorem gcd_self_succ_eq_one (n : ℕ) : Nat.gcd n (n + 1) = 1 := Nat.dvd_one.mp ((Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _))

theorem coprime_two_mul_add_one_succ (n : ℕ) : Nat.Coprime (2 * n + 1) (n + 1) := by
  simp [show 2*n+1 = n+(n+1) by ring, Nat.coprime_add_self_left, Nat.coprime_self_add_right, Nat.coprime_self_add_left, Nat.coprime_add_self_right]

theorem int_gcd_add_right_self (a b : ℤ) : Int.gcd (a + b) b = Int.gcd a b := by simp

theorem gcd_dvd_lcm_nat (a b : ℕ) : Nat.gcd a b ∣ Nat.lcm a b := (Nat.gcd_dvd_left a b).trans (Nat.dvd_lcm_left a b)

theorem prime_mod_six_one_or_five (p : ℕ) (hp : p.Prime) (h : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have := hp.eq_one_or_self_of_dvd 2
  have := hp.eq_one_or_self_of_dvd 3
  omega

theorem lt_of_prime_dvd_factorial_add_one (p n : ℕ) (hp : p.Prime) (h : p ∣ Nat.factorial n + 1) : n < p := not_le.1 fun hn => hp.not_dvd_one ((Nat.dvd_add_right (Nat.dvd_factorial hp.pos hn)).1 h)

theorem fermat_little_int (p : ℕ) (hp : p.Prime) (a : ℤ) : a ^ p ≡ a [ZMOD p] := by
  haveI := Fact.mk hp
  simp [← ZMod.intCast_eq_intCast_iff, ZMod.pow_card]

theorem seven_dvd_eight_pow_sub_one (n : ℕ) : (7 : ℤ) ∣ 8 ^ n - 1 := by simpa using sub_dvd_pow_sub_pow (8:ℤ) 1 n

theorem four_pow_mod_three (n : ℕ) : 4 ^ n % 3 = 1 := by simp [Nat.pow_mod]

theorem int_eq_or_eq_neg_of_dvd_dvd (a b : ℤ) (h1 : a ∣ b) (h2 : b ∣ a) : a = b ∨ a = -b := Int.natAbs_eq_natAbs_iff.1 (Int.natAbs_eq_of_dvd_dvd h1 h2)

theorem totient_two_mul_of_odd (n : ℕ) (h : Odd n) : Nat.totient (2 * n) = Nat.totient n := by rw [Nat.totient_mul (Nat.coprime_two_left.2 h), Nat.totient_two, one_mul]

theorem sq_mod_three_zero_or_one (n : ℤ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;> rw [pow_two, Int.mul_emod, h] <;> norm_num

theorem sophie_germain_not_prime (n : ℕ) (hn : 1 < n) : ¬ Nat.Prime (n ^ 4 + 4) := by
  intro hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show (m+1)^4 + 4 = (m^2 + 4*m + 5) * (m^2 + 1) by ring, Nat.prime_mul_iff] at hp
  rcases hp with ⟨_, h⟩ | ⟨_, h⟩ <;> nlinarith [sq_nonneg m]

theorem sum_proper_divisors_28 : ∑ i ∈ Nat.properDivisors 28, i = 28 := by decide

theorem even_sq_add_sq_iff (a b : ℤ) : Even (a ^ 2 + b ^ 2) ↔ Even (a + b) := by simp [Int.even_add, Int.even_pow]

theorem sq_mod_five_cases (n : ℤ) : n ^ 2 % 5 = 0 ∨ n ^ 2 % 5 = 1 ∨ n ^ 2 % 5 = 4 := by
  have h2 : n ^ 2 % 5 = n % 5 * (n % 5) % 5 := by rw [pow_two, Int.mul_emod]
  have h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h with h | h | h | h | h <;> rw [h2, h] <;> norm_num

theorem twin_primes_six_dvd_succ (p : ℕ) (hp : p.Prime) (hq : (p + 2).Prime) (h : 3 < p) : 6 ∣ p + 1 := by
  have h2 : ¬ 2 ∣ p := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hd
    omega
  have h3 : ¬ 3 ∣ p := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 hd
    omega
  have h4 : ¬ 3 ∣ p + 2 := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 hd
    omega
  have a : p % 2 ≠ 0 := fun h0 => h2 (Nat.dvd_of_mod_eq_zero h0)
  have b : p % 3 ≠ 0 := fun h0 => h3 (Nat.dvd_of_mod_eq_zero h0)
  have c : (p + 2) % 3 ≠ 0 := fun h0 => h4 (Nat.dvd_of_mod_eq_zero h0)
  have c' : p % 3 ≠ 1 := by omega
  have e2 : p % 2 = (p % 6) % 2 := (Nat.mod_mod_of_dvd p (by norm_num)).symm
  have e3 : p % 3 = (p % 6) % 3 := (Nat.mod_mod_of_dvd p (by norm_num)).symm
  have hlt : p % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have h5 : p % 6 = 5 := by
    clear h2 h3 h4 c hp hq
    generalize p % 6 = r at *
    interval_cases r <;> omega
  omega

theorem sq_mod_two_eq_mod_two (n : ℤ) : n ^ 2 % 2 = n % 2 := by
  rcases Int.emod_two_eq_zero_or_one n with h | h <;> rw [pow_two, Int.mul_emod, h] <;> norm_num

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

theorem pythagorean_five_dvd_mul (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : 5 ∣ a * b * c := by
  have key : ∀ x y z : ZMod 5, x^2 + y^2 = z^2 → x * y * z = 0 := by decide
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (a * b * c) 5).mp
    (by push_cast; exact key _ _ _ (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 5) h))

theorem square_last_digit_excluded (n : ℕ) : n ^ 2 % 10 ≠ 2 ∧ n ^ 2 % 10 ≠ 3 ∧ n ^ 2 % 10 ≠ 7 ∧ n ^ 2 % 10 ≠ 8 := by
  rw [Nat.pow_mod]
  have : n % 10 < 10 := by omega
  interval_cases n % 10 <;> simp

theorem thirteen_dvd_three_pow_three_mul_sub_one (n : ℕ) : (13 : ℤ) ∣ 3 ^ (3 * n) - 1 := by simpa [pow_mul] using dvd_trans (by norm_num : (13:ℤ) ∣ 3^3 - 1) (sub_dvd_pow_sub_pow _ 1 n)

theorem sum_first_odd_numbers (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n <;> simp [Finset.sum_range_succ, *]; ring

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

theorem prime_dvd_two_pow_eq_two (p n : ℕ) (hp : p.Prime) (h : p ∣ 2 ^ n) : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)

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

theorem sq_modeq_sq_prime_cases (p : ℕ) (hp : p.Prime) (a b : ℤ) (h : a ^ 2 ≡ b ^ 2 [ZMOD p]) : a ≡ b [ZMOD p] ∨ a ≡ -b [ZMOD p] := by
  have h1 := Int.modEq_iff_dvd.mp h
  rw [show b ^ 2 - a ^ 2 = (b - a) * (b + a) by ring] at h1
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h1 with h3 | h3
  · exact .inl (Int.modEq_iff_dvd.mpr h3)
  · exact .inr (Int.modEq_iff_dvd.mpr (by rw [← neg_add']; exact dvd_neg.mpr h3))

theorem totient_mul_distinct_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : Nat.totient (p * q) = (p - 1) * (q - 1) := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hne), Nat.totient_prime hp, Nat.totient_prime hq]

theorem card_divisors_mul_distinct_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : (Nat.divisors (p * q)).card = 4 := by
  rw [Nat.Coprime.card_divisors_mul ((Nat.coprime_primes hp hq).2 hne), hp.divisors, hq.divisors,
    Finset.card_pair hp.one_lt.ne, Finset.card_pair hq.one_lt.ne]

theorem fermat_pseudoprime_341 : ¬ Nat.Prime 341 ∧ 2 ^ 340 % 341 = 1 := ⟨by norm_num, by rw [show (340:ℕ) = 10 * 34 from rfl, pow_mul, Nat.pow_mod]; norm_num⟩

theorem prime_two_thousand_seventeen : Nat.Prime 2017 := by
  norm_num

theorem mersenne_eleven_not_prime : ¬ Nat.Prime (2 ^ 11 - 1) := by norm_num

theorem fermat_number_five_dvd_641 : 641 ∣ 2 ^ (2 ^ 5) + 1 := by norm_num

theorem seven_pow_2023_mod_ten : 7 ^ 2023 % 10 = 3 := by decide +kernel

theorem wilson_int_modeq (p : ℕ) (hp : p.Prime) : ((Nat.factorial (p - 1) : ℕ) : ℤ) ≡ -1 [ZMOD p] := (ZMod.intCast_eq_intCast_iff _ _ p).mp (by push_cast; exact @ZMod.wilsons_lemma p ⟨hp⟩)

theorem odd_sq_add_odd_sq_mod_eight (a b : ℤ) (ha : Odd a) (hb : Odd b) : (a ^ 2 + b ^ 2) % 8 = 2 := by
  have h : ∀ x : ℤ, Odd x → x ^ 2 % 8 = 1 := by
    intro x hx
    have := Int.odd_iff.mp hx
    rw [pow_two, Int.mul_emod]
    rcases (by omega : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7) with h | h | h | h <;> rw [h] <;> norm_num
  have := h a ha
  have := h b hb
  omega

theorem cube_mod_seven_cases (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  obtain h | h | h | h | h | h | h : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  all_goals simp [pow_succ, Int.mul_emod, h]

theorem two_pow_mod_seven_cases (n : ℕ) : 2 ^ n % 7 = 1 ∨ 2 ^ n % 7 = 2 ∨ 2 ^ n % 7 = 4 := by
  induction n <;> simp [pow_succ] at * <;> omega

theorem not_seven_dvd_sq_add_one (n : ℤ) : ¬ (7 : ℤ) ∣ n ^ 2 + 1 := by
  intro hd
  have h1 : (n ^ 2 + 1) % 7 = ((n % 7) * (n % 7) % 7 + 1 % 7) % 7 := by
    rw [pow_two, Int.add_emod, Int.mul_emod]
  have h : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rcases h with h | h | h | h | h | h | h <;> rw [h] at h1 <;> omega

theorem no_sq_modeq_neg_one_mod_three : ¬ ∃ x : ℤ, x ^ 2 ≡ -1 [ZMOD 3] := by
  rintro ⟨x, hx⟩
  unfold Int.ModEq at hx
  obtain h | h | h : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  all_goals rw [pow_two, Int.mul_emod, h] at hx <;> norm_num at hx

theorem modeq_inverse_unique (a x y n : ℤ) (hx : a * x ≡ 1 [ZMOD n]) (hy : a * y ≡ 1 [ZMOD n]) : x ≡ y [ZMOD n] := by
  simpa using (hy.symm.mul_left x).trans (show x * (a * y) ≡ 1 * y [ZMOD n] by rw [mul_left_comm, ← mul_assoc]; exact hx.mul_right y)

theorem prime_sq_add_two_prime_eq_three (p : ℕ) (hp : p.Prime) (h : (p ^ 2 + 2).Prime) : p = 3 := by
  by_contra hne
  have h3 : ¬ 3 ∣ p := fun hd => hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
  have hm : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have h4 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h).mp (by
    apply Nat.dvd_of_mod_eq_zero
    rcases hm with hmod | hmod <;> simp [Nat.add_mod, Nat.pow_mod, hmod])
  nlinarith [hp.two_le]

theorem sum_proper_divisors_496 : ∑ i ∈ Nat.properDivisors 496, i = 496 := by decide +kernel

theorem prime_two_pow_thirteen_sub_one : Nat.Prime (2 ^ 13 - 1) := by
  norm_num

theorem not_prime_forty_one_poly : ¬ Nat.Prime (41 ^ 2 + 41 + 41) := by
  norm_num

theorem coprime_two_pow_of_odd (k m : ℕ) (h : Odd m) : Nat.Coprime (2 ^ k) m := (Nat.coprime_two_left.2 h).pow_left k

theorem gcd_1071_462 : Nat.gcd 1071 462 = 21 := rfl

theorem sq_sub_sq_ne_four_mul_add_two (x y k : ℤ) : x ^ 2 - y ^ 2 ≠ 4 * k + 2 := by
  intro h
  have := congrArg (Int.cast : ℤ → ZMod 4) h
  push_cast at this
  generalize (x : ZMod 4) = a, (y : ZMod 4) = b, (k : ZMod 4) = c at this
  revert a b c
  decide

theorem factorial_mul_factorial_dvd_factorial_two_mul (n : ℕ) : Nat.factorial n * Nat.factorial n ∣ Nat.factorial (2 * n) := two_mul n ▸ Nat.factorial_mul_factorial_dvd_factorial_add n n

theorem carmichael_561 : ¬ Nat.Prime 561 ∧ 5 ^ 560 % 561 = 1 := ⟨by norm_num, by rw [show 560 = 35 * 16 by rfl, pow_mul, Nat.pow_mod]; norm_num⟩

theorem crt_three_five_seven (x : ℕ) : (x ≡ 2 [MOD 3] ∧ x ≡ 3 [MOD 5] ∧ x ≡ 2 [MOD 7]) ↔ x ≡ 23 [MOD 105] := by
  unfold Nat.ModEq
  omega

theorem no_solution_six_mul_modeq_four_mod_nine : ¬ ∃ x : ℤ, 6 * x ≡ 4 [ZMOD 9] := by
  rintro ⟨x, hx⟩
  unfold Int.ModEq at hx
  omega

theorem int_pow_prime_pred_modeq_one (p : ℕ) (hp : p.Prime) (a : ℤ) (h : ¬ (p : ℤ) ∣ a) : a ^ (p - 1) ≡ 1 [ZMOD p] := Int.ModEq.pow_card_sub_one_eq_one hp ((Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd.2 h).symm

theorem zmod_seven_pow_six (a : ZMod 7) (h : a ≠ 0) : a ^ 6 = 1 := by revert a; decide

theorem exists_sq_eq_neg_one_zmod_thirteen : ∃ x : ZMod 13, x ^ 2 = -1 := ⟨5, by decide⟩

theorem gcd_add_two_mul_dvd_three (a b : ℕ) (h : Nat.Coprime a b) : Nat.gcd (a + 2 * b) (2 * a + b) ∣ 3 := by
  have h1 := Nat.gcd_dvd_left (a + 2 * b) (2 * a + b)
  have h2 := Nat.gcd_dvd_right (a + 2 * b) (2 * a + b)
  have h3 : _ ∣ 3 * b := (Nat.dvd_add_right h2).mp (by rw [show 2 * a + b + 3 * b = 2 * (a + 2 * b) by ring]; exact h1.mul_left 2)
  have h5 : _ ∣ 3 * a := (Nat.dvd_add_right h1).mp (by rw [show a + 2 * b + 3 * a = 2 * (2 * a + b) by ring]; exact h2.mul_left 2)
  simpa [Nat.gcd_mul_left, h.gcd_eq_one] using Nat.dvd_gcd h5 h3

theorem two_mul_succ_inverse_mod (n : ℕ) : 2 * (n + 1) ≡ 1 [MOD 2 * n + 1] := Nat.ModEq.symm ((Nat.modEq_iff_dvd' (by omega)).2 ⟨1, by omega⟩)

theorem int_cancel_modeq_of_gcd_one (a b c m : ℤ) (h : a * c ≡ b * c [ZMOD m]) (hc : Int.gcd c m = 1) : a ≡ b [ZMOD m] := Int.modEq_iff_dvd.mpr ((Int.isCoprime_iff_gcd_eq_one.mpr hc).symm.dvd_of_dvd_mul_right (by rw [sub_mul]; exact Int.modEq_iff_dvd.mp h))

theorem no_sq_eq_two_zmod_thirteen : ¬ ∃ x : ZMod 13, x ^ 2 = 2 := by
  decide

theorem sq_mod_sixteen_cases (n : ℤ) : n ^ 2 % 16 = 0 ∨ n ^ 2 % 16 = 1 ∨ n ^ 2 % 16 = 4 ∨ n ^ 2 % 16 = 9 := by
  have : 0 ≤ n % 16 := by omega
  have : n % 16 < 16 := by omega
  rw [pow_two, Int.mul_emod]
  interval_cases n % 16 <;> omega

theorem eleven_dvd_three_pow_five_mul_sub_one (n : ℕ) : (11 : ℤ) ∣ 3 ^ (5 * n) - 1 := by simpa [pow_mul] using (Int.ModEq.pow n (by decide : (3:ℤ)^5 ≡ 1 [ZMOD 11])).symm.dvd

theorem thirteen_dvd_pow_thirteen_sub_self (n : ℤ) : 13 ∣ n ^ 13 - n := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 13 - n) 13).1
    (by push_cast; exact sub_eq_zero.2 (ZMod.pow_card _))

theorem sum_squares_formula (n : ℕ) : 6 * ∑ i ∈ Finset.range (n + 1), i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_cubes_formula (n : ℕ) : 4 * ∑ i ∈ Finset.range (n + 1), i ^ 3 = (n * (n + 1)) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem odd_sq_add_self_add_one (n : ℕ) : Odd (n ^ 2 + n + 1) := by rw [sq, ← Nat.mul_succ]; exact (Nat.even_mul_succ_self n).add_one

theorem sq_add_sq_add_prod_sq (n : ℤ) : n ^ 2 + (n + 1) ^ 2 + (n * (n + 1)) ^ 2 = (n ^ 2 + n + 1) ^ 2 := by
  ring

theorem pythagorean_parametrization (m n : ℤ) : (m ^ 2 - n ^ 2) ^ 2 + (2 * m * n) ^ 2 = (m ^ 2 + n ^ 2) ^ 2 := by
  ring

theorem prime_pow_sub_one_base_two (a n : ℕ) (ha : 2 ≤ a) (hn : 2 ≤ n) (h : Nat.Prime (a ^ n - 1)) : a = 2 := by
  have hd : a - 1 ∣ a ^ n - 1 := by
    have h1 : 1 ≡ a [MOD a-1] := (Nat.modEq_iff_dvd' (by omega)).mpr dvd_rfl
    have h3 : 1 ^ n ≤ a ^ n := Nat.pow_le_pow_left (by omega) n
    simpa using (Nat.modEq_iff_dvd' h3).mp (h1.pow n)
  have h4 : a ^ 1 < a ^ n := Nat.pow_lt_pow_right ha hn
  rw [pow_one] at h4
  rcases h.eq_one_or_self_of_dvd _ hd with h1 | h1 <;> omega

theorem prime_sum_two_squares_iff_mod_four (p : ℕ) (hp : p.Prime) : (∃ a b : ℕ, a ^ 2 + b ^ 2 = p) ↔ p % 4 ≠ 3 := ⟨fun ⟨a, b, h⟩ => by
  have sq4 : ∀ n : ℕ, n ^ 2 % 4 < 2 := fun n => by
    rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h <;> simp [pow_two, Nat.mul_mod, h]
  have := sq4 a
  have := sq4 b
  omega, @Nat.Prime.sq_add_sq _ ⟨hp⟩⟩

theorem exists_prime_gt_mod_four_eq_one (n : ℕ) : ∃ p : ℕ, p.Prime ∧ n < p ∧ p % 4 = 1 := let ⟨p, hp, hnp, h⟩ := Nat.exists_prime_gt_modEq_one n (by norm_num : (4:ℕ) ≠ 0)
  ⟨p, hp, hnp, h⟩

theorem prime_dvd_prime_pow_eq (p q k : ℕ) (hp : p.Prime) (hq : q.Prime) (h : p ∣ q ^ k) : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow h)

theorem card_divisors_thirty_six : (Nat.divisors 36).card = 9 := by decide

theorem sum_divisors_twelve : ∑ d ∈ Nat.divisors 12, d = 28 := by decide

theorem totient_hundred : Nat.totient 100 = 40 := by decide

theorem coprime_sq_add_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a ^ 2) (a + b) := (Nat.coprime_self_add_right.2 h).pow_left 2

theorem coprime_two_pow_add_one_sub_one (n : ℕ) (hn : 0 < n) : Nat.Coprime (2 ^ n + 1) (2 ^ n - 1) := by
  rw [show 2^n+1 = (2^n-1)+2 by have := @Nat.one_le_two_pow n; omega, Nat.coprime_self_add_left, Nat.coprime_two_left]
  exact Nat.Even.sub_odd Nat.one_le_two_pow (Nat.even_pow.2 ⟨even_two, hn.ne'⟩) odd_one

theorem no_solution_sq_eq_three_sq_add_two : ¬ ∃ x y : ℤ, x ^ 2 = 3 * y ^ 2 + 2 := by
  rintro ⟨x, y, h⟩
  have h3 := Int.mul_emod x x 3
  rw [← sq x, h] at h3
  rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with h0 | h0 | h0 <;> rw [h0] at h3 <;> omega

theorem perfect_two_pow_mul_mersenne_prime (k : ℕ) (h : Nat.Prime (2 ^ (k + 1) - 1)) : Nat.Perfect (2 ^ k * (2 ^ (k + 1) - 1)) := by
  have key : ∀ n, ∑ i ∈ Finset.range n, 2^i + 1 = 2^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
  have hs : ∑ i ∈ Finset.range (k+1), 2^i = 2^(k+1)-1 := by have := key (k+1); omega
  have h1 := @Nat.one_le_two_pow k
  have h0 := @Nat.one_le_two_pow (k+1)
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul (Nat.mul_pos (by positivity) h.pos)]
  have hcop : Nat.Coprime (2^k) (2^(k+1)-1) :=
    Nat.Coprime.pow_left k (Nat.coprime_two_left.2 ⟨2^k - 1, by rw [pow_succ]; omega⟩)
  have hmul := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop
  simp only [ArithmeticFunction.sigma_one_apply] at hmul
  have h2 : ∑ i ∈ Nat.divisors (2^k), i = 2^(k+1)-1 :=
    (Nat.sum_divisors_prime_pow (f := fun i => i) Nat.prime_two).trans hs
  have h3 : ∑ i ∈ Nat.divisors (2^(k+1)-1), i = (2^(k+1)-1) + 1 :=
    h.sum_divisors (f := fun i => i)
  have h4 : 2^(k+1)-1+1 = 2^(k+1) := by omega
  rw [hmul, h2, h3, h4]
  generalize 2^(k+1)-1 = p
  rw [pow_succ]
  ring

theorem coprime_pow_pow_iff (a b m n : ℕ) (hm : 0 < m) (hn : 0 < n) : Nat.Coprime (a ^ m) (b ^ n) ↔ Nat.Coprime a b := by
  rw [Nat.coprime_pow_left_iff hm, Nat.coprime_pow_right_iff hn]

theorem mul_dvd_of_coprime_of_dvd_of_dvd (a b c : ℕ) (h : Nat.Coprime a b) (ha : a ∣ c) (hb : b ∣ c) : a * b ∣ c := h.mul_dvd_of_dvd_of_dvd ha hb

theorem sq_dvd_sq_iff_dvd_nat (a b : ℕ) : a ^ 2 ∣ b ^ 2 ↔ a ∣ b := Nat.pow_dvd_pow_iff two_ne_zero

theorem sq_ne_sq_add_one_nat (n k : ℕ) (hn : 0 < n) : k ^ 2 ≠ n ^ 2 + 1 := by
  intro h
  rcases Nat.lt_or_ge n k with hk | hk <;> nlinarith [Nat.pow_le_pow_left hk 2]

theorem mul_succ_ne_sq (n k : ℕ) (hn : 0 < n) : n * (n + 1) ≠ k ^ 2 := by
  intro h
  have : n < k := by nlinarith
  have : k < n + 1 := by nlinarith
  omega

theorem prime_two_mul_add_one_four_mul_add_one_eq_three (p : ℕ) (hp : p.Prime) (h1 : (2 * p + 1).Prime) (h2 : (4 * p + 1).Prime) : p = 3 := by
  have h3 : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hp2 := hp.two_le
  rcases h3 with h | h | h
  · have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
  · have hd : 3 ∣ 2 * p + 1 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h1).mp hd
    omega
  · have hd : 3 ∣ 4 * p + 1 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h2).mp hd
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

theorem three_dvd_fib_four_mul (n : ℕ) : 3 ∣ Nat.fib (4 * n) := Nat.fib_dvd 4 (4 * n) (dvd_mul_right 4 n)

theorem two_pow_dvd_factorial_two_mul (n : ℕ) : 2 ^ n ∣ Nat.factorial (2 * n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by ring, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    exact (mul_dvd_mul ih (dvd_mul_left 2 (k+1))).trans ⟨2*k+1, by ring⟩

theorem card_filter_dvd_Icc (n d : ℕ) : (Finset.filter (fun k => d ∣ k) (Finset.Icc 1 n)).card = n / d := Nat.Ioc_filter_dvd_card_eq_div n d

theorem lcm_one_to_ten : (Finset.Icc 1 10).lcm id = 2520 := by first | decide | rfl

theorem card_primes_below_hundred : ((Finset.range 100).filter Nat.Prime).card = 25 := by decide +kernel

theorem perfect_six : Nat.Perfect 6 := ⟨by decide, by norm_num⟩

theorem totient_two_mul_prime (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : Nat.totient (2 * p) = p - 1 := by
  rw [Nat.totient_mul ((Nat.coprime_primes Nat.prime_two hp).2 h.symm), Nat.totient_two, Nat.totient_prime hp, one_mul]

theorem primeFactors_threehundred_sixty : Nat.primeFactors 360 = {2, 3, 5} := by
  have h : (360:ℕ) = 2^3 * 3^2 * 5 := by norm_num
  rw [h, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three,
    Nat.Prime.primeFactors (by norm_num : Nat.Prime 5)]
  decide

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

theorem coprime_succ_sq_add_self_add_one (n : ℕ) : Nat.Coprime (n + 1) (n ^ 2 + n + 1) := by
  rw [show n^2+n+1 = (n+1)*n+1 by ring]
  simp

theorem two_pow_mod_nine_cases (n : ℕ) : 2 ^ n % 9 = 1 ∨ 2 ^ n % 9 = 2 ∨ 2 ^ n % 9 = 4 ∨ 2 ^ n % 9 = 8 ∨ 2 ^ n % 9 = 7 ∨ 2 ^ n % 9 = 5 := by
  induction n <;> simp [pow_succ] <;> omega

theorem pow_six_mod_seven_of_not_dvd (n : ℤ) (h : ¬ (7 : ℤ) ∣ n) : n ^ 6 % 7 = 1 := by
  have h1 : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by
    omega
  rcases h1 with h | h | h | h | h | h <;> simp [pow_succ, Int.mul_emod, h]

theorem eleven_dvd_pow_eleven_sub_self (n : ℤ) : (11 : ℤ) ∣ n ^ 11 - n := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ (11:ℕ) - n) 11).mp (by push_cast; rw [ZMod.pow_card, sub_self])

theorem four_dvd_sq_add_sq_imp_even (a b : ℤ) (h : (4 : ℤ) ∣ a ^ 2 + b ^ 2) : Even a ∧ Even b := by
  have h' : (a ^ 2 + b ^ 2) % 4 = 0 := by omega
  rw [Int.add_emod, pow_two, pow_two, Int.mul_emod a a, Int.mul_emod b b] at h'
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rw [Int.even_iff, Int.even_iff]
  rcases ha with h1 | h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2 | h2 <;>
    simp [h1, h2] at h' <;> omega

theorem not_eleven_dvd_sq_add_one (n : ℤ) : ¬ (11 : ℤ) ∣ n ^ 2 + 1 := by
  intro h
  have h2 : (n^2+1) % 11 = ((n%11)^2 + 1) % 11 := by simp [pow_two, Int.add_emod, Int.mul_emod]
  have := Int.emod_nonneg n (by norm_num : (11:ℤ) ≠ 0)
  have := Int.emod_lt_of_pos n (by norm_num : (0:ℤ) < 11)
  interval_cases n % 11 <;> omega

theorem linear_congruence_seven_mul_mod_ten (x : ℤ) : 7 * x ≡ 1 [ZMOD 10] ↔ x ≡ 3 [ZMOD 10] := by
  unfold Int.ModEq
  omega

theorem three_pow_twenty_mod_hundred : 3 ^ 20 % 100 = 1 := rfl

theorem two_pow_2024_mod_ten : 2 ^ 2024 % 10 = 6 := by decide +kernel

theorem six_dvd_cube_add_eleven_mul (n : ℤ) : 6 ∣ n ^ 3 + 11 * n := by
  apply Int.dvd_of_emod_eq_zero
  rcases (by omega : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5) with h | h | h | h | h | h <;>
  simp [pow_succ, Int.add_emod, Int.mul_emod, h]

theorem prime_dvd_two_pow_sub_two (p : ℕ) (hp : p.Prime) : p ∣ 2 ^ p - 2 := by
  haveI := Fact.mk hp
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.le_self_pow hp.ne_zero 2)]
  simp [ZMod.pow_card]

theorem squarefree_thirty_not_twelve : Squarefree 30 ∧ ¬ Squarefree 12 := by
  constructor
  · intro x hx
    have h1 : x * x ≤ 30 := Nat.le_of_dvd (by norm_num) hx
    have h2 : x ≤ 5 := by nlinarith
    interval_cases x <;> first | exact isUnit_one | (exfalso; revert hx; decide)
  · exact fun h => by simpa using h 2 (by decide)

theorem minFac_ninety_one : Nat.minFac 91 = 7 := by norm_num

theorem prime_seven_thousand_nine_hundred_nineteen : Nat.Prime 7919 := by
  norm_num

theorem not_prime_thousand_and_one : ¬ Nat.Prime 1001 := by norm_num

theorem dvd_succ_pow_sub_one (n k : ℕ) : (n : ℤ) ∣ ((n : ℤ) + 1) ^ k - 1 := by simpa using sub_dvd_pow_sub_pow ((n:ℤ)+1) 1 k

theorem sum_divisors_thirty_six : ∑ d ∈ Nat.divisors 36, d = 91 := by decide

theorem zmod_seven_pow_seven (x : ZMod 7) : x ^ 7 = x := by
  revert x
  decide

end NumberTheory
