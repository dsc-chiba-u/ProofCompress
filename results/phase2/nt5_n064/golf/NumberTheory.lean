import Mathlib

namespace NumberTheory

theorem gcd_add_mul_self (a b k : ℕ) : Nat.gcd a (b + k * a) = Nat.gcd a b := by simp

theorem dvd_133_eleven_twelve_pow (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨11*k + 12^(2*n+1), by ring_nf; ring_nf at hk; linarith⟩

theorem odd_sq_mod_eight (n : ℕ) (h : Odd n) : n ^ 2 % 8 = 1 := by
  obtain ⟨k, hk⟩ := h
  rw [Nat.pow_mod]
  rcases (by omega : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7) with h | h | h | h <;> simp [h]

theorem not_prime_pow_four_add_four (n : ℕ) (h : 2 ≤ n) : ¬ Nat.Prime (n ^ 4 + 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show (m + 2) ^ 4 + 4 = (m ^ 2 + 2 * m + 2) * (m ^ 2 + 6 * m + 10) by ring]
  rintro hp
  rcases Nat.prime_mul_iff.mp hp with ⟨_, h1⟩ | ⟨_, h1⟩ <;>
    nlinarith [Nat.zero_le (m ^ 2), Nat.zero_le m]

theorem prime_triple_p_add_two_add_four (p : ℕ) (hp : Nat.Prime p) (h2 : Nat.Prime (p + 2)) (h4 : Nat.Prime (p + 4)) : p = 3 := by
  have := Nat.prime_dvd_prime_iff_eq Nat.prime_three hp
  have := Nat.prime_dvd_prime_iff_eq Nat.prime_three h2
  have := Nat.prime_dvd_prime_iff_eq Nat.prime_three h4
  have := hp.two_le
  omega

theorem totient_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Nat.totient (p * q) = (p - 1) * (q - 1) := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr h), Nat.totient_prime hp, Nat.totient_prime hq]

theorem two_pow_add_three_modEq_seven (n : ℕ) : 2 ^ (n + 3) ≡ 2 ^ n [MOD 7] := by
  rw [pow_add]
  simpa using Nat.ModEq.mul_left (2^n) (by decide : 2^3 ≡ 1 [MOD 7])

theorem exists_run_of_composites (n : ℕ) : ∃ m : ℕ, ∀ k : ℕ, 2 ≤ k → k ≤ n + 1 → ¬ Nat.Prime (m + k) := ⟨Nat.factorial (n+1), fun k hk1 hk2 hp => by
  have := (Nat.dvd_prime hp).1 (dvd_add (Nat.dvd_factorial (by omega) hk2) dvd_rfl)
  have := Nat.factorial_pos (n+1)
  omega⟩

theorem int_cube_mod_seven (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  have : 0 ≤ n % 7 := by omega
  have : n % 7 < 7 := by omega
  interval_cases hn : n % 7 <;> simp [pow_succ, Int.mul_emod, hn]

theorem int_sq_mod_ten (n : ℤ) : n ^ 2 % 10 = 0 ∨ n ^ 2 % 10 = 1 ∨ n ^ 2 % 10 = 4 ∨ n ^ 2 % 10 = 5 ∨ n ^ 2 % 10 = 6 ∨ n ^ 2 % 10 = 9 := by
  have : 0 ≤ n % 10 := by omega
  have : n % 10 < 10 := by omega
  rw [pow_two, Int.mul_emod]
  interval_cases n % 10 <;> omega

theorem sum_three_squares_mod_eight_ne_seven (x y z : ℤ) : (x ^ 2 + y ^ 2 + z ^ 2) % 8 ≠ 7 := by
  have sq : ∀ x : ℤ, x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := fun x => by
    rw [pow_two, Int.mul_emod]
    have := Int.emod_nonneg x (by decide : (8:ℤ) ≠ 0)
    have := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 8)
    interval_cases x % 8 <;> omega
  have := sq x
  have := sq y
  have := sq z
  omega

theorem three_dvd_both_of_dvd_sum_two_squares (a b : ℤ) (h : (3 : ℤ) ∣ a ^ 2 + b ^ 2) : (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b := by
  have key : ∀ x y : ZMod 3, x^2 + y^2 = 0 → x = 0 ∧ y = 0 := by decide
  have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a^2+b^2) 3).2 h
  push_cast at h1
  exact (key _ _ h1).imp (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).1 (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).1

theorem thirteen_dvd_pow_twenty_seven_sub_one (n : ℕ) : (13 : ℤ) ∣ 27 ^ n - 1 := by simpa using (by norm_num : (13 : ℤ) ∣ 27 - 1).trans (sub_dvd_pow_sub_pow (27 : ℤ) 1 n)

theorem seven_dvd_iff_seven_dvd_truncated (n : ℕ) : (7 : ℤ) ∣ (n : ℤ) ↔ (7 : ℤ) ∣ ((n / 10 : ℕ) : ℤ) - 2 * ((n % 10 : ℕ) : ℤ) := by omega

theorem prime_sq_add_two_prime_eq_three (p : ℕ) (hp : Nat.Prime p) (h : Nat.Prime (p ^ 2 + 2)) : p = 3 := by
  by_contra hne
  have h2 := hp.two_le
  have h3 : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h3 with h3 | h3 | h3
  · have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h3)
    omega
  all_goals
    rcases h.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero (by simp [Nat.add_mod, Nat.pow_mod, h3])) with h1 | h1 <;> nlinarith

theorem prime_dvd_sq_add_one_imp (p n : ℕ) (hp : Nat.Prime p) (h : p ∣ n ^ 2 + 1) : p = 2 ∨ p % 4 = 1 := by
  haveI := Fact.mk hp
  have h0 : ((n ^ 2 + 1 : ℕ) : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p _).mpr h
  push_cast at h0
  have h3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp ⟨n, by linear_combination -h0⟩
  have := hp.eq_two_or_odd
  omega

theorem exists_prime_between_and_factorial_succ (n : ℕ) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ Nat.factorial n + 1 := by
  have hp : (Nat.factorial n + 1).minFac.Prime :=
    Nat.minFac_prime (by have := n.factorial_pos; omega)
  refine ⟨_, hp, ?_, Nat.minFac_le (by omega)⟩
  by_contra h
  exact hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right (Nat.dvd_factorial hp.pos (not_lt.mp h))).mp (Nat.minFac_dvd _)))

theorem gcd_two_mul_add_one_nine_mul_add_four (n : ℕ) : Nat.gcd (2 * n + 1) (9 * n + 4) = 1 := by
  have h : 9 * (2 * n + 1) = 2 * (9 * n + 4) + 1 := by ring
  have h2 := (Nat.gcd_dvd_left (2 * n + 1) (9 * n + 4)).mul_left 9
  rw [h] at h2
  exact Nat.dvd_one.mp ((Nat.dvd_add_right ((Nat.gcd_dvd_right _ _).mul_left 2)).mp h2)

theorem coprime_iff_exists_bezout (a b : ℕ) : Nat.Coprime a b ↔ ∃ x y : ℤ, (a : ℤ) * x + (b : ℤ) * y = 1 := ⟨fun h => let ⟨x, y, e⟩ := Nat.isCoprime_iff_coprime.2 h; ⟨x, y, by linarith⟩,
  fun ⟨x, y, e⟩ => Nat.isCoprime_iff_coprime.1 ⟨x, y, by linarith⟩⟩

theorem linear_congruence_solvable_iff (a b n : ℤ) : (∃ x : ℤ, a * x ≡ b [ZMOD n]) ↔ (Int.gcd a n : ℤ) ∣ b := by
  constructor
  · rintro ⟨x, hx⟩
    simpa using (dvd_add ((Int.gcd_dvd_right ..).trans (Int.modEq_iff_dvd.mp hx)) ((Int.gcd_dvd_left ..).mul_right x) : (Int.gcd a n : ℤ) ∣ b - a * x + a * x)
  · rintro ⟨k, hk⟩
    exact ⟨Int.gcdA a n * k, Int.modEq_iff_dvd.mpr ⟨Int.gcdB a n * k, by linear_combination hk + k * Int.gcd_eq_gcd_ab a n⟩⟩

theorem int_pow_prime_sub_one_modEq_one (p : ℕ) (hp : Nat.Prime p) (a : ℤ) (h : ¬ (p : ℤ) ∣ a) : a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ)] := Int.ModEq.pow_card_sub_one_eq_one hp ((Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp).irreducible).2 h).symm

theorem sixtyfour_dvd_nine_pow_sub_eight_mul_sub_one (n : ℕ) : (64 : ℤ) ∣ 9 ^ n - 8 * (n : ℤ) - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨9*c + k, by push_cast; rw [pow_succ]; linarith⟩

theorem prime_iff_wilson_zmod (n : ℕ) (h : n ≠ 1) : Nat.Prime n ↔ (((n - 1).factorial : ℕ) : ZMod n) = -1 := Nat.prime_iff_fac_equiv_neg_one h

theorem totient_two_pow (n : ℕ) (h : 0 < n) : Nat.totient (2 ^ n) = 2 ^ (n - 1) := by simp [Nat.totient_prime_pow Nat.prime_two h]

theorem zmod_isUnit_iff_coprime (a n : ℕ) : IsUnit (a : ZMod n) ↔ Nat.Coprime a n := ZMod.isUnit_iff_coprime a n

theorem two_pow_hundred_mod_seven : 2 ^ 100 % 7 = 2 := rfl

theorem prime_cube_sub_one_eq_two (n : ℕ) (h : Nat.Prime (n ^ 3 - 1)) : n = 2 := by
  rcases n with _|_|m
  · norm_num at h
  · norm_num at h
  · have key : (m+1+1)^3 - 1 = (m+1)*((m+1+1)^2+(m+1+1)+1) := by
      have : (m+1+1)^3 = (m+1)*((m+1+1)^2+(m+1+1)+1) + 1 := by ring
      rw [this, Nat.add_sub_cancel]
    rw [key, Nat.prime_mul_iff] at h
    rcases h with h1 | h1
    · exfalso
      nlinarith [h1.2, sq_nonneg (m+1+1)]
    · have := h1.2
      omega

theorem not_prime_pow_four_add_sq_add_one (n : ℕ) (h : 2 ≤ n) : ¬ Nat.Prime (n ^ 4 + n ^ 2 + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show (m + 2) ^ 4 + (m + 2) ^ 2 + 1 = (m ^ 2 + 3 * m + 3) * (m ^ 2 + 5 * m + 7) by ring, Nat.prime_mul_iff]
  rintro (⟨_, h⟩ | ⟨_, h⟩) <;> omega

theorem not_sum_two_squares_of_mod_four_eq_three (n : ℕ) (h : n % 4 = 3) : ¬ ∃ a b : ℕ, a ^ 2 + b ^ 2 = n := by
  rintro ⟨a, b, rfl⟩
  rw [Nat.add_mod, Nat.pow_mod a, Nat.pow_mod b] at h
  rcases (by omega : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3) with ha | ha | ha | ha <;>
  rcases (by omega : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3) with hb | hb | hb | hb <;>
    norm_num [ha, hb] at h

theorem int_fourth_pow_mod_three (n : ℤ) : n ^ 4 % 3 = 0 ∨ n ^ 4 % 3 = 1 := by
  have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h3 with h | h | h <;> simp [pow_succ, Int.mul_emod, h]

theorem prime_mod_four_of_ne_two (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : p % 4 = 1 ∨ p % 4 = 3 := by have := hp.eq_two_or_odd; omega

theorem gcd_three_mul_add_two_five_mul_add_three (n : ℕ) : Nat.gcd (3 * n + 2) (5 * n + 3) = 1 := by
  have h3 := (Nat.gcd_dvd_left (3*n+2) (5*n+3)).mul_left 5
  rw [show 5*(3*n+2) = 3*(5*n+3)+1 by ring] at h3
  exact Nat.dvd_one.mp ((Nat.dvd_add_right ((Nat.gcd_dvd_right _ _).mul_left 3)).mp h3)

theorem sum_properDivisors_prime (p : ℕ) (hp : Nat.Prime p) : ∑ i ∈ Nat.properDivisors p, i = 1 := by simp [hp.properDivisors]

theorem modEq_three_digit_sum (n : ℕ) : n ≡ (Nat.digits 10 n).sum [MOD 3] := Nat.modEq_three_digits_sum n

theorem sq_dvd_succ_pow_sub_one (n : ℕ) : (n : ℤ) ^ 2 ∣ ((n : ℤ) + 1) ^ n - 1 := by
  have key : ∀ k : ℕ, (n:ℤ)^2 ∣ ((n:ℤ)+1)^k - 1 - (k:ℤ)*n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      convert dvd_add (dvd_mul_of_dvd_right ih ((n:ℤ)+1)) (dvd_mul_left ((n:ℤ)^2) (k:ℤ)) using 1
      push_cast; ring
  convert dvd_add (key n) (dvd_refl ((n:ℤ)^2)) using 1
  ring

theorem two_pow_mod_nine_mem (n : ℕ) : 2 ^ n % 9 = 1 ∨ 2 ^ n % 9 = 2 ∨ 2 ^ n % 9 = 4 ∨ 2 ^ n % 9 = 5 ∨ 2 ^ n % 9 = 7 ∨ 2 ^ n % 9 = 8 := by
  induction n <;> simp [pow_succ] at * <;> omega

theorem coprime_fib_succ (n : ℕ) : Nat.Coprime (Nat.fib n) (Nat.fib (n + 1)) := Nat.fib_coprime_fib_succ n

theorem thirteen_dvd_four_pow_add_three_pow (n : ℕ) : 13 ∣ 4 ^ (2 * n + 1) + 3 ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 4 ^ (2 * (n + 1) + 1) + 3 ^ (n + 1 + 2) = 3 * (4 ^ (2 * n + 1) + 3 ^ (n + 2)) + 13 * 4 ^ (2 * n + 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_right ih 3) (dvd_mul_right 13 _)

theorem coprime_of_mul_modEq_one (a b n : ℕ) (h : a * b ≡ 1 [MOD n]) : Nat.Coprime a n := Nat.coprime_of_mul_modEq_one b h

theorem prime_dvd_central_binom_of_lt_le (p n : ℕ) (hp : Nat.Prime p) (h1 : n < p) (h2 : p ≤ 2 * n) : p ∣ Nat.choose (2 * n) n := hp.dvd_choose h1 (by omega) h2

theorem totient_thirty_six : Nat.totient 36 = 12 := by
  rw [show 36 = 2^2*3^2 by rfl, Nat.totient_mul (by norm_num), Nat.totient_prime_pow Nat.prime_two two_pos, Nat.totient_prime_pow Nat.prime_three two_pos]
  norm_num

theorem not_prime_one_thousand_one : ¬ Nat.Prime 1001 := by
  norm_num

theorem prime_triple_p_add_four_add_eight (p : ℕ) (hp : Nat.Prime p) (h4 : Nat.Prime (p + 4)) (h8 : Nat.Prime (p + 8)) : p = 3 := by
  have := hp.eq_one_or_self_of_dvd 3
  have := h4.eq_one_or_self_of_dvd 3
  have := h8.eq_one_or_self_of_dvd 3
  omega

theorem prime_fourth_pow_sub_one_dvd_240 (p : ℕ) (hp : Nat.Prime p) (h : 7 ≤ p) : 240 ∣ p ^ 4 - 1 := by
  have h2 : p % 2 ≠ 0 := fun h0 => by
    have := hp.eq_one_or_self_of_dvd 2 (by omega); omega
  have h3 : p % 3 ≠ 0 := fun h0 => by
    have := hp.eq_one_or_self_of_dvd 3 (by omega); omega
  have h5 : p % 5 ≠ 0 := fun h0 => by
    have := hp.eq_one_or_self_of_dvd 5 (by omega); omega
  have aux : ∀ r : ℕ, r < 240 → r % 2 ≠ 0 → r % 3 ≠ 0 → r % 5 ≠ 0 → r ^ 4 % 240 = 1 := by
    intro r hr a b c
    interval_cases r <;> omega
  have key : p ^ 4 % 240 = 1 := by
    rw [Nat.pow_mod]
    apply aux <;> omega
  have := Nat.one_le_pow 4 p hp.pos
  omega

theorem nine_dvd_two_digit_reverse_sub (a b : ℤ) : (9 : ℤ) ∣ (10 * a + b) - (10 * b + a) := by omega

theorem prime_mod_eight_of_ne_two (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
  have := hp.eq_two_or_odd
  omega

theorem sixteen_dvd_iff_sixteen_dvd_mod_ten_thousand (n : ℕ) : 16 ∣ n ↔ 16 ∣ n % 10000 := by
  omega

theorem eight_dvd_prime_sq_sub_one (p : ℕ) (hp : Nat.Prime p) (h : 3 ≤ p) : 8 ∣ p ^ 2 - 1 := by
  have : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have : p ^ 2 % 8 = 1 := by
    rcases (by omega : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7) with h | h | h | h <;> simp [pow_two, Nat.mul_mod, h]
  omega

theorem int_sq_mod_thirteen (n : ℤ) : n ^ 2 % 13 = 0 ∨ n ^ 2 % 13 = 1 ∨ n ^ 2 % 13 = 3 ∨ n ^ 2 % 13 = 4 ∨ n ^ 2 % 13 = 9 ∨ n ^ 2 % 13 = 10 ∨ n ^ 2 % 13 = 12 := by
  rw [pow_two, Int.mul_emod]
  have := Int.emod_nonneg n (by norm_num : (13:ℤ) ≠ 0)
  have := Int.emod_lt_of_pos n (by norm_num : (0:ℤ) < 13)
  interval_cases n % 13 <;> simp

theorem int_fourth_pow_mod_eight (n : ℤ) : n ^ 4 % 8 = 0 ∨ n ^ 4 % 8 = 1 := by
  rcases (by omega : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) with h | h | h | h | h | h | h | h <;>
    simp [pow_succ, Int.mul_emod, h]

theorem gcd_self_add_two_dvd_two (n : ℕ) : Nat.gcd n (n + 2) ∣ 2 := (Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _)

theorem card_divisors_eq_two_iff_prime (n : ℕ) : (Nat.divisors n).card = 2 ↔ Nat.Prime n := by
  constructor
  · intro h
    obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp h
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at h
    have hn1 : n ≠ 1 := by
      rintro rfl
      simp at h
    have h1 : 1 ∈ Nat.divisors n := by simp [hn0]
    have hn : n ∈ Nat.divisors n := by simp [hn0]
    rw [hs] at h1 hn
    simp at h1 hn
    rw [Nat.prime_def]
    refine ⟨by omega, ?_⟩
    intro m hmd
    have hm : m ∈ Nat.divisors n := by simp [hn0, hmd]
    rw [hs] at hm
    simp at hm
    omega
  · intro hp
    rw [Nat.Prime.divisors hp]
    exact Finset.card_pair hp.one_lt.ne

theorem not_prime_two_pow_odd_add_one (n : ℕ) (h : 1 ≤ n) : ¬ Nat.Prime (2 ^ (2 * n + 1) + 1) := by
  intro hp
  have := hp.eq_one_or_self_of_dvd 3 (by simpa using Odd.nat_add_dvd_pow_add_pow 2 1 (odd_two_mul_add_one n))
  have : 8 ≤ 2^(2*n+1) := by
    calc 8 = 2^3 := by norm_num
      _ ≤ 2^(2*n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem prime_succ_prime_eq_two (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : q = p + 1) : p = 2 := by
  have := hp.two_le
  rcases hp.eq_two_or_odd with h1 | h1 <;> rcases hq.eq_two_or_odd with h2 | h2 <;> omega

theorem sum_divisors_twenty : ∑ d ∈ Nat.divisors 20, d = 42 := by decide

theorem lcm_eighty_four_ninety : Nat.lcm 84 90 = 1260 := rfl

theorem zmod_mul_pow_sub_two_eq_one (p : ℕ) [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) : a * a ^ (p - 2) = 1 := by
  have := (Fact.out : p.Prime).two_le
  rw [← pow_succ', show p - 2 + 1 = p - 1 by omega, ZMod.pow_card_sub_one_eq_one ha]

theorem modEq_lcm_of_modEq_of_modEq (a b m n : ℕ) (hm : a ≡ b [MOD m]) (hn : a ≡ b [MOD n]) : a ≡ b [MOD Nat.lcm m n] := Nat.modEq_and_modEq_iff_modEq_lcm.1 ⟨hm, hn⟩

theorem exists_dvd_among_consecutive (n a : ℕ) (hn : 0 < n) : ∃ k : ℕ, a ≤ k ∧ k < a + n ∧ n ∣ k := by
  have := Nat.div_add_mod (a + n - 1) n
  have := Nat.mod_lt (a + n - 1) hn
  exact ⟨n * ((a + n - 1) / n), by omega, by omega, Dvd.intro _ rfl⟩

end NumberTheory
