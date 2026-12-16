import Mathlib

namespace NumberTheory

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

theorem exists_prime_between_and_factorial_succ (n : ℕ) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ Nat.factorial n + 1 := by
  have hp : (Nat.factorial n + 1).minFac.Prime :=
    Nat.minFac_prime (by have := n.factorial_pos; omega)
  refine ⟨_, hp, ?_, Nat.minFac_le (by omega)⟩
  by_contra h
  exact hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right (Nat.dvd_factorial hp.pos (not_lt.mp h))).mp (Nat.minFac_dvd _)))

theorem int_pow_prime_sub_one_modEq_one (p : ℕ) (hp : Nat.Prime p) (a : ℤ) (h : ¬ (p : ℤ) ∣ a) : a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ)] := Int.ModEq.pow_card_sub_one_eq_one hp ((Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp).irreducible).2 h).symm

theorem zmod_isUnit_iff_coprime (a n : ℕ) : IsUnit (a : ZMod n) ↔ Nat.Coprime a n := ZMod.isUnit_iff_coprime a n

theorem two_pow_hundred_mod_seven : 2 ^ 100 % 7 = 2 := rfl

theorem int_fourth_pow_mod_three (n : ℤ) : n ^ 4 % 3 = 0 ∨ n ^ 4 % 3 = 1 := by
  have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h3 with h | h | h <;> simp [pow_succ, Int.mul_emod, h]

theorem gcd_dvd_of_mul_eq_mul_add (a b : ℕ) {x y c : ℕ} (h : a * x = b * y + c) : Nat.gcd x y ∣ c :=
  (Nat.dvd_add_right ((Nat.gcd_dvd_right _ _).mul_left b)).mp (h ▸ (Nat.gcd_dvd_left x y).mul_left a)

theorem gcd_three_mul_add_two_five_mul_add_three (n : ℕ) : Nat.gcd (3 * n + 2) (5 * n + 3) = 1 := Nat.dvd_one.mp (gcd_dvd_of_mul_eq_mul_add 5 3 (by ring))

theorem sum_properDivisors_prime (p : ℕ) (hp : Nat.Prime p) : ∑ i ∈ Nat.properDivisors p, i = 1 := by simp [hp.properDivisors]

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

theorem sixteen_dvd_iff_sixteen_dvd_mod_ten_thousand (n : ℕ) : 16 ∣ n ↔ 16 ∣ n % 10000 := by
  omega

theorem gcd_self_add_two_dvd_two (n : ℕ) : Nat.gcd n (n + 2) ∣ 2 := by
  rw [Nat.gcd_comm]
  exact gcd_dvd_of_mul_eq_mul_add 1 1 (by ring)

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

theorem zmod_mul_pow_sub_two_eq_one (p : ℕ) [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) : a * a ^ (p - 2) = 1 := by
  have := (Fact.out : p.Prime).two_le
  rw [← pow_succ', show p - 2 + 1 = p - 1 by omega, ZMod.pow_card_sub_one_eq_one ha]

theorem modEq_lcm_of_modEq_of_modEq (a b m n : ℕ) (hm : a ≡ b [MOD m]) (hn : a ≡ b [MOD n]) : a ≡ b [MOD Nat.lcm m n] := Nat.modEq_and_modEq_iff_modEq_lcm.1 ⟨hm, hn⟩

end NumberTheory
