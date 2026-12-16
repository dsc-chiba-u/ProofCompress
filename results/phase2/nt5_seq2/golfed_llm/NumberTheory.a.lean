import Mathlib

namespace NumberTheory

theorem coprime_of_mul_modEq_one (a b n : ℕ) (h : a * b ≡ 1 [MOD n]) : Nat.Coprime a n := Nat.coprime_of_mul_modEq_one b h

theorem three_dvd_both_of_dvd_sum_two_squares (a b : ℤ) (h : (3 : ℤ) ∣ a ^ 2 + b ^ 2) : (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b := by
  have h0 := Int.emod_eq_zero_of_dvd h
  rcases (by omega : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2) with ha | ha | ha <;>
  rcases (by omega : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2) with hb | hb | hb <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, ha, hb] at h0 <;> omega

theorem modEq_lcm_of_modEq_of_modEq (a b m n : ℕ) (hm : a ≡ b [MOD m]) (hn : a ≡ b [MOD n]) : a ≡ b [MOD Nat.lcm m n] := Nat.modEq_and_modEq_iff_modEq_lcm.1 ⟨hm, hn⟩

theorem sum_properDivisors_prime (p : ℕ) (hp : Nat.Prime p) : ∑ i ∈ Nat.properDivisors p, i = 1 := by simp [hp.properDivisors]

theorem two_pow_mod_nine_mem (n : ℕ) : 2 ^ n % 9 = 1 ∨ 2 ^ n % 9 = 2 ∨ 2 ^ n % 9 = 4 ∨ 2 ^ n % 9 = 5 ∨ 2 ^ n % 9 = 7 ∨ 2 ^ n % 9 = 8 := by
  induction n <;> simp [pow_succ] at * <;> omega

theorem totient_thirty_six : Nat.totient 36 = 12 := by first | decide | rfl

theorem int_pow_prime_sub_one_modEq_one (p : ℕ) (hp : Nat.Prime p) (a : ℤ) (h : ¬ (p : ℤ) ∣ a) : a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ)] := Int.ModEq.pow_card_sub_one_eq_one hp ((Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp).irreducible).2 h).symm

theorem sum_divisors_twenty : ∑ d ∈ Nat.divisors 20, d = 42 := by decide

theorem two_pow_add_three_modEq_seven (n : ℕ) : 2 ^ (n + 3) ≡ 2 ^ n [MOD 7] := by simpa [pow_add] using Nat.ModEq.mul_left (2^n) (by decide : 2^3 ≡ 1 [MOD 7])

theorem gcd_three_mul_add_two_five_mul_add_three (n : ℕ) : Nat.gcd (3 * n + 2) (5 * n + 3) = 1 := Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 3)).mp (by rw [show 3 * (5 * n + 3) + 1 = 5 * (3 * n + 2) by ring]; exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 5))

theorem sixteen_dvd_odd_pow_four_sub_one (n : ℤ) (h : Odd n) : (16 : ℤ) ∣ n ^ 4 - 1 := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self k
  exact ⟨m * (4 * m + 1), by linear_combination (16 * (k * (k + 1) + 2 * m) + 8) * hm⟩

theorem zmod_isUnit_iff_coprime (a n : ℕ) : IsUnit (a : ZMod n) ↔ Nat.Coprime a n := ZMod.isUnit_iff_coprime a n

theorem thirteen_dvd_four_pow_add_three_pow (n : ℕ) : 13 ∣ 4 ^ (2 * n + 1) + 3 ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have : 4 ^ (2 * (k + 1) + 1) = 16 * 4 ^ (2 * k + 1) := by ring
    have : 3 ^ (k + 1 + 2) = 3 * 3 ^ (k + 2) := by ring
    omega

theorem thirteen_dvd_pow_twenty_seven_sub_one (n : ℕ) : (13 : ℤ) ∣ 27 ^ n - 1 := by simpa using dvd_trans (by norm_num : (13:ℤ) ∣ 27 - 1) (sub_dvd_pow_sub_pow _ _ n)

theorem exists_prime_between_and_factorial_succ (n : ℕ) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ Nat.factorial n + 1 := by
  have hp := Nat.minFac_prime (n := Nat.factorial n + 1) (by have := Nat.factorial_pos n; omega)
  refine ⟨_, hp, ?_, Nat.minFac_le (Nat.succ_pos _)⟩
  by_contra h
  exact hp.not_dvd_one ((Nat.dvd_add_right (Nat.dvd_factorial hp.pos (by omega))).mp (Nat.minFac_dvd _))

theorem totient_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Nat.totient (p * q) = (p - 1) * (q - 1) := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).2 h), Nat.totient_prime hp, Nat.totient_prime hq]

theorem gcd_self_add_two_dvd_two (n : ℕ) : Nat.gcd n (n + 2) ∣ 2 := (Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _)

theorem prime_triple_p_add_two_add_four (p : ℕ) (hp : Nat.Prime p) (h2 : Nat.Prime (p + 2)) (h4 : Nat.Prime (p + 4)) : p = 3 := by
  rcases (by omega : 3 ∣ p ∨ 3 ∣ p + 2 ∨ 3 ∣ p + 4) with h | h | h <;>
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three ‹_›).1 h <;>
  have := hp.two_le <;> omega

theorem sixteen_dvd_iff_sixteen_dvd_mod_ten_thousand (n : ℕ) : 16 ∣ n ↔ 16 ∣ n % 10000 := by
  omega

theorem int_pow_emod_exists (n m : ℤ) (hm : 0 < m) (k : ℕ) :
    ∃ r : ℤ, 0 ≤ r ∧ r < m ∧ n ^ k % m = r ^ k % m :=
  ⟨n % m, Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm, (Int.mod_modEq n m).symm.pow k⟩

theorem int_cube_mod_seven (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  obtain ⟨r, h0, h1, h⟩ := int_pow_emod_exists n 7 (by norm_num) 3
  rw [h]
  interval_cases r <;> norm_num

theorem card_divisors_eq_two_iff_prime (n : ℕ) : (Nat.divisors n).card = 2 ↔ Nat.Prime n := by
  constructor
  · intro h
    have hn0 : n ≠ 0 := by rintro rfl; simp at h
    have hn1 : n ≠ 1 := by rintro rfl; simp at h
    have heq := Finset.eq_of_subset_of_card_le (s := {1, n}) (t := Nat.divisors n)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp [hn0])
      (by rw [h, Finset.card_pair (Ne.symm hn1)])
    refine Nat.prime_def.2 ⟨by omega, fun m hm => ?_⟩
    have : m ∈ Nat.divisors n := Nat.mem_divisors.2 ⟨hm, hn0⟩
    rw [← heq] at this
    simpa using this
  · intro hp
    rw [hp.divisors, Finset.card_pair hp.one_lt.ne]

theorem prime_succ_prime_eq_two (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : q = p + 1) : p = 2 := by
  have := hp.eq_two_or_odd
  have := hq.eq_two_or_odd
  have := hp.two_le
  omega

theorem prime_fourth_pow_sub_one_dvd_240 (p : ℕ) (hp : Nat.Prime p) (h : 7 ≤ p) : 240 ∣ p ^ 4 - 1 := by
  have h2 : p % 2 ≠ 0 := fun h0 => by
    have := hp.eq_one_or_self_of_dvd 2 (by omega)
    omega
  have h3 : p % 3 ≠ 0 := fun h0 => by
    have := hp.eq_one_or_self_of_dvd 3 (by omega)
    omega
  have h5 : p % 5 ≠ 0 := fun h0 => by
    have := hp.eq_one_or_self_of_dvd 5 (by omega)
    omega
  have k16 : ∀ r < 16, r % 2 = 1 → r ^ 4 % 16 = 1 := by decide
  have k3 : ∀ r < 3, r ≠ 0 → r ^ 4 % 3 = 1 := by decide
  have k5 : ∀ r < 5, r ≠ 0 → r ^ 4 % 5 = 1 := by decide
  have e16 : p ^ 4 % 16 = 1 := by
    rw [Nat.pow_mod]
    exact k16 _ (Nat.mod_lt _ (by norm_num)) (by omega)
  have e3 : p ^ 4 % 3 = 1 := by
    rw [Nat.pow_mod]
    exact k3 _ (Nat.mod_lt _ (by norm_num)) h3
  have e5 : p ^ 4 % 5 = 1 := by
    rw [Nat.pow_mod]
    exact k5 _ (Nat.mod_lt _ (by norm_num)) h5
  generalize p ^ 4 = x at *
  omega

theorem zmod_mul_pow_sub_two_eq_one (p : ℕ) [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) : a * a ^ (p - 2) = 1 := by
  have := (Fact.out : p.Prime).two_le
  rw [← pow_succ', show p - 2 + 1 = p - 1 by omega, ZMod.pow_card_sub_one_eq_one ha]

theorem prime_dvd_central_binom_of_lt_le (p n : ℕ) (hp : Nat.Prime p) (h1 : n < p) (h2 : p ≤ 2 * n) : p ∣ Nat.choose (2 * n) n := by
  have hd := Nat.dvd_factorial hp.pos h2
  rw [← Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n), show 2 * n - n = n by omega] at hd
  have hn : ¬ p ∣ Nat.factorial n := by
    rw [hp.dvd_factorial]
    omega
  exact (hp.dvd_mul.1 ((hp.dvd_mul.1 hd).resolve_right hn)).resolve_right hn

theorem not_prime_two_pow_odd_add_one (n : ℕ) (h : 1 ≤ n) : ¬ Nat.Prime (2 ^ (2 * n + 1) + 1) := by
  intro hp
  have h4 : 4 ^ n % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have e : 2 ^ (2 * n + 1) = 2 * 4 ^ n := by rw [pow_succ, pow_mul]; ring
  have := hp.eq_one_or_self_of_dvd 3 (by omega)
  have : 2 ^ 3 ≤ 2 ^ (2 * n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma sq_dvd_succ_pow_sub_one_aux (n : ℤ) (k : ℕ) : n ^ 2 ∣ (n + 1) ^ k - 1 - (k : ℤ) * n := by
  induction' k with k ih
  · simp
  obtain ⟨c, hc⟩ := ih
  exact ⟨(n + 1) * c + k, by push_cast; linear_combination (n + 1) * hc⟩

theorem sq_dvd_succ_pow_sub_one (n : ℕ) : (n : ℤ) ^ 2 ∣ ((n : ℤ) + 1) ^ n - 1 := by
  simpa using dvd_add (sq_dvd_succ_pow_sub_one_aux (n : ℤ) n) (sq (n : ℤ)).dvd

theorem int_fourth_pow_mod_three (n : ℤ) : n ^ 4 % 3 = 0 ∨ n ^ 4 % 3 = 1 := by
  obtain ⟨r, h0, h1, h⟩ := int_pow_emod_exists n 3 (by norm_num) 4
  rw [h]
  interval_cases r <;> norm_num

theorem coprime_mul_succ_two_mul_add_one (n : ℕ) : Nat.Coprime (n * (n + 1)) (2 * n + 1) := Nat.isCoprime_iff_coprime.mp ⟨-4, 2 * n + 1, by push_cast; ring⟩

lemma int_sq_mod_eight_aux (n : ℤ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  obtain ⟨r, h0, h1, h⟩ := int_pow_emod_exists n 8 (by norm_num) 2
  rw [h]
  interval_cases r <;> norm_num

theorem sum_three_squares_mod_eight_ne_seven (x y z : ℤ) : (x ^ 2 + y ^ 2 + z ^ 2) % 8 ≠ 7 := by
  have := int_sq_mod_eight_aux x
  have := int_sq_mod_eight_aux y
  have := int_sq_mod_eight_aux z
  omega

theorem two_pow_hundred_mod_seven : 2 ^ 100 % 7 = 2 := rfl

end NumberTheory
