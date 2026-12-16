import Mathlib

namespace NumberTheory

theorem coprime_of_mul_modEq_one (a b n : ℕ) (h : a * b ≡ 1 [MOD n]) : Nat.Coprime a n := by
  have hd : Nat.gcd a n ∣ 1 := by
    have hda : Nat.gcd a n ∣ a := Nat.gcd_dvd_left a n
    have hdn : Nat.gcd a n ∣ n := Nat.gcd_dvd_right a n
    have h1 : Nat.gcd a n ∣ a * b % n :=
      (Nat.dvd_mod_iff hdn).2 (dvd_mul_of_dvd_left hda b)
    have h2 : a * b % n = 1 % n := h
    rw [h2] at h1
    rcases Nat.lt_or_ge 1 n with hn | hn
    · rwa [Nat.mod_eq_of_lt hn] at h1
    · interval_cases n
      · simpa using h1
      · simpa using hdn
  exact Nat.dvd_one.mp hd

theorem three_dvd_both_of_dvd_sum_two_squares (a b : ℤ) (h : (3 : ℤ) ∣ a ^ 2 + b ^ 2) : (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b := by
  have h0 := Int.emod_eq_zero_of_dvd h
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, ha, hb] at h0 <;> omega

theorem modEq_lcm_of_modEq_of_modEq (a b m n : ℕ) (hm : a ≡ b [MOD m]) (hn : a ≡ b [MOD n]) : a ≡ b [MOD Nat.lcm m n] := by
  first
  | exact (Nat.modEq_lcm).2 ⟨hm, hn⟩
  | exact (Nat.modEq_and_modEq_iff_modEq_lcm).1 ⟨hm, hn⟩
  | (rw [Nat.modEq_iff_dvd] at hm hn ⊢
     have := Int.natCast_dvd_natCast
     exact_mod_cast (Int.lcm_dvd hm hn : ((Int.lcm (m:ℤ) (n:ℤ) : ℕ) : ℤ) ∣ _))

theorem sum_properDivisors_prime (p : ℕ) (hp : Nat.Prime p) : ∑ i ∈ Nat.properDivisors p, i = 1 := by
  rw [Nat.Prime.properDivisors hp]
  simp

theorem two_pow_mod_nine_mem (n : ℕ) : 2 ^ n % 9 = 1 ∨ 2 ^ n % 9 = 2 ∨ 2 ^ n % 9 = 4 ∨ 2 ^ n % 9 = 5 ∨ 2 ^ n % 9 = 7 ∨ 2 ^ n % 9 = 8 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

theorem totient_thirty_six : Nat.totient 36 = 12 := by
  first
  | decide
  | rfl
  | (have h : (36:ℕ) = 2 ^ 2 * 3 ^ 2 := by norm_num
     rw [h, Nat.totient_mul (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num),
       Nat.totient_prime_pow (by norm_num) (by norm_num)]
     norm_num)

theorem int_pow_prime_sub_one_modEq_one (p : ℕ) (hp : Nat.Prime p) (a : ℤ) (h : ¬ (p : ℤ) ∣ a) : a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ)] := by
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hc : IsCoprime (p : ℤ) a := (Irreducible.coprime_iff_not_dvd hpi.irreducible).2 h
  exact Int.ModEq.pow_card_sub_one_eq_one hp hc.symm

theorem sum_divisors_twenty : ∑ d ∈ Nat.divisors 20, d = 42 := by
  first
  | decide
  | rfl
  | (have : Nat.divisors 20 = {1, 2, 4, 5, 10, 20} := by decide
     rw [this]
     rfl)
  | simp [Nat.divisors]

theorem two_pow_add_three_modEq_seven (n : ℕ) : 2 ^ (n + 3) ≡ 2 ^ n [MOD 7] := by
  have h : (2:ℕ)^3 ≡ 1 [MOD 7] := by decide
  have := Nat.ModEq.mul_left (2^n) h
  first
  | simpa [pow_add] using this
  | (rw [pow_add]; simpa using this)
  | (unfold Nat.ModEq; rw [pow_add]; norm_num; omega)

theorem gcd_three_mul_add_two_five_mul_add_three (n : ℕ) : Nat.gcd (3 * n + 2) (5 * n + 3) = 1 := by
  have h1 : Nat.gcd (3 * n + 2) (5 * n + 3) ∣ 3 * n + 2 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (3 * n + 2) (5 * n + 3) ∣ 5 * n + 3 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (3 * n + 2) (5 * n + 3) ∣ 5 * (3 * n + 2) := dvd_mul_of_dvd_right h1 5
  have h4 : Nat.gcd (3 * n + 2) (5 * n + 3) ∣ 3 * (5 * n + 3) := dvd_mul_of_dvd_right h2 3
  have h5 : Nat.gcd (3 * n + 2) (5 * n + 3) ∣ 3 * (5 * n + 3) + 1 := by
    have e : 3 * (5 * n + 3) + 1 = 5 * (3 * n + 2) := by ring
    rw [e]
    exact h3
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h4).mp h5)

theorem sixteen_dvd_odd_pow_four_sub_one (n : ℤ) (h : Odd n) : (16 : ℤ) ∣ n ^ 4 - 1 := by
  obtain ⟨k, hk⟩ := h
  have he : Even (k * (k + 1)) := Int.even_mul_succ_self k
  obtain ⟨m, hm⟩ := he
  refine ⟨m * (4 * m + 1), ?_⟩
  subst hk
  linear_combination (16 * (k * (k + 1) + 2 * m) + 8) * hm

theorem zmod_isUnit_iff_coprime (a n : ℕ) : IsUnit (a : ZMod n) ↔ Nat.Coprime a n := by
  first
  | exact ZMod.isUnit_iff_coprime a n
  | exact (ZMod.isUnit_iff_coprime a n)
  | (have := ZMod.isUnit_iff_coprime a n
     exact this)

theorem thirteen_dvd_four_pow_add_three_pow (n : ℕ) : 13 ∣ 4 ^ (2 * n + 1) + 3 ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have e1 : (4:ℕ) ^ (2 * (k + 1) + 1) = 16 * 4 ^ (2 * k + 1) := by ring
    have e2 : (3:ℕ) ^ (k + 1 + 2) = 3 * 3 ^ (k + 2) := by ring
    rw [e1, e2]
    generalize 4 ^ (2 * k + 1) = x at *
    generalize 3 ^ (k + 2) = y at *
    omega

theorem thirteen_dvd_pow_twenty_seven_sub_one (n : ℕ) : (13 : ℤ) ∣ 27 ^ n - 1 := by
  have h : (27:ℤ) ≡ 1 [ZMOD 13] := by
    unfold Int.ModEq
    norm_num
  have h2 := h.pow n
  rw [one_pow] at h2
  exact (Int.modEq_iff_dvd.mp h2.symm)

theorem exists_prime_between_and_factorial_succ (n : ℕ) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ Nat.factorial n + 1 := by
  have hpos := Nat.factorial_pos n
  have hne : Nat.factorial n + 1 ≠ 1 := by omega
  have hp := Nat.minFac_prime hne
  have hd := Nat.minFac_dvd (Nat.factorial n + 1)
  refine ⟨Nat.minFac (Nat.factorial n + 1), hp, ?_, Nat.minFac_le (by omega)⟩
  by_contra hlt
  push_neg at hlt
  have h1 : Nat.minFac (Nat.factorial n + 1) ∣ Nat.factorial n :=
    Nat.dvd_factorial hp.pos hlt
  have h2 : Nat.minFac (Nat.factorial n + 1) ∣ 1 := (Nat.dvd_add_right h1).mp hd
  exact hp.one_lt.ne' (Nat.dvd_one.mp h2)

theorem totient_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Nat.totient (p * q) = (p - 1) * (q - 1) := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).2 h), Nat.totient_prime hp, Nat.totient_prime hq]

theorem gcd_self_add_two_dvd_two (n : ℕ) : Nat.gcd n (n + 2) ∣ 2 := by
  have h1 : Nat.gcd n (n + 2) ∣ n := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd n (n + 2) ∣ n + 2 := Nat.gcd_dvd_right _ _
  exact (Nat.dvd_add_right h1).mp h2

theorem prime_triple_p_add_two_add_four (p : ℕ) (hp : Nat.Prime p) (h2 : Nat.Prime (p + 2)) (h4 : Nat.Prime (p + 4)) : p = 3 := by
  have h3 : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h3 with h | h | h
  · have hd : 3 ∣ p := by omega
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 hd).symm
  · have hd : 3 ∣ p + 2 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h2).1 hd
    have := hp.two_le
    omega
  · have hd : 3 ∣ p + 4 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h4).1 hd
    omega

theorem sixteen_dvd_iff_sixteen_dvd_mod_ten_thousand (n : ℕ) : 16 ∣ n ↔ 16 ∣ n % 10000 := by
  omega

theorem int_cube_mod_seven (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  have h1 : n ^ 3 % 7 = (n % 7) ^ 3 % 7 := ((Int.mod_modEq n 7).symm.pow 3)
  have h : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rw [h1]
  rcases h with h | h | h | h | h | h | h <;> simp [h]

theorem card_divisors_eq_two_iff_prime (n : ℕ) : (Nat.divisors n).card = 2 ↔ Nat.Prime n := by
  constructor
  · intro h
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at h
    have hn1 : n ≠ 1 := by
      rintro rfl
      simp at h
    have hlt : 1 ≠ n := fun e => hn1 e.symm
    have hsub : ({1, n} : Finset ℕ) ⊆ Nat.divisors n := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp [hn0]
      · simp [hn0]
    have hc : (Nat.divisors n).card ≤ ({1, n} : Finset ℕ).card := by
      rw [h, Finset.card_pair hlt]
    have heq := Finset.eq_of_subset_of_card_le hsub hc
    rw [Nat.prime_def]
    refine ⟨by omega, ?_⟩
    intro m hm
    have : m ∈ Nat.divisors n := Nat.mem_divisors.2 ⟨hm, hn0⟩
    rw [← heq] at this
    simpa using this
  · intro hp
    rw [Nat.Prime.divisors hp, Finset.card_pair]
    exact fun e => hp.one_lt.ne e

theorem prime_succ_prime_eq_two (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : q = p + 1) : p = 2 := by
  rcases Nat.even_or_odd p with he | ho
  · have hd : 2 ∣ p := even_iff_two_dvd.mp he
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hd).symm
  · have hd : 2 ∣ q := by
      obtain ⟨k, hk⟩ := ho
      exact ⟨k + 1, by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 hd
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
  have hpos : 0 < p ^ 4 := Nat.pow_pos (by omega)
  generalize p ^ 4 = x at *
  omega

theorem zmod_mul_pow_sub_two_eq_one (p : ℕ) [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) : a * a ^ (p - 2) = 1 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h := ZMod.pow_card_sub_one_eq_one ha
  have e : p - 1 = (p - 2) + 1 := by omega
  rw [e, pow_succ'] at h
  exact h

theorem prime_dvd_central_binom_of_lt_le (p n : ℕ) (hp : Nat.Prime p) (h1 : n < p) (h2 : p ≤ 2 * n) : p ∣ Nat.choose (2 * n) n := by
  have hd : p ∣ Nat.factorial (2 * n) := Nat.dvd_factorial hp.pos h2
  have he := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  have e : 2 * n - n = n := by omega
  rw [e] at he
  rw [← he] at hd
  have hn : ¬ p ∣ Nat.factorial n := by
    rw [hp.dvd_factorial]
    omega
  rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
  · rcases (Nat.Prime.dvd_mul hp).1 h with h' | h'
    · exact h'
    · exact absurd h' hn
  · exact absurd h hn

theorem not_prime_two_pow_odd_add_one (n : ℕ) (h : 1 ≤ n) : ¬ Nat.Prime (2 ^ (2 * n + 1) + 1) := by
  intro hp
  have h4 : 4 ^ n % 3 = 1 := by
    rw [Nat.pow_mod]; norm_num
  have e : 2 ^ (2 * n + 1) = 2 * 4 ^ n := by
    rw [pow_succ, pow_mul]; ring
  have h3 : 3 ∣ 2 ^ (2 * n + 1) + 1 := by
    omega
  have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h3
  have hge : 2 ^ 3 ≤ 2 ^ (2 * n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma sq_dvd_succ_pow_sub_one_aux (n : ℤ) (k : ℕ) : n ^ 2 ∣ (n + 1) ^ k - 1 - (k : ℤ) * n := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨(n + 1) * c + k, by push_cast; linear_combination (n + 1) * hc⟩

theorem sq_dvd_succ_pow_sub_one (n : ℕ) : (n : ℤ) ^ 2 ∣ ((n : ℤ) + 1) ^ n - 1 := by
  have h := sq_dvd_succ_pow_sub_one_aux (n : ℤ) n
  have h2 : (n : ℤ) ^ 2 ∣ (n : ℤ) * n := ⟨1, by ring⟩
  have h3 := dvd_add h h2
  have e : ((n : ℤ) + 1) ^ n - 1 - (n : ℤ) * n + (n : ℤ) * n = ((n : ℤ) + 1) ^ n - 1 := by
    ring
  rw [e] at h3
  exact h3

theorem int_fourth_pow_mod_three (n : ℤ) : n ^ 4 % 3 = 0 ∨ n ^ 4 % 3 = 1 := by
  have h1 : n ^ 4 % 3 = (n % 3) ^ 4 % 3 := ((Int.mod_modEq n 3).symm.pow 4)
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rw [h1]
  rcases h with h | h | h <;> first | simp [h] | norm_num [h]

theorem coprime_mul_succ_two_mul_add_one (n : ℕ) : Nat.Coprime (n * (n + 1)) (2 * n + 1) := by
  have h1 : Nat.Coprime n (2 * n + 1) := by
    have a : Nat.gcd n (2 * n + 1) ∣ n := Nat.gcd_dvd_left _ _
    have b : Nat.gcd n (2 * n + 1) ∣ 2 * n + 1 := Nat.gcd_dvd_right _ _
    have c : Nat.gcd n (2 * n + 1) ∣ 2 * n := dvd_mul_of_dvd_right a 2
    exact Nat.dvd_one.mp ((Nat.dvd_add_right c).mp b)
  have h2 : Nat.Coprime (n + 1) (2 * n + 1) := by
    have a : Nat.gcd (n + 1) (2 * n + 1) ∣ n + 1 := Nat.gcd_dvd_left _ _
    have b : Nat.gcd (n + 1) (2 * n + 1) ∣ 2 * n + 1 := Nat.gcd_dvd_right _ _
    have c : Nat.gcd (n + 1) (2 * n + 1) ∣ 2 * (n + 1) := dvd_mul_of_dvd_right a 2
    have c' : Nat.gcd (n + 1) (2 * n + 1) ∣ (2 * n + 1) + 1 := by
      have e : 2 * n + 1 + 1 = 2 * (n + 1) := by ring
      rw [e]
      exact c
    exact Nat.dvd_one.mp ((Nat.dvd_add_right b).mp c')
  exact Nat.coprime_mul_iff_left.mpr ⟨h1, h2⟩

lemma int_sq_mod_eight_aux (n : ℤ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  have h1 : n ^ 2 % 8 = (n % 8) ^ 2 % 8 := ((Int.mod_modEq n 8).symm.pow 2)
  have h : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
  rw [h1]
  rcases h with h | h | h | h | h | h | h | h <;> simp [h]

theorem sum_three_squares_mod_eight_ne_seven (x y z : ℤ) : (x ^ 2 + y ^ 2 + z ^ 2) % 8 ≠ 7 := by
  have a := int_sq_mod_eight_aux x
  have b := int_sq_mod_eight_aux y
  have c := int_sq_mod_eight_aux z
  generalize x ^ 2 = p at *
  generalize y ^ 2 = q at *
  generalize z ^ 2 = r at *
  omega

theorem two_pow_hundred_mod_seven : 2 ^ 100 % 7 = 2 := by
  first
  | norm_num
  | decide
  | rfl

end NumberTheory
