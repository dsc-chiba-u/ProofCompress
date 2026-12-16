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

theorem pow_periodic_modEq (a m k r q : ℕ) (h : a ^ k ≡ 1 [MOD m]) :
    a ^ (r + k * q) ≡ a ^ r [MOD m] := by
  simpa [pow_add, pow_mul] using (h.pow q).mul_left (a ^ r)

theorem two_pow_add_three_modEq_seven (n : ℕ) : 2 ^ (n + 3) ≡ 2 ^ n [MOD 7] := pow_periodic_modEq 2 7 3 n 1 (by decide)

theorem gcd_dvd_of_lin (a b c x y : ℕ) (h : x * a + c = y * b) : Nat.gcd a b ∣ c :=
  (Nat.dvd_add_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_left a b) x)).mp
    (h ▸ dvd_mul_of_dvd_right (Nat.gcd_dvd_right a b) y)

theorem gcd_three_mul_add_two_five_mul_add_three (n : ℕ) : Nat.gcd (3 * n + 2) (5 * n + 3) = 1 := by
  rw [Nat.gcd_comm]
  exact Nat.dvd_one.mp (gcd_dvd_of_lin _ _ 1 3 5 (by ring))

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
  simpa using Nat.modEq_iff_dvd.mp (pow_periodic_modEq 27 13 1 0 n (by decide)).symm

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

theorem gcd_self_add_two_dvd_two (n : ℕ) : Nat.gcd n (n + 2) ∣ 2 := gcd_dvd_of_lin _ _ _ 1 1 (by ring)

theorem prime_dvd_one_of_three_eq (r p a b : ℕ) (hr : r.Prime) (hp : p.Prime) (ha : (p + a).Prime) (hb : (p + b).Prime) (h : r ∣ p ∨ r ∣ p + a ∨ r ∣ p + b) : p = r ∨ p + a = r ∨ p + b = r := by
  rcases h with h | h | h <;> simp_all [Nat.prime_dvd_prime_iff_eq]

theorem prime_triple_p_add_two_add_four (p : ℕ) (hp : Nat.Prime p) (h2 : Nat.Prime (p + 2)) (h4 : Nat.Prime (p + 4)) : p = 3 := by
  have := prime_dvd_one_of_three_eq 3 p 2 4 Nat.prime_three hp h2 h4 (by omega)
  have := hp.two_le
  omega

theorem sixteen_dvd_iff_sixteen_dvd_mod_ten_thousand (n : ℕ) : 16 ∣ n ↔ 16 ∣ n % 10000 := by
  omega

theorem int_pow_mod_residue (n : ℤ) (k : ℕ) (m : ℤ) (hm : 0 < m) :
    ∃ r : ℤ, 0 ≤ r ∧ r < m ∧ n ^ k % m = r ^ k % m :=
  ⟨n % m, Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm, (Int.mod_modEq n m).symm.pow k⟩

theorem int_cube_mod_seven (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  obtain ⟨r, h0, h1, h⟩ := int_pow_mod_residue n 3 7 (by norm_num)
  rw [h]
  interval_cases r <;> norm_num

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
  subst h
  have := prime_dvd_one_of_three_eq 2 p 1 1 Nat.prime_two hp hq hq (by omega)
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
  obtain ⟨r, h0, h1, h⟩ := int_pow_mod_residue n 4 3 (by norm_num)
  rw [h]
  interval_cases r <;> norm_num

theorem coprime_mul_succ_two_mul_add_one (n : ℕ) : Nat.Coprime (n * (n + 1)) (2 * n + 1) := by
  refine Nat.coprime_mul_iff_left.mpr ⟨?_, ?_⟩
  · rw [Nat.Coprime]
    exact Nat.dvd_one.mp (gcd_dvd_of_lin _ _ 1 2 1 (by ring))
  · rw [Nat.Coprime, Nat.gcd_comm]
    exact Nat.dvd_one.mp (gcd_dvd_of_lin _ _ 1 1 2 (by ring))

lemma int_sq_mod_eight_aux (n : ℤ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  obtain ⟨r, h0, h1, h⟩ := int_pow_mod_residue n 2 8 (by norm_num)
  rw [h]
  interval_cases r <;> norm_num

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
