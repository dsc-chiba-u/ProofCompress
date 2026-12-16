import Mathlib

namespace NumberTheory

theorem six_dvd_cube_sub_self (n : ℤ) : 6 ∣ n ^ 3 - n := by
  apply Int.dvd_of_emod_eq_zero
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;>
    simp [h, pow_succ, Int.sub_emod, Int.mul_emod]

theorem odd_sq_sub_one_dvd_eight (n : ℤ) (h : Odd n) : 8 ∣ n ^ 2 - 1 := by
  obtain ⟨k, hk⟩ := h
  subst hk
  rcases Int.even_or_odd' k with ⟨m, hm | hm⟩
  · subst hm
    exact ⟨m*(2*m+1), by ring⟩
  · subst hm
    exact ⟨(2*m+1)*(m+1), by ring⟩

theorem gcd_two_mul_add_one_self (n : ℕ) : Nat.gcd (2 * n + 1) n = 1 := by
  have h1 : Nat.gcd (2 * n + 1) n ∣ 2 * n + 1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (2 * n + 1) n ∣ n := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (2 * n + 1) n ∣ 2 * n := Dvd.dvd.mul_left h2 2
  have h4 : Nat.gcd (2 * n + 1) n ∣ 1 := (Nat.dvd_add_right h3).mp h1
  exact Nat.dvd_one.mp h4

theorem prime_dvd_of_dvd_sq (p a : ℕ) (hp : Nat.Prime p) (h : p ∣ a ^ 2) : p ∣ a := by
  exact hp.dvd_of_dvd_pow h

theorem prime_gt_three_mod_six (p : ℕ) (hp : Nat.Prime p) (h : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : p % 2 ≠ 0 := by
    intro h0
    have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 2 hd with h1 | h1 <;> omega
  have h3 : p % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 3 hd with h1 | h1 <;> omega
  omega

theorem exists_nat_chinese_remainder (a b m n : ℕ) (h : Nat.Coprime m n) : ∃ x : ℕ, x ≡ a [MOD m] ∧ x ≡ b [MOD n] := by
  exact ⟨(Nat.chineseRemainder h a b).1, (Nat.chineseRemainder h a b).2⟩

theorem two_dvd_mul_succ (n : ℕ) : 2 ∣ n * (n + 1) := by
  exact even_iff_two_dvd.mp (Nat.even_mul_succ_self n)

theorem six_dvd_three_consecutive_product (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  apply Nat.dvd_of_mod_eq_zero
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;>
    simp [Nat.mul_mod, Nat.add_mod, h]

theorem coprime_add_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a + b) (a * b) := by
  have h1 : Nat.Coprime (a + b) a := by
    first
      | simpa using h.symm
      | simpa [Nat.coprime_self_add_left] using h.symm
      | (show Nat.gcd (a + b) a = 1
         rw [Nat.gcd_comm]
         simpa [Nat.gcd_comm] using h)
  have h2 : Nat.Coprime (a + b) b := by
    first
      | simpa using h
      | simpa [Nat.coprime_add_self_left] using h
      | (show Nat.gcd (a + b) b = 1
         rw [Nat.gcd_comm]
         simpa [Nat.gcd_comm] using h)
  exact Nat.Coprime.mul_right h1 h2

theorem int_gcd_add_sub_dvd_two (a b : ℤ) (h : IsCoprime a b) : ((Int.gcd (a + b) (a - b) : ℕ) : ℤ) ∣ 2 := by
  obtain ⟨u, v, huv⟩ := h
  have h1 : ((Int.gcd (a + b) (a - b) : ℕ) : ℤ) ∣ a + b := Int.gcd_dvd_left ..
  have h2 : ((Int.gcd (a + b) (a - b) : ℕ) : ℤ) ∣ a - b := Int.gcd_dvd_right ..
  have h3 : (2:ℤ) = u * ((a + b) + (a - b)) + v * ((a + b) - (a - b)) := by
    linear_combination (-2) * huv
  have key : ((Int.gcd (a + b) (a - b) : ℕ) : ℤ) ∣ u * ((a + b) + (a - b)) + v * ((a + b) - (a - b)) :=
    dvd_add (dvd_mul_of_dvd_right (dvd_add h1 h2) _) (dvd_mul_of_dvd_right (dvd_sub h1 h2) _)
  rwa [← h3] at key

theorem prime_of_two_pow_sub_one_prime (n : ℕ) (h : Nat.Prime (2 ^ n - 1)) : Nat.Prime n := by
  have hn : n ≠ 1 := by
    rintro rfl
    norm_num at h
  first
    | exact (Nat.prime_of_pow_sub_one_prime hn h).2
    | exact (Nat.prime_of_pow_sub_one_prime h hn).2

theorem sq_add_sq_emod_four_ne_three (a b : ℤ) : (a ^ 2 + b ^ 2) % 4 ≠ 3 := by
  have h1 : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have h2 : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  have key : (a^2+b^2) % 4 = (((a%4)*(a%4))%4 + ((b%4)*(b%4))%4) % 4 := by
    rw [pow_two, pow_two, Int.add_emod, Int.mul_emod a a, Int.mul_emod b b]
  rw [key]
  rcases h1 with h | h | h | h <;> rcases h2 with g | g | g | g <;> rw [h, g] <;> norm_num

theorem no_sq_modEq_two_mod_three : ¬ ∃ x : ℤ, x ^ 2 ≡ 2 [ZMOD 3] := by
  rintro ⟨x, hx⟩
  unfold Int.ModEq at hx
  have h : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have e : x ^ 2 % 3 = ((x % 3) * (x % 3)) % 3 := by
    rw [pow_two, Int.mul_emod]
  rw [e] at hx
  rcases h with h | h | h <;> rw [h] at hx <;> norm_num at hx

theorem dvd_133_eleven_twelve (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    have h1 : (11:ℕ)^(n+1+2) = 11 * 11^(n+2) := by ring
    have h2 : (12:ℕ)^(2*(n+1)+1) = 144 * 12^(2*n+1) := by ring
    rw [h1, h2]
    exact ⟨11*k + 12^(2*n+1), by linarith⟩

theorem twin_prime_six_dvd_succ (p : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime (p + 2)) (h : 3 < p) : 6 ∣ p + 1 := by
  have h2 : p % 2 ≠ 0 := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (Nat.dvd_of_mod_eq_zero hd)
    omega
  have h3 : p % 3 ≠ 0 := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero hd)
    omega
  have h3' : (p + 2) % 3 ≠ 0 := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 (Nat.dvd_of_mod_eq_zero hd)
    omega
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 6 ∧ p = 6 * k + r :=
    ⟨p / 6, p % 6, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod p 6).symm⟩
  interval_cases r <;> omega

theorem prime_triple_eq_three (p : ℕ) (h1 : Nat.Prime p) (h2 : Nat.Prime (p + 2)) (h3 : Nat.Prime (p + 4)) : p = 3 := by
  have h : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h with h | h | h
  · have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h1).mp hd
    omega
  · have hd : 3 ∣ p + 2 := Nat.dvd_of_mod_eq_zero (by omega)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h2).mp hd
    have hp : p = 1 := by omega
    subst hp
    exact absurd h1 Nat.not_prime_one
  · have hd : 3 ∣ p + 4 := Nat.dvd_of_mod_eq_zero (by omega)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h3).mp hd
    omega

theorem exists_prime_gt_dvd_factorial_add_one (n : ℕ) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ∣ Nat.factorial n + 1 := by
  have hne : Nat.factorial n + 1 ≠ 1 := by
    have := Nat.factorial_pos n
    omega
  have hp : (Nat.factorial n + 1).minFac.Prime := Nat.minFac_prime hne
  refine ⟨(Nat.factorial n + 1).minFac, hp, ?_, Nat.minFac_dvd _⟩
  by_contra hlt
  push_neg at hlt
  have h1 : (Nat.factorial n + 1).minFac ∣ Nat.factorial n :=
    Nat.dvd_factorial hp.pos hlt
  have h2 := Nat.minFac_dvd (Nat.factorial n + 1)
  have h3 : (Nat.factorial n + 1).minFac ∣ 1 := (Nat.dvd_add_right h1).mp h2
  have h4 := Nat.le_of_dvd one_pos h3
  have h5 := hp.one_lt
  omega

theorem lcm_eq_mul_of_coprime_nat (a b : ℕ) (h : Nat.Coprime a b) : Nat.lcm a b = a * b := by
  first
  | exact Nat.Coprime.lcm_eq_mul h
  | (have h2 := Nat.gcd_mul_lcm a b
     rw [Nat.Coprime.gcd_eq_one h] at h2
     simpa using h2)

theorem fermat_little_int_modEq (p : ℕ) (hp : Nat.Prime p) (a : ℤ) : a ^ p ≡ a [ZMOD (p : ℤ)] := by
  haveI := Fact.mk hp
  have h : ((a ^ p : ℤ) : ZMod p) = ((a : ℤ) : ZMod p) := by
    push_cast
    exact ZMod.pow_card _
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mp h

theorem three_dvd_sq_add_sq (a b : ℤ) (h : (3 : ℤ) ∣ a ^ 2 + b ^ 2) : (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b := by
  have h1 : (a^2 + b^2) % 3 = 0 := Int.emod_eq_zero_of_dvd h
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rw [Int.add_emod, pow_two, pow_two, Int.mul_emod a a, Int.mul_emod b b] at h1
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> simp [ha, hb] at h1 <;> omega

theorem gcd_add_self_right_nat (a b : ℕ) : Nat.gcd (a + b) b = Nat.gcd a b := by
  first
  | exact Nat.gcd_add_self_left a b
  | simp
  | (rw [Nat.gcd_comm, add_comm, Nat.gcd_comm]; simp)

theorem prime_dvd_choose_self_of_pos_lt (p k : ℕ) (hp : Nat.Prime p) (h0 : 0 < k) (hk : k < p) : p ∣ Nat.choose p k := by
  first
  | exact Nat.Prime.dvd_choose_self hp (by omega) hk
  | (have h := Nat.choose_mul_factorial_mul_factorial hk.le
     have hd : p ∣ Nat.choose p k * Nat.factorial k * Nat.factorial (p - k) := by
       rw [h]
       exact (Nat.Prime.dvd_factorial hp).2 le_rfl
     rcases (Nat.Prime.dvd_mul hp).1 hd with h1 | h1
     · rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
       · exact h2
       · have := (Nat.Prime.dvd_factorial hp).1 h2
         omega
     · have := (Nat.Prime.dvd_factorial hp).1 h1
       omega)

theorem euler_theorem_modEq_nat (a n : ℕ) (h : Nat.Coprime a n) : a ^ Nat.totient n ≡ 1 [MOD n] := by
  exact Nat.ModEq.pow_totient h

theorem prime_dvd_two_pow_sub_two (p : ℕ) (hp : Nat.Prime p) : (p : ℤ) ∣ 2 ^ p - 2 := by
  haveI := Fact.mk hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card, sub_self]

theorem card_divisors_prime_pow_eq (p k : ℕ) (hp : Nat.Prime p) : (Nat.divisors (p ^ k)).card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

theorem exists_prime_gt_modEq_one_nat (n k : ℕ) (hk : k ≠ 0) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≡ 1 [MOD k] := by
  exact Nat.exists_prime_gt_modEq_one n hk

theorem card_divisors_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) : (Nat.divisors (p * q)).card = 4 := by
  have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  rw [Nat.Coprime.card_divisors_mul hc]
  rw [Nat.Prime.divisors hp, Nat.Prime.divisors hq]
  rw [Finset.card_pair hp.one_lt.ne, Finset.card_pair hq.one_lt.ne]

theorem gcd_self_add_mul_self_nat (a b k : ℕ) : Nat.gcd a (b + k * a) = Nat.gcd a b := by
  first
  | exact Nat.gcd_add_mul_self a b k
  | simp
  | (rw [Nat.gcd_comm, Nat.gcd_comm a b]; simp)

theorem coprime_factorial_add_one_of_le (n k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ n) : Nat.Coprime (Nat.factorial n + 1) k := by
  have hk : k ∣ Nat.factorial n := Nat.dvd_factorial (by omega) h2
  have g1 : Nat.gcd (Nat.factorial n + 1) k ∣ Nat.factorial n + 1 := Nat.gcd_dvd_left _ _
  have g2 : Nat.gcd (Nat.factorial n + 1) k ∣ k := Nat.gcd_dvd_right _ _
  have g3 : Nat.gcd (Nat.factorial n + 1) k ∣ Nat.factorial n := dvd_trans g2 hk
  have g4 : Nat.gcd (Nat.factorial n + 1) k ∣ 1 := (Nat.dvd_add_right g3).mp g1
  exact Nat.dvd_one.mp g4

theorem wilson_factorial_zmod (p : ℕ) [Fact (Nat.Prime p)] : ((Nat.factorial (p - 1) : ℕ) : ZMod p) = -1 := by
  exact ZMod.wilsons_lemma p

theorem linear_congruence_solvable_of_coprime (a n : ℕ) (h : Nat.Coprime a n) (b : ℕ) : ∃ x : ℕ, a * x ≡ b [MOD n] := by
  by_cases hn : n = 0
  · subst hn
    have : a = 1 := by simpa using h
    subst this
    exact ⟨b, by simp [Nat.ModEq]⟩
  · haveI : NeZero n := ⟨hn⟩
    refine ⟨(((ZMod.unitOfCoprime a h)⁻¹ : (ZMod n)ˣ) * (b : ZMod n)).val, ?_⟩
    apply (ZMod.natCast_eq_natCast_iff _ _ _).1
    have hu : (a : ZMod n) * (((ZMod.unitOfCoprime a h)⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := by
      exact Units.mul_inv (ZMod.unitOfCoprime a h)
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc, hu, one_mul]

theorem exists_int_linear_combination_iff_gcd_dvd (a b c : ℤ) : (∃ x y : ℤ, a * x + b * y = c) ↔ (Int.gcd a b : ℤ) ∣ c := by
  constructor
  · rintro ⟨x, y, h⟩
    rw [← h]
    have ha : (Int.gcd a b : ℤ) ∣ a := Int.gcd_dvd_left ..
    have hb : (Int.gcd a b : ℤ) ∣ b := Int.gcd_dvd_right ..
    exact dvd_add (Dvd.dvd.mul_right ha x) (Dvd.dvd.mul_right hb y)
  · rintro ⟨k, hk⟩
    refine ⟨Int.gcdA a b * k, Int.gcdB a b * k, ?_⟩
    have h := Int.gcd_eq_gcd_ab a b
    rw [hk]
    linear_combination (-k) * h

theorem lcm_self_succ_nat (n : ℕ) : Nat.lcm n (n + 1) = n * (n + 1) := by
  have h : Nat.Coprime n (n + 1) := by
    first
      | exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n))
      | simp [Nat.Coprime]
      | exact (Nat.coprime_succ_self n).symm
  exact Nat.Coprime.lcm_eq_mul h

theorem int_eq_pm_sq_of_coprime_mul_eq_sq (a b c : ℤ) (h : IsCoprime a b) (heq : a * b = c ^ 2) : ∃ a0 : ℤ, a = a0 ^ 2 ∨ a = -a0 ^ 2 := by
  first
    | exact Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp h) heq
    | exact Int.sq_of_coprime h heq

theorem pythagorean_three_dvd_mul (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : (3 : ℤ) ∣ a * b := by
  have h' : (a ^ 2 + b ^ 2) % 3 = c ^ 2 % 3 := by rw [h]
  apply Int.dvd_of_emod_eq_zero
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  have hc : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rcases hc with hc | hc | hc <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, ha, hb, hc] at h' ⊢

theorem not_prime_pow_four_add_sq_add_one (n : ℕ) (h : 2 ≤ n) : ¬ Nat.Prime (n ^ 4 + n ^ 2 + 1) := by
  intro hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have key : (m+2)^4 + (m+2)^2 + 1 = (m^2+3*m+3) * (m^2+5*m+7) := by ring
  rw [key] at hp
  have hd : (m^2+3*m+3) ∣ (m^2+3*m+3) * (m^2+5*m+7) := Dvd.intro _ rfl
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1
  · nlinarith [Nat.zero_le (m^2), Nat.zero_le m]
  · have hpos : 0 < m^2+3*m+3 := by positivity
    have : m^2+5*m+7 = 1 := by
      have h2 : (m^2+3*m+3) * (m^2+5*m+7) = (m^2+3*m+3) * 1 := by
        rw [mul_one]; exact h1.symm
      exact Nat.eq_of_mul_eq_mul_left hpos h2
    nlinarith [Nat.zero_le (m^2), Nat.zero_le m]

theorem odd_pow_add_dvd_int (a b : ℤ) (n : ℕ) (h : Odd n) : a + b ∣ a ^ n + b ^ n := by
  exact Odd.add_dvd_pow_add_pow a b h

theorem exists_two_pow_of_pow_add_one_prime (a n : ℕ) (ha : 1 < a) (hn : n ≠ 0) (h : Nat.Prime (a ^ n + 1)) : ∃ m : ℕ, n = 2 ^ m := by
  first
  | exact Nat.pow_of_pow_add_prime ha hn h
  | (obtain ⟨k, m, hm, hnm⟩ := Nat.exists_eq_two_pow_mul_odd hn
     refine ⟨k, ?_⟩
     have hd : a^(2^k)+1 ∣ a^n+1 := by
       have := Odd.nat_add_dvd_pow_add_pow (a^(2^k)) 1 hm
       simpa [hnm, pow_mul] using this
     rcases (Nat.dvd_prime h).1 hd with h1 | h1
     · have : 1 < a^(2^k) := Nat.one_lt_pow (by positivity) ha
       omega
     · have h2 : a^(2^k) = a^n := by omega
       have := Nat.pow_right_injective ha h2
       exact this.symm)

theorem nat_sq_emod_ten_cases (n : ℕ) : n ^ 2 % 10 = 0 ∨ n ^ 2 % 10 = 1 ∨ n ^ 2 % 10 = 4 ∨ n ^ 2 % 10 = 5 ∨ n ^ 2 % 10 = 6 ∨ n ^ 2 % 10 = 9 := by
  have h : n % 10 < 10 := Nat.mod_lt _ (by norm_num)
  rw [Nat.pow_mod]
  generalize n % 10 = k at h ⊢
  interval_cases k <;> simp

theorem coprime_add_mul_self_of_coprime (a b k : ℕ) (h : Nat.Coprime a b) : Nat.Coprime a (b + k * a) := by
  first
    | exact (Nat.coprime_add_mul_right_right a b k).mpr h
    | exact Nat.Coprime.add_mul_right_right h k
    | simpa using h
    | (unfold Nat.Coprime at *; rw [Nat.gcd_add_mul_right_right]; exact h)

theorem prime_one_thousand_nine : Nat.Prime 1009 := by norm_num

theorem mersenne_eleven_not_prime : ¬ Nat.Prime (2 ^ 11 - 1) := by
  intro h
  have := Nat.Prime.eq_one_or_self_of_dvd h 23 ⟨89, by norm_num⟩
  norm_num at this

theorem int_cube_emod_seven_cases (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  have h : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rcases h with h | h | h | h | h | h | h <;> simp [pow_succ, Int.mul_emod, h]

theorem int_sq_emod_five_cases (n : ℤ) : n ^ 2 % 5 = 0 ∨ n ^ 2 % 5 = 1 ∨ n ^ 2 % 5 = 4 := by
  have h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rw [pow_two, Int.mul_emod]
  rcases h with h | h | h | h | h <;> rw [h] <;> norm_num

theorem seven_dvd_three_pow_add_two_pow (n : ℕ) : 7 ∣ 3 ^ (2 * n + 1) + 2 ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : 3 ^ (2 * (n + 1) + 1) + 2 ^ (n + 1 + 2)
        = 2 * (3 ^ (2 * n + 1) + 2 ^ (n + 2)) + 7 * 3 ^ (2 * n + 1) := by
      ring
    rw [h1]
    exact Dvd.dvd.add (dvd_mul_of_dvd_right ih 2) (dvd_mul_right 7 _)

theorem nine_dvd_four_pow_sub_three_mul_sub_one (n : ℕ) : (9 : ℤ) ∣ 4 ^ n - 3 * n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨4 * k + n, ?_⟩
    push_cast
    rw [pow_succ]
    linarith

theorem no_int_sq_eq_three_sq_add_two : ¬ ∃ x y : ℤ, x ^ 2 = 3 * y ^ 2 + 2 := by
  rintro ⟨x, y, h⟩
  have h1 : x^2 % 3 = 2 := by rw [h]; omega
  have : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases this with hx | hx | hx <;>
    simp [pow_two, Int.mul_emod, hx] at h1

theorem int_sum_two_cubes_emod_nine_ne_four (x y : ℤ) : (x ^ 3 + y ^ 3) % 9 ≠ 4 := by
  intro h
  have key : ∀ a b : ZMod 9, a^3 + b^3 ≠ 4 := by decide
  have h2 := ZMod.intCast_mod (x^3+y^3) 9
  rw [show ((9:ℕ):ℤ) = 9 from rfl, h] at h2
  push_cast at h2
  exact key (x : ZMod 9) (y : ZMod 9) h2.symm

theorem exists_sq_add_sq_mul_sq_add_sq (a b c d : ℤ) : ∃ x y : ℤ, (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = x ^ 2 + y ^ 2 := by
  exact ⟨a * c - b * d, a * d + b * c, by ring⟩

theorem nat_coprime_mul_eq_sq (a b c : ℕ) (h : Nat.Coprime a b) (heq : a * b = c ^ 2) : ∃ k : ℕ, a = k ^ 2 := by
  obtain ⟨d, hd⟩ := exists_eq_pow_of_mul_eq_pow (show IsUnit (gcd a b) from by
    rw [Nat.isUnit_iff]; exact h) heq
  exact ⟨d, hd⟩

theorem exists_nat_three_five_sum (n : ℕ) (h : 8 ≤ n) : ∃ a b : ℕ, 3 * a + 5 * b = n := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨1, 1, rfl⟩
  | succ n hn ih =>
    obtain ⟨a, b, hab⟩ := ih
    rcases b with _ | b
    · refine ⟨a - 3, 2, ?_⟩
      omega
    · refine ⟨a + 2, b, ?_⟩
      omega

theorem gcd_self_add_dvd_right_nat (n k : ℕ) : Nat.gcd n (n + k) ∣ k := by
  have h1 : Nat.gcd n (n + k) ∣ n := Nat.gcd_dvd_left n (n + k)
  have h2 : Nat.gcd n (n + k) ∣ n + k := Nat.gcd_dvd_right n (n + k)
  first
    | exact (Nat.dvd_add_right h1).mp h2
    | exact (Nat.dvd_add_iff_right h1).mpr h2
    | simpa using Nat.dvd_sub' h2 h1

theorem coprime_mul_add_one_left_nat (a b : ℕ) : Nat.Coprime (a * b + 1) a := by
  have h1 : Nat.gcd (a * b + 1) a ∣ a * b + 1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (a * b + 1) a ∣ a * b :=
    Dvd.dvd.mul_right (Nat.gcd_dvd_right _ _) b
  have h3 : Nat.gcd (a * b + 1) a ∣ 1 := (Nat.dvd_add_right h2).mp h1
  exact Nat.dvd_one.mp h3

theorem prime_succ_prime_eq_two (p : ℕ) (hp : Nat.Prime p) (h : Nat.Prime (p + 1)) : p = 2 := by
  rcases hp.eq_two_or_odd with h2 | h1
  · exact h2
  · rcases h.eq_two_or_odd with h3 | h4
    · have : p = 1 := by omega
      subst this
      exact absurd hp Nat.not_prime_one
    · omega

theorem sum_divisors_prime_eq_succ (p : ℕ) (hp : Nat.Prime p) : ∑ d ∈ Nat.divisors p, d = p + 1 := by
  rw [Nat.Prime.divisors hp, Finset.sum_pair hp.one_lt.ne]
  exact add_comm _ _

theorem sum_divisors_two_pow_eq (n : ℕ) : ∑ d ∈ Nat.divisors (2 ^ n), d = 2 ^ (n + 1) - 1 := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, 2^i + 1 = 2^n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
  show ∑ i ∈ Finset.range (n+1), 2^i = 2 ^ (n + 1) - 1
  have := h (n+1)
  omega

theorem primeFactors_threeSixty : Nat.primeFactors 360 = {2, 3, 5} := by
  have h2 : Nat.primeFactors (2^3) = {2} := by
    rw [Nat.primeFactors_pow _ (by norm_num)]
    exact Nat.Prime.primeFactors Nat.prime_two
  have h3 : Nat.primeFactors (3^2) = {3} := by
    rw [Nat.primeFactors_pow _ (by norm_num)]
    exact Nat.Prime.primeFactors Nat.prime_three
  have h5 : Nat.primeFactors 5 = {5} := Nat.Prime.primeFactors Nat.prime_five
  have h : Nat.primeFactors (2^3*3^2*5) = {2,3,5} := by
    rw [Nat.primeFactors_mul (by norm_num : (2^3*3^2 : ℕ) ≠ 0) (by norm_num : (5:ℕ) ≠ 0),
      Nat.primeFactors_mul (by norm_num : (2^3 : ℕ) ≠ 0) (by norm_num : (3^2 : ℕ) ≠ 0),
      h2, h3, h5]
    decide
  have e : (360:ℕ) = 2^3*3^2*5 := by norm_num
  rw [e]
  exact h

theorem two_pow_sub_one_odd (n : ℕ) (h : 0 < n) : Odd (2 ^ n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  refine ⟨2 ^ k - 1, ?_⟩
  rw [pow_succ]
  omega

theorem zmod_prime_exists_inverse (p : ℕ) [Fact (Nat.Prime p)] (a : ZMod p) (ha : a ≠ 0) : ∃ b : ZMod p, a * b = 1 := by
  exact ⟨a⁻¹, mul_inv_cancel₀ ha⟩

theorem prime_dvd_prime_pow_eq (p q k : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ∣ q ^ k) : p = q := by
  exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)

theorem lcm_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) : Nat.lcm p q = p * q := by
  exact Nat.Coprime.lcm_eq_mul ((Nat.coprime_primes hp hq).mpr hne)

theorem totient_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) : Nat.totient (p * q) = (p - 1) * (q - 1) := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hne), Nat.totient_prime hp, Nat.totient_prime hq]

theorem sum_divisors_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) : ∑ d ∈ Nat.divisors (p * q), d = (p + 1) * (q + 1) := by
  have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  have h := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc
  rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply] at h
  have hp' : ∑ d ∈ Nat.divisors p, d = p + 1 := by
    rw [Nat.Prime.divisors hp, Finset.sum_pair hp.one_lt.ne]
    ring
  have hq' : ∑ d ∈ Nat.divisors q, d = q + 1 := by
    rw [Nat.Prime.divisors hq, Finset.sum_pair hq.one_lt.ne]
    ring
  rw [h, hp', hq']

theorem crt_unique_mod_105 (x : ℕ) (h3 : x % 3 = 2) (h5 : x % 5 = 3) (h7 : x % 7 = 2) : x % 105 = 23 := by
  omega

theorem int_gcd_add_self_left (a b : ℤ) : Int.gcd (a + b) b = Int.gcd a b := by
  apply Nat.dvd_antisymm
  · have h1 : ((Int.gcd (a+b) b : ℕ) : ℤ) ∣ a + b := Int.gcd_dvd_left ..
    have h2 : ((Int.gcd (a+b) b : ℕ) : ℤ) ∣ b := Int.gcd_dvd_right ..
    have h3 : ((Int.gcd (a+b) b : ℕ) : ℤ) ∣ a := by
      have := dvd_sub h1 h2
      simpa using this
    exact Int.dvd_gcd h3 h2
  · have h1 : ((Int.gcd a b : ℕ) : ℤ) ∣ a := Int.gcd_dvd_left ..
    have h2 : ((Int.gcd a b : ℕ) : ℤ) ∣ b := Int.gcd_dvd_right ..
    exact Int.dvd_gcd (dvd_add h1 h2) h2

theorem factorial_ten_mod_eleven : Nat.factorial 10 % 11 = 10 := by
  norm_num [Nat.factorial]

theorem divisors_thirty : Nat.divisors 30 = {1, 2, 3, 5, 6, 10, 15, 30} := by
  first
  | decide
  | rfl
  | (ext x; simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
     constructor
     · rintro ⟨h, -⟩
       have hx : x ≤ 30 := Nat.le_of_dvd (by norm_num) h
       interval_cases x <;> simp_all
     · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num)

theorem nat_cast_pred_zmod_eq_neg_one (p : ℕ) (hp : 0 < p) : ((p - 1 : ℕ) : ZMod p) = -1 := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  apply eq_neg_of_add_eq_zero_left
  have h := ZMod.natCast_self (n + 1)
  push_cast at h
  exact h

theorem minFac_ninety_one : Nat.minFac 91 = 7 := by
  first
  | norm_num
  | decide
  | rfl

theorem two_dvd_choose_two_mul_add_two (n : ℕ) : 2 ∣ Nat.choose (2 * n + 2) (n + 1) := by
  have h : Nat.choose (2*n+2) (n+1) = Nat.choose (2*n+1) n + Nat.choose (2*n+1) (n+1) :=
    Nat.choose_succ_succ (2*n+1) n
  rw [h, Nat.choose_symm_half]
  exact ⟨Nat.choose (2*n+1) n, by ring⟩

theorem prime_sq_mod_eight (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : p ^ 2 % 8 = 1 := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | h2
    · exact absurd h2 h
    · exact h2
  have h8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rw [Nat.pow_mod]
  rcases h8 with h | h | h | h <;> simp [h]

theorem coprime_mul_succ_two_mul_add_one (n : ℕ) : Nat.Coprime (n * (n + 1)) (2 * n + 1) := by
  rw [Nat.coprime_mul_iff_left]
  refine ⟨?_, ?_⟩
  · show Nat.gcd n (2 * n + 1) = 1
    have h1 : Nat.gcd n (2 * n + 1) ∣ n := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd n (2 * n + 1) ∣ 2 * n + 1 := Nat.gcd_dvd_right _ _
    have h3 : Nat.gcd n (2 * n + 1) ∣ 2 * n := Dvd.dvd.mul_left h1 2
    have h4 : Nat.gcd n (2 * n + 1) ∣ 1 := (Nat.dvd_add_right h3).mp h2
    exact Nat.dvd_one.mp h4
  · show Nat.gcd (n + 1) (2 * n + 1) = 1
    have h1 : Nat.gcd (n + 1) (2 * n + 1) ∣ n + 1 := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (n + 1) (2 * n + 1) ∣ 2 * n + 1 := Nat.gcd_dvd_right _ _
    have h3 : Nat.gcd (n + 1) (2 * n + 1) ∣ 2 * (n + 1) := Dvd.dvd.mul_left h1 2
    have h5 : 2 * (n + 1) = (2 * n + 1) + 1 := by ring
    rw [h5] at h3
    have h4 : Nat.gcd (n + 1) (2 * n + 1) ∣ 1 := (Nat.dvd_add_right h2).mp h3
    exact Nat.dvd_one.mp h4

theorem six_dvd_cube_add_five_mul (n : ℤ) : (6 : ℤ) ∣ n ^ 3 + 5 * n := by
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  apply Int.dvd_of_emod_eq_zero
  rcases h with h | h | h | h | h | h <;> simp [pow_succ, Int.add_emod, Int.mul_emod, h]

theorem not_prime_sq_sub_one (n : ℕ) (h : 3 ≤ n) : ¬ Nat.Prime (n ^ 2 - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h2 : (m+3)^2 - 1 = (m+2)*(m+4) := by
    apply Nat.sub_eq_of_eq_add
    ring
  rw [h2, Nat.prime_mul_iff]
  rintro (⟨_, h⟩ | ⟨_, h⟩) <;> omega

theorem prime_sq_sub_sq_eq_succ (a b : ℕ) (h : Nat.Prime (a ^ 2 - b ^ 2)) : a = b + 1 := by
  have hba : b ≤ a := by
    by_contra hc
    have h1 : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : a ^ 2 - b ^ 2 = 0 := Nat.sub_eq_zero_of_le h1
    rw [h2] at h
    exact Nat.not_prime_zero h
  obtain ⟨d, rfl⟩ : ∃ d, a = b + d := ⟨a - b, by omega⟩
  have e : (b + d) ^ 2 = b ^ 2 + d * (2 * b + d) := by ring
  rw [e, Nat.add_sub_cancel_left] at h
  rcases Nat.prime_mul_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := h1.two_le
    omega
  · omega

theorem not_prime_four_pow_sub_one (n : ℕ) (h : 2 ≤ n) : ¬ Nat.Prime (4 ^ n - 1) := by
  intro hp
  have h4 : 4^n = 2^n*2^n := by
    rw [← mul_pow]
    norm_num
  have ha : 4 ≤ 2^n := by
    calc 4 = 2^2 := by norm_num
      _ ≤ 2^n := Nat.pow_le_pow_right (by norm_num) h
  obtain ⟨b, hb⟩ : ∃ b, 2^n = b+1 := ⟨2^n-1, by omega⟩
  have h5 : 4^n = (b+1)*(b+1) := by rw [h4, hb]
  have h6 : 4^n - 1 = b*(b+2) := by
    have h7 : (b+1)*(b+1) = b*(b+2)+1 := by ring
    rw [h5]
    exact Nat.sub_eq_of_eq_add h7
  rw [h6] at hp
  rcases Nat.prime_mul_iff.mp hp with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

theorem gcd_three_mul_add_two_five_mul_add_three (n : ℕ) : Nat.gcd (3 * n + 2) (5 * n + 3) = 1 := by
  have h1 : Nat.gcd (3 * n + 2) (5 * n + 3) ∣ 3 * n + 2 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (3 * n + 2) (5 * n + 3) ∣ 5 * n + 3 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (3 * n + 2) (5 * n + 3) ∣ 5 * (3 * n + 2) := Dvd.dvd.mul_left h1 5
  have h4 : Nat.gcd (3 * n + 2) (5 * n + 3) ∣ 3 * (5 * n + 3) := Dvd.dvd.mul_left h2 3
  have h5 : 5 * (3 * n + 2) = 3 * (5 * n + 3) + 1 := by ring
  rw [h5] at h3
  have h6 : Nat.gcd (3 * n + 2) (5 * n + 3) ∣ 1 := (Nat.dvd_add_right h4).mp h3
  exact Nat.dvd_one.mp h6

theorem no_nat_five_seven_twentythree : ¬ ∃ a b : ℕ, 5 * a + 7 * b = 23 := by
  rintro ⟨a, b, h⟩
  have ha : a ≤ 4 := by omega
  interval_cases a <;> omega

theorem int_sq_emod_seven_cases (n : ℤ) : n ^ 2 % 7 = 0 ∨ n ^ 2 % 7 = 1 ∨ n ^ 2 % 7 = 2 ∨ n ^ 2 % 7 = 4 := by
  have h : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rw [pow_two, Int.mul_emod n n 7]
  rcases h with h | h | h | h | h | h | h <;> rw [h] <;> norm_num

theorem odd_int_sq_emod_sixteen (n : ℤ) (h : Odd n) : n ^ 2 % 16 = 1 ∨ n ^ 2 % 16 = 9 := by
  obtain ⟨k, hk⟩ := h
  have h16 : n % 16 = 0 ∨ n % 16 = 1 ∨ n % 16 = 2 ∨ n % 16 = 3 ∨ n % 16 = 4 ∨ n % 16 = 5 ∨ n % 16 = 6 ∨ n % 16 = 7 ∨ n % 16 = 8 ∨ n % 16 = 9 ∨ n % 16 = 10 ∨ n % 16 = 11 ∨ n % 16 = 12 ∨ n % 16 = 13 ∨ n % 16 = 14 ∨ n % 16 = 15 := by omega
  rcases h16 with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    first
    | (exfalso; omega)
    | simp [pow_two, Int.mul_emod, h]

theorem six_dvd_mul_succ_two_mul_add_one (n : ℕ) : 6 ∣ n * (n + 1) * (2 * n + 1) := by
  apply Nat.dvd_of_mod_eq_zero
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem five_dvd_fifth_power_sub_self (n : ℤ) : (5 : ℤ) ∣ n ^ 5 - n := by
  have h : ((n ^ 5 - n : ℤ) : ZMod 5) = 0 := by
    push_cast
    generalize (n : ZMod 5) = x
    revert x
    decide
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 5 - n) 5).mp h
  exact_mod_cast this

theorem sum_properDivisors_prime_eq_one (p : ℕ) (hp : Nat.Prime p) : ∑ d ∈ Nat.properDivisors p, d = 1 := by
  rw [Nat.Prime.properDivisors hp]
  simp

theorem sum_divisors_twentyeight : ∑ d ∈ Nat.divisors 28, d = 56 := by
  first
  | decide
  | rfl

theorem card_divisors_hundred : (Nat.divisors 100).card = 9 := by
  first
  | rfl
  | decide
  | (simp [Nat.divisors]; decide)

theorem perfect_six : Nat.Perfect 6 := by
  show (∑ i ∈ Nat.properDivisors 6, i = 6) ∧ 0 < 6
  refine ⟨?_, by norm_num⟩
  first
    | decide
    | rfl
    | simp [Nat.properDivisors]

theorem zmod_exists_sq_neg_one_iff (p : ℕ) [Fact (Nat.Prime p)] : (∃ x : ZMod p, x ^ 2 = -1) ↔ p % 4 ≠ 3 := by
  have h := ZMod.exists_sq_eq_neg_one_iff (p := p)
  rw [← h]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, by rw [← hx]; ring⟩
  · rintro ⟨r, hr⟩
    exact ⟨r, by rw [hr]; ring⟩

theorem int_modEq_two_of_seven_mul_modEq_three (x : ℤ) (h : 7 * x ≡ 3 [ZMOD 11]) : x ≡ 2 [ZMOD 11] := by
  unfold Int.ModEq at *
  omega

theorem no_int_cube_modEq_three_mod_seven : ¬ ∃ x : ℤ, x ^ 3 ≡ 3 [ZMOD 7] := by
  rintro ⟨x, h⟩
  unfold Int.ModEq at h
  have h1 : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
  rcases h1 with h1|h1|h1|h1|h1|h1|h1 <;>
    simp [pow_succ, Int.mul_emod, h1] at h

theorem zmod_pow_eq_pow_mod_pred (p : ℕ) [Fact (Nat.Prime p)] (x : ZMod p) (hx : x ≠ 0) (n : ℕ) : x ^ n = x ^ (n % (p - 1)) := by
  have h := ZMod.pow_card_sub_one_eq_one hx
  calc x ^ n = x ^ ((p - 1) * (n / (p - 1)) + n % (p - 1)) := by
        rw [Nat.div_add_mod n (p - 1)]
    _ = x ^ (n % (p - 1)) := by
        rw [pow_add, pow_mul, h, one_pow, one_mul]

theorem exists_prime_gt_lt_two_mul (n : ℕ) (h : 2 ≤ n) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p < 2 * n := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  refine ⟨p, hp, h1, lt_of_le_of_ne h2 ?_⟩
  intro heq
  have := hp.eq_one_or_self_of_dvd 2 ⟨n, heq⟩
  omega

theorem exists_nat_four_seven_sum (n : ℕ) (h : 18 ≤ n) : ∃ a b : ℕ, 4 * a + 7 * b = n := by
  have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h4 with h1 | h1 | h1 | h1
  · exact ⟨n / 4, 0, by omega⟩
  · exact ⟨(n - 21) / 4, 3, by omega⟩
  · exact ⟨(n - 14) / 4, 2, by omega⟩
  · exact ⟨(n - 7) / 4, 1, by omega⟩

theorem wilson_factorial_pred_pred_zmod (p : ℕ) [Fact (Nat.Prime p)] : ((Nat.factorial (p - 2) : ℕ) : ZMod p) = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 2 :=
    ⟨p - 2, by have := (Fact.out : Nat.Prime p).two_le; omega⟩
  have h : (((n + 2 - 1).factorial : ℕ) : ZMod (n + 2)) = -1 := ZMod.wilsons_lemma (n + 2)
  have e : n + 2 - 1 = n + 1 := by omega
  rw [e, Nat.factorial_succ] at h
  push_cast at h
  have h3 : ((n : ZMod (n + 2)) + 1) = -1 := by
    have : ((n + 2 : ℕ) : ZMod (n + 2)) = 0 := ZMod.natCast_self _
    push_cast at this
    linear_combination this
  have e2 : n + 2 - 2 = n := by omega
  rw [e2]
  linear_combination (-1) * h + ((n.factorial : ℕ) : ZMod (n + 2)) * h3

theorem sum_divisors_mul_of_coprime (m n : ℕ) (h : Nat.Coprime m n) : ∑ d ∈ Nat.divisors (m * n), d = (∑ d ∈ Nat.divisors m, d) * ∑ d ∈ Nat.divisors n, d := by
  have h1 := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

theorem sum_totient_divisors_twelve : ∑ d ∈ Nat.divisors 12, Nat.totient d = 12 := by
  first
    | exact Nat.sum_totient 12
    | decide
    | rfl

theorem no_rat_sq_eq_prime (p : ℕ) (hp : Nat.Prime p) : ¬ ∃ q : ℚ, q ^ 2 = (p : ℚ) := by
  rintro ⟨q, hq⟩
  have h := hp.irrational_sqrt
  apply h
  refine ⟨|q|, ?_⟩
  have h2 : (p : ℝ) = (q : ℝ) ^ 2 := by exact_mod_cast hq.symm
  rw [h2, Real.sqrt_sq_eq_abs]
  simp [Rat.cast_abs]

theorem lcm_12_18 : Nat.lcm 12 18 = 36 := by
  decide

theorem prime_7919 : Nat.Prime 7919 := by
  norm_num

theorem two_pow_2025_modEq_one_seven : 2 ^ 2025 ≡ 1 [MOD 7] := by
  have h : 2 ^ 3 ≡ 1 [MOD 7] := by
    unfold Nat.ModEq
    norm_num
  have h2 := h.pow 675
  have e : (2:ℕ) ^ 2025 = (2 ^ 3) ^ 675 := by
    rw [← pow_mul]
  rw [e]
  simpa using h2

theorem coprime_odd_two_pow (n k : ℕ) (h : Odd n) : Nat.Coprime n (2 ^ k) := by
  have h2 : Nat.Coprime n 2 := by
    first
      | exact (Nat.coprime_two_right_iff_odd).mpr h
      | exact Nat.coprime_two_right_iff.mpr h
      | exact (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
          intro hd
          have := Nat.odd_iff.mp h
          omega)))
  exact Nat.Coprime.pow_right k h2

theorem prime_mod_ten_cases (p : ℕ) (hp : Nat.Prime p) : p = 2 ∨ p = 5 ∨ p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9 := by
  have h := Nat.mod_lt p (show 10 > 0 by norm_num)
  have h2 : p % 10 = 0 ∨ p % 10 = 2 ∨ p % 10 = 4 ∨ p % 10 = 6 ∨ p % 10 = 8 → p = 2 := by
    intro hh
    have h3 : 2 ∣ p := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h3
    omega
  have h5 : p % 10 = 5 → p = 5 := by
    intro hh
    have h3 : 5 ∣ p := by omega
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h3
    omega
  by_cases hA : (p % 10 = 0 ∨ p % 10 = 2 ∨ p % 10 = 4 ∨ p % 10 = 6 ∨ p % 10 = 8)
  · left
    exact h2 hA
  · by_cases hB : p % 10 = 5
    · right; left
      exact h5 hB
    · right; right
      omega

theorem prime_of_sum_properDivisors_eq_one (n : ℕ) (h : ∑ d ∈ Nat.properDivisors n, d = 1) : Nat.Prime n := by
  by_contra hp
  have hn : 2 ≤ n := by
    rcases n with _ | _ | n
    · simp at h
    · simp at h
    · omega
  have hmp : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
  have hdvd : Nat.minFac n ∣ n := Nat.minFac_dvd n
  have hlt : Nat.minFac n < n := by
    rcases lt_or_eq_of_le (Nat.le_of_dvd (by omega) hdvd) with h1 | h1
    · exact h1
    · exfalso
      apply hp
      rw [← h1]
      exact hmp
  have hsub : ({1, Nat.minFac n} : Finset ℕ) ⊆ n.properDivisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Nat.mem_properDivisors]
    rcases hx with rfl | rfl
    · exact ⟨one_dvd _, by omega⟩
    · exact ⟨hdvd, hlt⟩
  have hne : (1 : ℕ) ≠ Nat.minFac n := hmp.one_lt.ne
  have h2 : ∑ d ∈ ({1, Nat.minFac n} : Finset ℕ), d ≤ ∑ d ∈ n.properDivisors, d :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair hne] at h2
  have h3 := hmp.two_le
  omega

theorem two_dvd_mul_mul_add_int (a b : ℤ) : (2 : ℤ) ∣ a * b * (a + b) := by
  rcases Int.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk
    exact ⟨k * b * (k + k + b), by ring⟩
  · rcases Int.even_or_odd b with ⟨m, hm⟩ | ⟨m, hm⟩
    · subst hm
      exact ⟨a * m * (a + (m + m)), by ring⟩
    · subst hk
      subst hm
      exact ⟨(2*k+1)*(2*m+1)*(k+m+1), by ring⟩

theorem no_int_sq_eq_four_mul_add_three (k x : ℤ) : x ^ 2 ≠ 4 * k + 3 := by
  intro h
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' x
  · subst hm
    have e : (2*m)^2 = 4*(m*m) := by ring
    obtain ⟨t, ht⟩ : ∃ t, t = m*m := ⟨_, rfl⟩
    rw [e, ← ht] at h
    omega
  · subst hm
    have e : (2*m+1)^2 = 4*(m*m+m)+1 := by ring
    obtain ⟨t, ht⟩ : ∃ t, t = m*m := ⟨_, rfl⟩
    rw [e, ← ht] at h
    omega

theorem three_dvd_cube_sum_iff (a b c : ℤ) : (3 : ℤ) ∣ a ^ 3 + b ^ 3 + c ^ 3 ↔ (3 : ℤ) ∣ a + b + c := by
  have h : ∀ x : ℤ, (3:ℤ) ∣ x^3 - x := by
    intro x
    have : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rw [Int.dvd_iff_emod_eq_zero]
    rcases this with h|h|h <;> simp [pow_succ, Int.sub_emod, Int.mul_emod, h]
  have ha := h a
  have hb := h b
  have hc := h c
  generalize a^3 = A at ha ⊢
  generalize b^3 = B at hb ⊢
  generalize c^3 = C at hc ⊢
  omega

theorem not_prime_pow_of_two_le (a k : ℕ) (hk : 2 ≤ k) : ¬ Nat.Prime (a ^ k) := by
  intro hp
  have hd : a ∣ a ^ k := dvd_pow_self a (by omega : k ≠ 0)
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · subst h
    rw [one_pow] at hp
    exact Nat.not_prime_one hp
  · have h2 : 2 ≤ a ^ k := hp.two_le
    have ha : 2 ≤ a := by rw [← h] at h2; exact h2
    have h3 : a ^ 2 ≤ a ^ k := Nat.pow_le_pow_right (by omega) hk
    have h4 : a ^ 2 = a * a := by ring
    nlinarith

theorem prime_triple_ten_fourteen (p : ℕ) (h1 : Nat.Prime p) (h2 : Nat.Prime (p + 10)) (h3 : Nat.Prime (p + 14)) : p = 3 := by
  have h : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h with h | h | h
  · have hd : 3 ∣ p := by omega
    have := h1.eq_one_or_self_of_dvd 3 hd
    omega
  · have hd : 3 ∣ p + 14 := by omega
    have := h3.eq_one_or_self_of_dvd 3 hd
    omega
  · have hd : 3 ∣ p + 10 := by omega
    have := h2.eq_one_or_self_of_dvd 3 hd
    omega

theorem eleven_dvd_ten_pow_odd_add_one (n : ℕ) : (11 : ℤ) ∣ 10 ^ (2 * n + 1) + 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have e : (10:ℤ)^(2*(n+1)+1) + 1 = 100 * (10^(2*n+1) + 1) - 99 := by ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right ih 100) ⟨9, by norm_num⟩

theorem hundred_twenty_dvd_quintic_product (n : ℤ) : (120 : ℤ) ∣ n ^ 5 - 5 * n ^ 3 + 4 * n := by
  have h8 : (8:ℤ) ∣ n ^ 5 - 5 * n ^ 3 + 4 * n := by
    rw [Int.dvd_iff_emod_eq_zero]
    have : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
    rcases this with h|h|h|h|h|h|h|h <;>
      simp [pow_succ, Int.add_emod, Int.sub_emod, Int.mul_emod, h]
  have h3 : (3:ℤ) ∣ n ^ 5 - 5 * n ^ 3 + 4 * n := by
    rw [Int.dvd_iff_emod_eq_zero]
    have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases this with h|h|h <;>
      simp [pow_succ, Int.add_emod, Int.sub_emod, Int.mul_emod, h]
  have h5 : (5:ℤ) ∣ n ^ 5 - 5 * n ^ 3 + 4 * n := by
    rw [Int.dvd_iff_emod_eq_zero]
    have : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases this with h|h|h|h|h <;>
      simp [pow_succ, Int.add_emod, Int.sub_emod, Int.mul_emod, h]
  generalize n ^ 5 - 5 * n ^ 3 + 4 * n = E at *
  omega

theorem sum_properDivisors_two_pow (n : ℕ) : ∑ d ∈ Nat.properDivisors (2 ^ n), d = 2 ^ n - 1 := by
  have h1 : ∑ i ∈ (2 ^ n).divisors, i = ∑ i ∈ (2 ^ n).properDivisors, i + 2 ^ n :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have h2 : ∑ x ∈ (2 ^ n).divisors, x = ∑ x ∈ Finset.range (n + 1), 2 ^ x :=
    Nat.sum_divisors_prime_pow (f := fun x => x) Nat.prime_two
  have key : ∀ m : ℕ, ∑ x ∈ Finset.range m, 2 ^ x = 2 ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have := Nat.one_le_two_pow (n := k)
      omega
  have h3 := key (n + 1)
  have h4 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have h5 := Nat.one_le_two_pow (n := n)
  omega

theorem totient_two_pow_succ (n : ℕ) : Nat.totient (2 ^ (n + 1)) = 2 ^ n := by
  have h := Nat.totient_prime_pow_succ Nat.prime_two n
  rw [h]
  simp

theorem zmod_neg_one_ne_one_of_ne_two (p : ℕ) [Fact (Nat.Prime p)] (h : p ≠ 2) : (-1 : ZMod p) ≠ 1 := by
  haveI : Fact (2 < p) := ⟨lt_of_le_of_ne (Fact.out : Nat.Prime p).two_le (Ne.symm h)⟩
  exact ZMod.neg_one_ne_one

theorem orderOf_neg_one_zmod (p : ℕ) [Fact (Nat.Prime p)] (h : p ≠ 2) : orderOf (-1 : ZMod p) = 2 := by
  rw [orderOf_neg_one, ZMod.ringChar_zmod_n, if_neg h]

theorem int_sum_three_cubes_emod_nine_ne_four_five (x y z : ℤ) : (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 4 ∧ (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 5 := by
  have h : ∀ a : ℤ, a^3 % 9 = 0 ∨ a^3 % 9 = 1 ∨ a^3 % 9 = 8 := by
    intro a
    have h : a % 9 = 0 ∨ a % 9 = 1 ∨ a % 9 = 2 ∨ a % 9 = 3 ∨ a % 9 = 4 ∨ a % 9 = 5 ∨ a % 9 = 6 ∨ a % 9 = 7 ∨ a % 9 = 8 := by omega
    rcases h with h|h|h|h|h|h|h|h|h <;> simp [pow_succ, Int.mul_emod, h]
  have hx := h x
  have hy := h y
  have hz := h z
  generalize x^3 = a at hx ⊢
  generalize y^3 = b at hy ⊢
  generalize z^3 = c at hz ⊢
  rcases hx with h1|h1|h1 <;> rcases hy with h2|h2|h2 <;> rcases hz with h3|h3|h3 <;> omega

theorem not_prime_euler_polynomial_forty : ¬ Nat.Prime (40 ^ 2 + 40 + 41) := by
  first
    | norm_num
    | (intro h
       have h2 : (41:ℕ) ∣ 40 ^ 2 + 40 + 41 := by norm_num
       have := (Nat.prime_dvd_prime_iff_eq (by norm_num) h).mp h2
       norm_num at this)

theorem prime_two_pow_sixteen_add_one : Nat.Prime (2 ^ 16 + 1) := by
  norm_num

theorem not_prime_two_pow_twentythree_sub_one : ¬ Nat.Prime (2 ^ 23 - 1) := by
  intro h
  have h47 : 47 ∣ 2 ^ 23 - 1 := by norm_num
  have := h.eq_one_or_self_of_dvd 47 h47
  norm_num at this

theorem card_one_to_hundred_dvd_two_or_three : ((Finset.Icc 1 100).filter (fun k => 2 ∣ k ∨ 3 ∣ k)).card = 67 := by
  first
  | rfl
  | decide
  | (simp only [Finset.card, Finset.filter]; decide)

theorem euler_one_sum_multiples_three_five : ∑ k ∈ (Finset.range 1000).filter (fun k => 3 ∣ k ∨ 5 ∣ k), k = 233168 := by
  first
    | decide +kernel
    | rfl
    | decide

theorem exists_nat_prime_sum_two_squares (p : ℕ) (hp : Nat.Prime p) (h : p % 4 = 1) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := by
  haveI : Fact p.Prime := ⟨hp⟩
  exact Nat.Prime.sq_add_sq (by omega)

theorem prime_dvd_mul_prime_cases (p q r : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r) (h : p ∣ q * r) : p = q ∨ p = r := by
  rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h1
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq).mp h1)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp hr).mp h1)

theorem two_pow_mul_six_modEq_one_nine (n : ℕ) : 2 ^ (6 * n) ≡ 1 [MOD 9] := by
  have h : (2:ℕ)^6 ≡ 1 [MOD 9] := by norm_num [Nat.ModEq]
  have := h.pow n
  rw [one_pow] at this
  rw [pow_mul]
  exact this

end NumberTheory
