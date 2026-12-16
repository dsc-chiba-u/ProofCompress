import Mathlib

namespace NumberTheory

theorem two_dvd_mul_succ (n : ℕ) : 2 ∣ n * (n + 1) := by
  exact even_iff_two_dvd.mp (Nat.even_mul_succ_self n)

theorem six_dvd_cube_sub_self (n : ℤ) : 6 ∣ n ^ 3 - n := by
  rw [Int.dvd_iff_emod_eq_zero]
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;>
    simp [pow_succ, Int.sub_emod, Int.mul_emod, h]

theorem thirty_dvd_fifth_power_sub_self (n : ℤ) : 30 ∣ n ^ 5 - n := by
  have h2 : (n ^ 5 - n) % 2 = 0 := by
    have : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases this with h | h <;> simp [pow_succ, Int.sub_emod, Int.mul_emod, h]
  have h3 : (n ^ 5 - n) % 3 = 0 := by
    have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases this with h | h | h <;> simp [pow_succ, Int.sub_emod, Int.mul_emod, h]
  have h5 : (n ^ 5 - n) % 5 = 0 := by
    have : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases this with h | h | h | h | h <;> simp [pow_succ, Int.sub_emod, Int.mul_emod, h]
  generalize n ^ 5 - n = x at h2 h3 h5 ⊢
  omega

theorem sq_mod_four_zero_or_one (n : ℤ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rw [pow_two, Int.mul_emod]
  rcases h4 with h | h | h | h <;> simp [h]

theorem odd_sq_mod_eight (n : ℤ) (h : Odd n) : n ^ 2 % 8 = 1 := by
  obtain ⟨k, hk⟩ := h
  rcases Int.even_or_odd' k with ⟨m, hm | hm⟩
  · have h2 : n ^ 2 = 8 * (2 * m ^ 2 + m) + 1 := by
      subst hk
      subst hm
      ring
    omega
  · have h2 : n ^ 2 = 8 * (2 * m ^ 2 + 3 * m + 1) + 1 := by
      subst hk
      subst hm
      ring
    omega

theorem gcd_self_succ_eq_one (n : ℕ) : Nat.gcd n (n + 1) = 1 := by
  have h1 : Nat.gcd n (n + 1) ∣ n := Nat.gcd_dvd_left n (n + 1)
  have h2 : Nat.gcd n (n + 1) ∣ n + 1 := Nat.gcd_dvd_right n (n + 1)
  have h3 : Nat.gcd n (n + 1) ∣ 1 := (Nat.dvd_add_right h1).mp h2
  exact Nat.dvd_one.mp h3

theorem coprime_two_mul_add_one_succ (n : ℕ) : Nat.Coprime (2 * n + 1) (n + 1) := by
  show Nat.gcd (2*n+1) (n+1) = 1
  have h1 : Nat.gcd (2*n+1) (n+1) ∣ 2*n+1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (2*n+1) (n+1) ∣ n+1 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (2*n+1) (n+1) ∣ 2*(n+1) := Dvd.dvd.mul_left h2 2
  have h3' : Nat.gcd (2*n+1) (n+1) ∣ (2*n+1) + 1 := by
    have : 2*(n+1) = (2*n+1) + 1 := by omega
    rw [← this]
    exact h3
  have h4 : Nat.gcd (2*n+1) (n+1) ∣ 1 := by
    first
      | exact (Nat.dvd_add_right h1).mp h3'
      | exact (Nat.dvd_add_iff_right h1).mpr h3'
      | exact (Nat.dvd_add_right_iff_of_dvd h1).mp h3'
      | (have h6 := Nat.dvd_sub h3' h1
         simpa using h6)
      | (have h6 := Nat.dvd_sub (by omega) h3' h1
         simpa using h6)
  exact Nat.dvd_one.mp h4

theorem gcd_add_mul_eq_one_of_coprime (a b : ℕ) (h : Nat.gcd a b = 1) : Nat.gcd (a + b) (a * b) = 1 := by
  have h' : Nat.Coprime a b := h
  have h1 : Nat.Coprime (a + b) a := by
    first
      | exact Nat.coprime_self_add_left.mpr h'.symm
      | simpa [Nat.coprime_comm] using h'
  have h2 : Nat.Coprime (a + b) b := by
    first
      | exact Nat.coprime_add_self_left.mpr h'
      | simpa [Nat.coprime_comm] using h'
  exact Nat.Coprime.mul_right h1 h2

theorem int_gcd_add_right_self (a b : ℤ) : Int.gcd (a + b) b = Int.gcd a b := by
  first
  | exact Int.gcd_add_self_left a b
  | simp
  | (apply Nat.dvd_antisymm
     · rw [← Int.natCast_dvd_natCast]
       apply Int.dvd_gcd
       · have h1 := @Int.gcd_dvd_left (a + b) b
         have h2 := @Int.gcd_dvd_right (a + b) b
         have h3 := dvd_sub h1 h2
         simpa using h3
       · exact @Int.gcd_dvd_right (a + b) b
     · rw [← Int.natCast_dvd_natCast]
       apply Int.dvd_gcd
       · have h1 := @Int.gcd_dvd_left a b
         have h2 := @Int.gcd_dvd_right a b
         exact dvd_add h1 h2
       · exact @Int.gcd_dvd_right a b)

theorem gcd_dvd_lcm_nat (a b : ℕ) : Nat.gcd a b ∣ Nat.lcm a b := by
  exact dvd_trans (Nat.gcd_dvd_left a b) (Nat.dvd_lcm_left a b)

theorem prime_sq_mod_twelve (p : ℕ) (hp : p.Prime) (h : 3 < p) : p ^ 2 % 12 = 1 := by
  have h2 : p % 2 ≠ 0 := fun h0 => by
    have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have h3 : p % 3 ≠ 0 := fun h0 => by
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have h : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  rcases h with h | h | h | h <;> simp [Nat.pow_mod, h]

theorem prime_mod_six_one_or_five (p : ℕ) (hp : p.Prime) (h : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    omega
  have h3 : ¬ 3 ∣ p := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    omega
  omega

theorem lt_of_prime_dvd_factorial_add_one (p n : ℕ) (hp : p.Prime) (h : p ∣ Nat.factorial n + 1) : n < p := by
  by_contra hn
  push_neg at hn
  have h1 : p ∣ Nat.factorial n := Nat.dvd_factorial hp.pos hn
  have h2 : p ∣ 1 := (Nat.dvd_add_right h1).mp h
  exact hp.not_dvd_one h2

theorem fermat_little_int (p : ℕ) (hp : p.Prime) (a : ℤ) : a ^ p ≡ a [ZMOD p] := by
  haveI := Fact.mk hp
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  exact ZMod.pow_card _

theorem seven_dvd_eight_pow_sub_one (n : ℕ) : (7 : ℤ) ∣ 8 ^ n - 1 := by
  have h := sub_dvd_pow_sub_pow (8:ℤ) 1 n
  rw [one_pow] at h
  have e : (8:ℤ) - 1 = 7 := by norm_num
  rw [e] at h
  exact h

theorem four_pow_mod_three (n : ℕ) : 4 ^ n % 3 = 1 := by
  rw [Nat.pow_mod]
  norm_num

theorem three_dvd_cube_add_two_mul (n : ℤ) : 3 ∣ n ^ 3 + 2 * n := by
  apply Int.dvd_of_emod_eq_zero
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;>
    simp [h, pow_succ, Int.add_emod, Int.mul_emod]

theorem chinese_remainder_exists (a b m n : ℕ) (h : Nat.Coprime m n) : ∃ x : ℕ, x ≡ a [MOD m] ∧ x ≡ b [MOD n] := by
  exact ⟨(Nat.chineseRemainder h a b).1, (Nat.chineseRemainder h a b).2⟩

theorem exists_inverse_mod_of_coprime (a n : ℕ) (h : Nat.Coprime a n) : ∃ x : ℕ, a * x ≡ 1 [MOD n] := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : a = 1 := by simpa [Nat.Coprime] using h
    exact ⟨1, by subst h1; rfl⟩
  · haveI : NeZero n := ⟨hn.ne'⟩
    refine ⟨(((ZMod.unitOfCoprime a h)⁻¹ : (ZMod n)ˣ) : ZMod n).val, ?_⟩
    apply (ZMod.natCast_eq_natCast_iff _ _ _).1
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    have := (ZMod.unitOfCoprime a h).mul_inv
    simpa using this

theorem int_eq_or_eq_neg_of_dvd_dvd (a b : ℤ) (h1 : a ∣ b) (h2 : b ∣ a) : a = b ∨ a = -b := by
  first
  | exact Int.natAbs_eq_natAbs_iff.mp (Int.natAbs_eq_of_dvd_dvd h1 h2)
  | exact Int.natAbs_eq_natAbs_iff.mp (Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr h1) (Int.natAbs_dvd_natAbs.mpr h2))

theorem totient_two_mul_of_odd (n : ℕ) (h : Odd n) : Nat.totient (2 * n) = Nat.totient n := by
  have hc : Nat.Coprime 2 n := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    obtain ⟨k, hk⟩ := h
    omega
  have h2 : Nat.totient 2 = 1 := by
    rw [Nat.totient_prime Nat.prime_two]
  rw [Nat.totient_mul hc, h2, one_mul]

theorem card_divisors_prime_sq (p : ℕ) (hp : p.Prime) : (Nat.divisors (p ^ 2)).card = 3 := by
  rw [Nat.divisors_prime_pow hp 2]
  simp

theorem sum_divisors_prime_sq (p : ℕ) (hp : p.Prime) : ∑ d ∈ Nat.divisors (p ^ 2), d = 1 + p + p ^ 2 := by
  rw [Nat.sum_divisors_prime_pow hp]
  simp [Finset.sum_range_succ] <;> ring

theorem sum_two_squares_mod_four_ne_three (a b : ℤ) : (a ^ 2 + b ^ 2) % 4 ≠ 3 := by
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rcases ha with h1 | h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2 | h2 <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, h1, h2]

theorem sq_mod_three_zero_or_one (n : ℤ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;> rw [pow_two, Int.mul_emod, h] <;> norm_num

theorem cube_mod_nine_cases (n : ℤ) : n ^ 3 % 9 = 0 ∨ n ^ 3 % 9 = 1 ∨ n ^ 3 % 9 = 8 := by
  have h : n ^ 3 % 9 = (n % 9) ^ 3 % 9 := ((Int.mod_modEq n 9).pow 3).symm
  have h0 : 0 ≤ n % 9 := Int.emod_nonneg n (by norm_num)
  have h1 : n % 9 < 9 := Int.emod_lt_of_pos n (by norm_num)
  rw [h]
  generalize n % 9 = r at h0 h1 ⊢
  interval_cases r <;> norm_num

theorem six_dvd_three_consecutive (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  apply Nat.dvd_of_mod_eq_zero
  have h : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : n % 6 <;> simp [Nat.mul_mod, Nat.add_mod, hr]

theorem twentyfour_dvd_four_consecutive (n : ℕ) : 24 ∣ n * (n + 1) * (n + 2) * (n + 3) := by
  obtain ⟨r, hr, hn⟩ : ∃ r, r < 24 ∧ n ≡ r [MOD 24] :=
    ⟨n % 24, Nat.mod_lt _ (by norm_num), (Nat.mod_modEq n 24).symm⟩
  have h2 := ((hn.mul (hn.add_right 1)).mul (hn.add_right 2)).mul (hn.add_right 3)
  apply (Nat.modEq_zero_iff_dvd).1
  refine h2.trans ?_
  unfold Nat.ModEq
  interval_cases r <;> norm_num

theorem linear_diophantine_solvable_iff (a b c : ℤ) : (∃ x y : ℤ, a * x + b * y = c) ↔ (Int.gcd a b : ℤ) ∣ c := by
  constructor
  · rintro ⟨x, y, h⟩
    have h1 : (Int.gcd a b : ℤ) ∣ a := Int.gcd_dvd_left ..
    have h2 : (Int.gcd a b : ℤ) ∣ b := Int.gcd_dvd_right ..
    rw [← h]
    exact dvd_add (dvd_mul_of_dvd_left h1 x) (dvd_mul_of_dvd_left h2 y)
  · intro h
    obtain ⟨k, hk⟩ := h
    have e := Int.gcd_eq_gcd_ab a b
    refine ⟨Int.gcdA a b * k, Int.gcdB a b * k, ?_⟩
    linear_combination (-1 : ℤ) * hk - k * e

theorem eight_dvd_odd_sq_sub_one (n : ℤ) (h : Odd n) : 8 ∣ n ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := h
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · exact ⟨2*m^2+m, by ring⟩
  · exact ⟨2*m^2+3*m+1, by ring⟩

theorem sq_modeq_one_prime_cases (p : ℕ) (hp : p.Prime) (a : ℤ) (h : a ^ 2 ≡ 1 [ZMOD p]) : a ≡ 1 [ZMOD p] ∨ a ≡ -1 [ZMOD p] := by
  have hpi : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have h1 : (p:ℤ) ∣ a ^ 2 - 1 := (Int.modEq_iff_dvd.mp h.symm)
  have h2 : (p:ℤ) ∣ (a - 1) * (a + 1) := by
    have : (a - 1) * (a + 1) = a ^ 2 - 1 := by ring
    rw [this]; exact h1
  rcases hpi.dvd_or_dvd h2 with h3 | h3
  · left
    exact (Int.modEq_iff_dvd.mpr h3).symm
  · right
    have : (p:ℤ) ∣ a - (-1) := by simpa using h3
    exact (Int.modEq_iff_dvd.mpr this).symm

theorem prime_sq_sub_one_eq_two (n : ℕ) (hn : 1 < n) (h : Nat.Prime (n ^ 2 - 1)) : n = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 : (m + 2) ^ 2 - 1 = (m + 1) * (m + 3) := by
    have : (m + 2) ^ 2 = (m + 1) * (m + 3) + 1 := by ring
    omega
  rw [h1] at h
  rcases Nat.prime_mul_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
  · omega
  · omega

theorem sophie_germain_not_prime (n : ℕ) (hn : 1 < n) : ¬ Nat.Prime (n ^ 4 + 4) := by
  intro hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have h : (m+1)^4 + 4 = (m^2 + 4*m + 5) * (m^2 + 1) := by ring
  rw [h] at hp
  rcases Nat.prime_mul_iff.mp hp with ⟨_, h2⟩ | ⟨_, h2⟩
  · nlinarith
  · nlinarith [sq_nonneg m]

theorem sum_proper_divisors_28 : ∑ i ∈ Nat.properDivisors 28, i = 28 := by
  first
    | decide
    | rfl
    | simp [Nat.properDivisors, Finset.sum_filter, Finset.sum_range_succ]

theorem freshman_dream_int (p : ℕ) (hp : p.Prime) (a b : ℤ) : (a + b) ^ p ≡ a ^ p + b ^ p [ZMOD p] := by
  haveI := Fact.mk hp
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  first
    | exact add_pow_char _ _
    | exact add_pow_char (ZMod p) _ _
    | exact add_pow_char _ _ _

theorem exists_inverse_mod_prime (p : ℕ) (hp : p.Prime) (a : ℤ) (h : ¬ (p : ℤ) ∣ a) : ∃ b : ℤ, a * b ≡ 1 [ZMOD p] := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hc : IsCoprime (p : ℤ) a := (Irreducible.coprime_iff_not_dvd hp'.irreducible).mpr h
  obtain ⟨u, v, huv⟩ := hc
  refine ⟨v, ?_⟩
  rw [Int.modEq_iff_dvd]
  exact ⟨u, by linear_combination (-1 : ℤ) * huv⟩

theorem even_sq_add_sq_iff (a b : ℤ) : Even (a ^ 2 + b ^ 2) ↔ Even (a + b) := by
  rw [Int.even_add, Int.even_add, Int.even_pow, Int.even_pow]
  simp

theorem twentyfour_dvd_prime_sq_sub_one (p : ℕ) (hp : p.Prime) (h : 3 < p) : 24 ∣ p ^ 2 - 1 := by
  have h2 : ¬ 2 ∣ p := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hd
    omega
  have h3 : ¬ 3 ∣ p := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 hd
    omega
  have key : p ^ 2 % 24 = 1 := by
    have h : p % 24 < 24 := Nat.mod_lt _ (by norm_num)
    rw [Nat.pow_mod]
    interval_cases hr : p % 24 <;> first | omega | norm_num
  have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
  exact Nat.dvd_of_mod_eq_zero (by omega)

theorem pythagorean_three_dvd_mul (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : 3 ∣ a * b := by
  have h' : ((a : ZMod 3))^2 + (b : ZMod 3)^2 = (c : ZMod 3)^2 := by
    have := congrArg (Int.cast : ℤ → ZMod 3) h
    push_cast at this
    exact this
  have key : ∀ x y z : ZMod 3, x^2 + y^2 = z^2 → x = 0 ∨ y = 0 := by decide
  rcases key _ _ _ h' with h1 | h1
  · exact Dvd.dvd.mul_right ((ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp h1) b
  · exact Dvd.dvd.mul_left ((ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mp h1) a

theorem sq_mod_five_cases (n : ℤ) : n ^ 2 % 5 = 0 ∨ n ^ 2 % 5 = 1 ∨ n ^ 2 % 5 = 4 := by
  have h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  have h2 : n ^ 2 % 5 = (n % 5) * (n % 5) % 5 := by
    rw [pow_two]
    exact Int.mul_emod n n 5
  rcases h with h | h | h | h | h <;> rw [h2, h] <;> norm_num

theorem lcm_self_succ (n : ℕ) : Nat.lcm n (n + 1) = n * (n + 1) := by
  have h : Nat.Coprime n (n + 1) := by
    first
      | exact (Nat.coprime_succ_self n).symm
      | exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
      | simp
  exact Nat.Coprime.lcm_eq_mul h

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

theorem prime_triple_eq_three (p : ℕ) (h1 : p.Prime) (h2 : (p + 2).Prime) (h3 : (p + 4).Prime) : p = 3 := by
  have h : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h with h | h | h
  · have h4 : 3 ∣ p := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h1).mp h4
    omega
  · have h4 : 3 ∣ p + 2 := by omega
    have h5 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h2).mp h4
    have h6 : p = 1 := by omega
    subst h6
    exact absurd h1 Nat.not_prime_one
  · have h4 : 3 ∣ p + 4 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h3).mp h4
    omega

theorem prime_pow_dvd_pow_of_dvd_pow (p a n : ℕ) (hp : p.Prime) (h : p ∣ a ^ n) : p ^ n ∣ a ^ n := by
  exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) n

theorem ten_pow_mod_nine (n : ℕ) : 10 ^ n % 9 = 1 := by
  rw [Nat.pow_mod]
  norm_num

theorem three_dvd_two_pow_odd_add_one (n : ℕ) : 3 ∣ 2 ^ (2 * n + 1) + 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : 2^(2*(n+1)+1) = 2^(2*n+1) * 4 := by
      rw [show 2*(n+1)+1 = (2*n+1)+2 by ring, pow_add]
      norm_num
    rw [h]
    generalize 2^(2*n+1) = x at ih ⊢
    omega

theorem fifth_power_mod_ten (n : ℤ) : n ^ 5 % 10 = n % 10 := by
  have h : ∀ x : ZMod 10, x^5 = x := by decide
  have h2 : ((n^5 : ℤ) : ZMod 10) = ((n : ℤ) : ZMod 10) := by
    push_cast
    exact h _
  have := (ZMod.intCast_eq_intCast_iff' (n^5) n 10).mp h2
  exact_mod_cast this

theorem sq_mod_two_eq_mod_two (n : ℤ) : n ^ 2 % 2 = n % 2 := by
  rcases Int.emod_two_eq_zero_or_one n with h | h
  · rw [pow_two, Int.mul_emod, h]
    norm_num
  · rw [pow_two, Int.mul_emod, h]
    norm_num

theorem coprime_consecutive_odds (n : ℕ) : Nat.Coprime (2 * n + 1) (2 * n + 3) := by
  unfold Nat.Coprime
  have key : ∀ d : ℕ, d ∣ 2*n+1 → d ∣ 2*n+3 → d = 1 := by
    intro d h1 h2
    have h3 : d ∣ 2 := by
      have e : 2*n+3 = (2*n+1)+2 := by omega
      rw [e] at h2
      exact (Nat.dvd_add_right h1).mp h2
    have hpos : 0 < d := Nat.pos_of_dvd_of_pos h1 (by omega)
    have hle : d ≤ 2 := Nat.le_of_dvd (by norm_num) h3
    interval_cases d
    · rfl
    · omega
  exact key _ (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

theorem sq_mod_eight_cases (n : ℤ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  have key : n ^ 2 % 8 = ((n % 8) * (n % 8)) % 8 := by
    rw [pow_two, Int.mul_emod]
  have h : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
  rw [key]
  rcases h with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num

theorem fourth_power_mod_sixteen (n : ℤ) : n ^ 4 % 16 = 0 ∨ n ^ 4 % 16 = 1 := by
  have h : n % 16 = 0 ∨ n % 16 = 1 ∨ n % 16 = 2 ∨ n % 16 = 3 ∨ n % 16 = 4 ∨ n % 16 = 5 ∨ n % 16 = 6 ∨ n % 16 = 7 ∨ n % 16 = 8 ∨ n % 16 = 9 ∨ n % 16 = 10 ∨ n % 16 = 11 ∨ n % 16 = 12 ∨ n % 16 = 13 ∨ n % 16 = 14 ∨ n % 16 = 15 := by omega
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> simp [h, pow_succ, Int.mul_emod]

theorem seven_dvd_seventh_power_sub_self (n : ℤ) : 7 ∣ n ^ 7 - n := by
  have h : ∀ x : ZMod 7, x^7 - x = 0 := by decide
  have h2 : ((n^7 - n : ℤ) : ZMod 7) = 0 := by
    push_cast
    exact h _
  have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd (n^7 - n) 7).mp h2
  exact_mod_cast h3

theorem one_twenty_dvd_five_consecutive_poly (n : ℤ) : 120 ∣ n ^ 5 - 5 * n ^ 3 + 4 * n := by
  have h8 : (8:ℤ) ∣ n^5 - 5*n^3 + 4*n := by
    have : ((n^5 - 5*n^3 + 4*n : ℤ) : ZMod 8) = 0 := by
      push_cast
      generalize (n : ZMod 8) = x
      revert x
      decide
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (n^5 - 5*n^3 + 4*n) 8).1 this
    exact_mod_cast this
  have h3 : (3:ℤ) ∣ n^5 - 5*n^3 + 4*n := by
    have : ((n^5 - 5*n^3 + 4*n : ℤ) : ZMod 3) = 0 := by
      push_cast
      generalize (n : ZMod 3) = x
      revert x
      decide
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (n^5 - 5*n^3 + 4*n) 3).1 this
    exact_mod_cast this
  have h5 : (5:ℤ) ∣ n^5 - 5*n^3 + 4*n := by
    have : ((n^5 - 5*n^3 + 4*n : ℤ) : ZMod 5) = 0 := by
      push_cast
      generalize (n : ZMod 5) = x
      revert x
      decide
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (n^5 - 5*n^3 + 4*n) 5).1 this
    exact_mod_cast this
  generalize n^5 - 5*n^3 + 4*n = x at h8 h3 h5 ⊢
  omega

theorem nine_dvd_sum_three_consecutive_cubes (n : ℤ) : 9 ∣ n ^ 3 + (n + 1) ^ 3 + (n + 2) ^ 3 := by
  rw [Int.dvd_iff_emod_eq_zero]
  have h : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 6 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
  rcases h with h | h | h | h | h | h | h | h | h <;>
    simp [h, pow_succ, Int.add_emod, Int.mul_emod]

theorem twentyfour_dvd_odd_cube_sub_self (n : ℤ) (h : Odd n) : 24 ∣ n ^ 3 - n := by
  obtain ⟨k, hk⟩ := h
  have h24 : n % 24 = 0 ∨ n % 24 = 1 ∨ n % 24 = 2 ∨ n % 24 = 3 ∨ n % 24 = 4 ∨ n % 24 = 5 ∨ n % 24 = 6 ∨ n % 24 = 7 ∨ n % 24 = 8 ∨ n % 24 = 9 ∨ n % 24 = 10 ∨ n % 24 = 11 ∨ n % 24 = 12 ∨ n % 24 = 13 ∨ n % 24 = 14 ∨ n % 24 = 15 ∨ n % 24 = 16 ∨ n % 24 = 17 ∨ n % 24 = 18 ∨ n % 24 = 19 ∨ n % 24 = 20 ∨ n % 24 = 21 ∨ n % 24 = 22 ∨ n % 24 = 23 := by omega
  rw [Int.dvd_iff_emod_eq_zero]
  rcases h24 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    first
    | (exfalso; omega)
    | simp [pow_succ, Int.mul_emod, Int.sub_emod, h]

theorem eight_dvd_even_mul_add_two (n : ℤ) (h : Even n) : 8 ∣ n * (n + 2) := by
  obtain ⟨k, hk⟩ := h
  subst hk
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' k
  · subst hm
    exact ⟨m * (2 * m + 1), by ring⟩
  · subst hm
    exact ⟨(2 * m + 1) * (m + 1), by ring⟩

theorem six_dvd_sum_squares_product (n : ℕ) : 6 ∣ n * (n + 1) * (2 * n + 1) := by
  apply Nat.dvd_of_mod_eq_zero
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem not_three_dvd_sq_add_one (n : ℤ) : ¬ (3 : ℤ) ∣ n ^ 2 + 1 := by
  intro hd
  have h1 : (n ^ 2 + 1) % 3 = 0 := Int.emod_eq_zero_of_dvd hd
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [pow_two, Int.add_emod, Int.mul_emod, h] at h1

theorem not_three_dvd_sq_add_self_add_two (n : ℤ) : ¬ (3 : ℤ) ∣ n ^ 2 + n + 2 := by
  intro h
  have h3 : (n^2 + n + 2) % 3 = 0 := Int.emod_eq_zero_of_dvd h
  have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases this with h0 | h1 | h2
  · simp [pow_two, Int.add_emod, Int.mul_emod, h0] at h3
  · simp [pow_two, Int.add_emod, Int.mul_emod, h1] at h3
  · simp [pow_two, Int.add_emod, Int.mul_emod, h2] at h3

theorem sq_not_modeq_two_mod_five : ¬ ∃ x : ℤ, x ^ 2 ≡ 2 [ZMOD 5] := by
  rintro ⟨x, h⟩
  unfold Int.ModEq at h
  rw [pow_two, Int.mul_emod] at h
  have : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  rcases this with h1|h1|h1|h1|h1 <;> simp [h1] at h

theorem sum_three_squares_mod_eight_ne_seven (a b c : ℤ) : (a ^ 2 + b ^ 2 + c ^ 2) % 8 ≠ 7 := by
  have key : ∀ x : ℤ, x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4 := by
    intro x
    have h : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
    rcases h with h | h | h | h | h | h | h | h <;>
      simp [pow_two, Int.mul_emod, h]
  have ha := key a
  have hb := key b
  have hc := key c
  generalize a^2 = p at *
  generalize b^2 = q at *
  generalize c^2 = r at *
  omega

theorem sum_three_cubes_mod_nine_ne_four_five (a b c : ℤ) : (a ^ 3 + b ^ 3 + c ^ 3) % 9 ≠ 4 ∧ (a ^ 3 + b ^ 3 + c ^ 3) % 9 ≠ 5 := by
  have h : ∀ x : ℤ, x^3 % 9 = 0 ∨ x^3 % 9 = 1 ∨ x^3 % 9 = 8 := by
    intro x
    have hx : x % 9 = 0 ∨ x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 3 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨ x % 9 = 6 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
    have e : ∃ m : ℤ, x^3 = 9*m + (x%9)^3 := by
      refine ⟨81*(x/9)^3 + 27*(x/9)^2*(x%9) + 3*(x/9)*(x%9)^2, ?_⟩
      have h9 : x = 9*(x/9) + x%9 := by omega
      conv_lhs => rw [h9]
      ring
    obtain ⟨m, hm⟩ := e
    generalize x^3 = y at hm ⊢
    rcases hx with hx | hx | hx | hx | hx | hx | hx | hx | hx <;>
    · rw [hx] at hm
      norm_num at hm
      omega
  have ha := h a
  have hb := h b
  have hc := h c
  generalize a^3 = p at ha ⊢
  generalize b^3 = q at hb ⊢
  generalize c^3 = r at hc ⊢
  constructor <;> omega

theorem pythagorean_five_dvd_mul (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : 5 ∣ a * b * c := by
  have key : ∀ x y z : ZMod 5, x^2 + y^2 = z^2 → x * y * z = 0 := by decide
  have h2 := congrArg (Int.cast : ℤ → ZMod 5) h
  push_cast at h2
  have h4 := key _ _ _ h2
  have h3 : ((a * b * c : ℤ) : ZMod 5) = 0 := by
    push_cast
    exact h4
  have h5 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h3
  exact_mod_cast h5

theorem square_last_digit_excluded (n : ℕ) : n ^ 2 % 10 ≠ 2 ∧ n ^ 2 % 10 ≠ 3 ∧ n ^ 2 % 10 ≠ 7 ∧ n ^ 2 % 10 ≠ 8 := by
  have h := Nat.pow_mod n 2 10
  have hr : n % 10 < 10 := Nat.mod_lt _ (by norm_num)
  rw [h]
  generalize n % 10 = r at hr ⊢
  interval_cases r <;> simp

theorem prod_four_consecutive_add_one_sq (n : ℤ) : n * (n + 1) * (n + 2) * (n + 3) + 1 = (n ^ 2 + 3 * n + 1) ^ 2 := by
  ring

theorem thirteen_dvd_pow_sum (n : ℕ) : 13 ∣ 3 ^ (n + 2) + 4 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : 3^(n+1+2) = 3*3^(n+2) := by ring
    have h2 : 4^(2*(n+1)+1) = 16*4^(2*n+1) := by ring
    rw [h1, h2]
    have h3 : 3*3^(n+2)+16*4^(2*n+1) = 3*(3^(n+2)+4^(2*n+1)) + 13*4^(2*n+1) := by ring
    rw [h3]
    exact dvd_add (dvd_mul_of_dvd_right ih 3) (dvd_mul_right 13 _)

theorem nine_dvd_four_pow_add_fifteen_mul_sub_one (n : ℕ) : (9 : ℤ) ∣ 4 ^ n + 15 * (n : ℤ) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨4*k - 5*(n:ℤ) + 2, ?_⟩
    rw [pow_succ]
    push_cast
    linarith

theorem one_thirty_three_dvd_eleven_twelve (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    have h1 : 11 ^ (n + 1 + 2) = 11 ^ (n + 2) * 11 := by
      rw [← pow_succ]
    have h2 : 12 ^ (2 * (n + 1) + 1) = 12 ^ (2 * n + 1) * 144 := by
      have : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by ring
      rw [this, pow_add]
      norm_num
    rw [h1, h2]
    generalize 11 ^ (n + 2) = A at *
    generalize 12 ^ (2 * n + 1) = B at *
    exact ⟨11 * k + B, by omega⟩

theorem thirteen_dvd_three_pow_three_mul_sub_one (n : ℕ) : (13 : ℤ) ∣ 3 ^ (3 * n) - 1 := by
  have h : (27:ℤ) - 1 ∣ 27 ^ n - 1 ^ n := sub_dvd_pow_sub_pow _ _ _
  rw [one_pow] at h
  have h2 : (3:ℤ) ^ (3 * n) = 27 ^ n := by
    rw [pow_mul]; norm_num
  rw [h2]
  have h3 : (13:ℤ) ∣ 27 - 1 := ⟨2, by norm_num⟩
  exact dvd_trans h3 h

theorem ten_pow_modeq_neg_one_pow (n : ℕ) : (10 : ℤ) ^ n ≡ (-1) ^ n [ZMOD 11] := by
  have h : (10 : ℤ) ≡ -1 [ZMOD 11] := by
    first
      | decide
      | norm_num [Int.ModEq]
  exact h.pow n

theorem two_pow_sub_one_dvd_of_dvd (m n : ℕ) (h : m ∣ n) : 2 ^ m - 1 ∣ 2 ^ n - 1 := by
  obtain ⟨k, rfl⟩ := h
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h2 : 1 ≡ 2 ^ m [MOD 2 ^ m - 1] := (Nat.modEq_iff_dvd' h1).mpr dvd_rfl
  have h3 := h2.pow k
  rw [one_pow] at h3
  have h4 : 1 ≤ (2 ^ m) ^ k := Nat.one_le_pow _ _ (by positivity)
  rw [← pow_mul] at h4 h3
  exact (Nat.modEq_iff_dvd' h4).mp h3

theorem sum_first_odd_numbers (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem sum_mul_factorial_add_one (n : ℕ) : (∑ i ∈ Finset.range n, i * Nat.factorial i) + 1 = Nat.factorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ]
    calc (∑ i ∈ Finset.range n, i * Nat.factorial i) + n * Nat.factorial n + 1
        = ((∑ i ∈ Finset.range n, i * Nat.factorial i) + 1) + n * Nat.factorial n := by ring
      _ = Nat.factorial n + n * Nat.factorial n := by rw [ih]
      _ = (n + 1) * Nat.factorial n := by ring

theorem exists_prime_gt_dvd_factorial_add_one (n : ℕ) : ∃ p : ℕ, p.Prime ∧ n < p ∧ p ∣ Nat.factorial n + 1 := by
  have hpos := Nat.factorial_pos n
  have hne : Nat.factorial n + 1 ≠ 1 := by omega
  refine ⟨(Nat.factorial n + 1).minFac, Nat.minFac_prime hne, ?_, Nat.minFac_dvd _⟩
  by_contra h
  push_neg at h
  have hp := Nat.minFac_prime hne
  have h1 : (Nat.factorial n + 1).minFac ∣ Nat.factorial n := Nat.dvd_factorial hp.pos h
  have h2 := Nat.minFac_dvd (Nat.factorial n + 1)
  have h3 : (Nat.factorial n + 1).minFac ∣ 1 := (Nat.dvd_add_right h1).mp h2
  exact hp.one_lt.ne' (Nat.dvd_one.mp h3)

theorem coprime_factorial_add_one_self (n : ℕ) (hn : 0 < n) : Nat.Coprime (Nat.factorial n + 1) n := by
  have h : n ∣ Nat.factorial n := Nat.dvd_factorial hn le_rfl
  unfold Nat.Coprime
  have h1 : Nat.gcd (Nat.factorial n + 1) n ∣ Nat.factorial n + 1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (Nat.factorial n + 1) n ∣ n := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (Nat.factorial n + 1) n ∣ Nat.factorial n := dvd_trans h2 h
  have h4 : Nat.gcd (Nat.factorial n + 1) n ∣ 1 := (Nat.dvd_add_right h3).mp h1
  exact Nat.dvd_one.mp h4

theorem coprime_twentyone_add_four_fourteen_add_three (n : ℕ) : Nat.Coprime (21 * n + 4) (14 * n + 3) := by
  unfold Nat.Coprime
  have h1 : Nat.gcd (21 * n + 4) (14 * n + 3) ∣ 21 * n + 4 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (21 * n + 4) (14 * n + 3) ∣ 14 * n + 3 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (21 * n + 4) (14 * n + 3) ∣ 2 * (21 * n + 4) := Dvd.dvd.mul_left h1 2
  have h4 : Nat.gcd (21 * n + 4) (14 * n + 3) ∣ 3 * (14 * n + 3) := Dvd.dvd.mul_left h2 3
  have e : 3 * (14 * n + 3) = 2 * (21 * n + 4) + 1 := by ring
  rw [e] at h4
  have h5 := (Nat.dvd_add_right h3).mp h4
  exact Nat.dvd_one.mp h5

theorem coprime_two_mul_add_one_nine_mul_add_four (n : ℕ) : Nat.gcd (2 * n + 1) (9 * n + 4) = 1 := by
  have h1 : Nat.gcd (2 * n + 1) (9 * n + 4) ∣ 2 * n + 1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (2 * n + 1) (9 * n + 4) ∣ 9 * n + 4 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (2 * n + 1) (9 * n + 4) ∣ 9 * (2 * n + 1) := Dvd.dvd.mul_left h1 9
  have h4 : Nat.gcd (2 * n + 1) (9 * n + 4) ∣ 2 * (9 * n + 4) := Dvd.dvd.mul_left h2 2
  have h5 : Nat.gcd (2 * n + 1) (9 * n + 4) ∣ 2 * (9 * n + 4) + 1 := by
    have : 2 * (9 * n + 4) + 1 = 9 * (2 * n + 1) := by ring
    rw [this]
    exact h3
  have h6 := (Nat.dvd_add_right h4).mp h5
  exact Nat.dvd_one.mp h6

theorem int_gcd_sq_add_one_dvd_two (n : ℤ) : (Int.gcd (n ^ 2 + 1) (n + 1) : ℤ) ∣ 2 := by
  have h1 : (Int.gcd (n^2+1) (n+1) : ℤ) ∣ n^2+1 := Int.gcd_dvd_left ..
  have h2 : (Int.gcd (n^2+1) (n+1) : ℤ) ∣ n+1 := Int.gcd_dvd_right ..
  have h3 : (Int.gcd (n^2+1) (n+1) : ℤ) ∣ (n^2+1) - (n+1)*(n-1) :=
    dvd_sub h1 (dvd_mul_of_dvd_left h2 _)
  have h4 : (n^2+1) - (n+1)*(n-1) = 2 := by ring
  rw [h4] at h3
  exact h3

theorem coprime_sq_add_sq_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a ^ 2 + b ^ 2) (a * b) := by
  have h1 : Nat.Coprime (a^2+b^2) a := by
    have h2 : Nat.Coprime (b^2) a := (h.symm).pow_left 2
    have e : a^2+b^2 = b^2 + a*a := by ring
    rw [e]
    first
      | exact (Nat.coprime_add_mul_right_left (b^2) a a).2 h2
      | exact (Nat.coprime_add_mul_left_left (b^2) a a).2 h2
  have h3 : Nat.Coprime (a^2+b^2) b := by
    have h2 : Nat.Coprime (a^2) b := h.pow_left 2
    have e : a^2+b^2 = a^2 + b*b := by ring
    rw [e]
    first
      | exact (Nat.coprime_add_mul_right_left (a^2) b b).2 h2
      | exact (Nat.coprime_add_mul_left_left (a^2) b b).2 h2
  exact Nat.Coprime.mul_right h1 h3

theorem lcm_eq_mul_iff_coprime (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : Nat.lcm a b = a * b ↔ Nat.Coprime a b := by
  constructor
  · intro h
    have g := Nat.gcd_mul_lcm a b
    rw [h] at g
    have hab : 0 < a * b := Nat.mul_pos ha hb
    have : Nat.gcd a b * (a * b) = 1 * (a * b) := by rw [one_mul]; exact g
    exact Nat.eq_of_mul_eq_mul_right hab this
  · intro h
    exact Nat.Coprime.lcm_eq_mul h

theorem int_gcd_add_mul_right_self (a b k : ℤ) : Int.gcd (a + k * b) b = Int.gcd a b := by
  apply Nat.dvd_antisymm
  · apply Int.dvd_gcd
    · have h : ((Int.gcd (a + k*b) b : ℕ) : ℤ) ∣ a + k*b := Int.gcd_dvd_left ..
      have h2 : ((Int.gcd (a + k*b) b : ℕ) : ℤ) ∣ b := Int.gcd_dvd_right ..
      have : ((Int.gcd (a + k*b) b : ℕ) : ℤ) ∣ (a + k*b) - k*b :=
        dvd_sub h (Dvd.dvd.mul_left h2 k)
      simpa using this
    · exact Int.gcd_dvd_right ..
  · apply Int.dvd_gcd
    · have h : ((Int.gcd a b : ℕ) : ℤ) ∣ a := Int.gcd_dvd_left ..
      have h2 : ((Int.gcd a b : ℕ) : ℤ) ∣ b := Int.gcd_dvd_right ..
      exact dvd_add h (Dvd.dvd.mul_left h2 k)
    · exact Int.gcd_dvd_right ..

theorem prime_sq_mod_eight_of_ne_two (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p ^ 2 % 8 = 1 := by
  have h2 : p % 2 = 1 := by
    by_contra hc
    have h0 : p % 2 = 0 := by omega
    have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    exact h this.symm
  have h8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rw [Nat.pow_mod]
  rcases h8 with h8 | h8 | h8 | h8 <;> simp [h8]

theorem prime_mod_four_one_or_three (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p % 4 = 1 ∨ p % 4 = 3 := by
  have h2 : p % 2 = 1 := by
    by_contra hne
    have h0 : p % 2 = 0 := by omega
    have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0)
    omega
  omega

theorem prime_dvd_two_pow_eq_two (p n : ℕ) (hp : p.Prime) (h : p ∣ 2 ^ n) : p = 2 := by
  have h2 : p ∣ 2 := hp.dvd_of_dvd_pow h
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2

theorem prime_eq_sq_sub_sq_cases (p a b : ℕ) (hp : p.Prime) (h : a ^ 2 = b ^ 2 + p) : a = b + 1 ∧ p = 2 * b + 1 := by
  have hlt : b < a := by
    by_contra hc
    have hc' : a ≤ b := by omega
    have h1 := Nat.pow_le_pow_left hc' 2
    have := hp.two_le
    omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have hp' : p = (k+1)*(2*b+k+1) := by nlinarith
  have hp2 := hp
  rw [hp'] at hp2
  rcases Nat.prime_mul_iff.mp hp2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hk : k + 1 = 1 := by omega
    rw [hk] at h1
    exact absurd h1 Nat.not_prime_one
  · have hk : k = 0 := by omega
    subst hk
    constructor
    · omega
    · omega

theorem sq_modeq_sq_prime_cases (p : ℕ) (hp : p.Prime) (a b : ℤ) (h : a ^ 2 ≡ b ^ 2 [ZMOD p]) : a ≡ b [ZMOD p] ∨ a ≡ -b [ZMOD p] := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h1 : (p : ℤ) ∣ b ^ 2 - a ^ 2 := Int.modEq_iff_dvd.mp h
  have h2 : b ^ 2 - a ^ 2 = (b - a) * (b + a) := by ring
  rw [h2] at h1
  rcases hp'.dvd_or_dvd h1 with h3 | h3
  · left
    exact Int.modEq_iff_dvd.mpr h3
  · right
    apply Int.modEq_iff_dvd.mpr
    have : -b - a = -(b + a) := by ring
    rw [this]
    exact (dvd_neg).mpr h3

theorem prime_dvd_sq_add_one_cases (p a : ℕ) (hp : p.Prime) (h : p ∣ a ^ 2 + 1) : p = 2 ∨ p % 4 = 1 := by
  by_cases h2 : p = 2
  · exact Or.inl h2
  right
  haveI := Fact.mk hp
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨(a : ZMod p), ?_⟩
    have h0 : ((a^2+1 : ℕ) : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p _).2 h
    push_cast at h0
    linear_combination (-1 : ZMod p) * h0
  have h3 := ZMod.exists_sq_eq_neg_one_iff.1 hsq
  have h4 := hp.eq_two_or_odd
  omega

theorem totient_mul_distinct_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : Nat.totient (p * q) = (p - 1) * (q - 1) := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hne), Nat.totient_prime hp, Nat.totient_prime hq]

theorem card_divisors_mul_distinct_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : (Nat.divisors (p * q)).card = 4 := by
  have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  rw [Nat.Coprime.card_divisors_mul hc, Nat.Prime.divisors hp, Nat.Prime.divisors hq,
    Finset.card_pair hp.one_lt.ne, Finset.card_pair hq.one_lt.ne]

theorem sum_divisors_mul_distinct_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : ∑ d ∈ Nat.divisors (p * q), d = (p + 1) * (q + 1) := by
  have h := (Nat.coprime_primes hp hq).mpr hne
  have h2 := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h
  simp only [ArithmeticFunction.sigma_one_apply] at h2
  rw [h2, hp.sum_divisors, hq.sum_divisors]

theorem sum_divisors_two_pow_add_one (n : ℕ) : (∑ d ∈ Nat.divisors (2 ^ n), d) + 1 = 2 ^ (n + 1) := by
  have key : ∀ m : ℕ, (∑ x ∈ Finset.range (m+1), 2^x) + 1 = 2^(m+1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_right_comm, ih]
      ring
  have h : ∑ d ∈ Nat.divisors (2 ^ n), d = ∑ x ∈ Finset.range (n+1), 2^x :=
    Nat.sum_divisors_prime_pow Nat.prime_two
  rw [h]
  exact key n

theorem card_divisors_sixty : (Nat.divisors 60).card = 12 := by
  first
    | rfl
    | decide
    | (simp [Nat.divisors]; decide)

theorem fermat_pseudoprime_341 : ¬ Nat.Prime 341 ∧ 2 ^ 340 % 341 = 1 := by
  constructor
  · norm_num
  · have h : (2:ℕ) ^ 340 = (2 ^ 10) ^ 34 := by
      first
        | exact pow_mul 2 10 34
        | (rw [← pow_mul])
        | norm_num [← pow_mul]
    rw [h, Nat.pow_mod]
    norm_num

theorem prime_two_thousand_seventeen : Nat.Prime 2017 := by
  norm_num

theorem mersenne_eleven_not_prime : ¬ Nat.Prime (2 ^ 11 - 1) := by
  intro h
  have h2 := h.eq_one_or_self_of_dvd 23 (by norm_num)
  rcases h2 with h1 | h1 <;> norm_num at h1

theorem fermat_number_five_dvd_641 : 641 ∣ 2 ^ (2 ^ 5) + 1 := by norm_num

theorem seven_pow_2023_mod_ten : 7 ^ 2023 % 10 = 3 := by
  have h2 : (7 ^ 4) ^ 505 % 10 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have h : (7:ℕ) ^ 2023 = 7 ^ (4 * 505 + 3) := by norm_num
  rw [h, pow_add, pow_mul, Nat.mul_mod, h2]
  norm_num

theorem two_pow_hundred_mod_seven : 2 ^ 100 % 7 = 2 := by
  norm_num

theorem sq_ne_two_mul_sq_nat (a b : ℕ) (hb : b ≠ 0) : a ^ 2 ≠ 2 * b ^ 2 := by
  have key : ∀ b : ℕ, b ≠ 0 → ∀ a : ℕ, a ^ 2 ≠ 2 * b ^ 2 := by
    intro b
    induction b using Nat.strong_induction_on with
    | _ b ih =>
      intro hb a h
      have ha2 : 2 ∣ a := by
        have : 2 ∣ a ^ 2 := ⟨b ^ 2, h⟩
        exact Nat.prime_two.dvd_of_dvd_pow this
      obtain ⟨c, rfl⟩ := ha2
      have h1 : b ^ 2 = 2 * c ^ 2 := by nlinarith
      have hb2 : 2 ∣ b := Nat.prime_two.dvd_of_dvd_pow ⟨c ^ 2, h1⟩
      obtain ⟨d, rfl⟩ := hb2
      have h2 : c ^ 2 = 2 * d ^ 2 := by nlinarith
      have hd : d ≠ 0 := by omega
      exact ih d (by omega) hd c h2
  exact key b hb a

theorem wilson_int_modeq (p : ℕ) (hp : p.Prime) : ((Nat.factorial (p - 1) : ℕ) : ℤ) ≡ -1 [ZMOD p] := by
  haveI := Fact.mk hp
  have h := ZMod.wilsons_lemma (p := p)
  apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
  push_cast
  exact h

theorem int_gcd_eq_one_iff_exists_bezout (a b : ℤ) : Int.gcd a b = 1 ↔ ∃ x y : ℤ, a * x + b * y = 1 := by
  constructor
  · intro h
    refine ⟨Int.gcdA a b, Int.gcdB a b, ?_⟩
    have := Int.gcd_eq_gcd_ab a b
    rw [h] at this
    simpa using this.symm
  · rintro ⟨x, y, hxy⟩
    apply Int.isCoprime_iff_gcd_eq_one.mp
    refine ⟨x, y, ?_⟩
    rw [mul_comm x a, mul_comm y b]
    exact hxy

theorem odd_sq_add_odd_sq_mod_eight (a b : ℤ) (ha : Odd a) (hb : Odd b) : (a ^ 2 + b ^ 2) % 8 = 2 := by
  have h : ∀ x : ℤ, Odd x → x ^ 2 % 8 = 1 := by
    intro x hx
    have h2 : x % 2 = 1 := Int.odd_iff.mp hx
    have h8 : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
    rw [pow_two, Int.mul_emod]
    rcases h8 with h | h | h | h <;> rw [h] <;> norm_num
  have h1 := h a ha
  have h2 := h b hb
  omega

theorem cube_mod_seven_cases (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  have h : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rcases h with h | h | h | h | h | h | h <;> simp [pow_succ, Int.mul_emod, h]

theorem fourth_power_mod_five (n : ℤ) : n ^ 4 % 5 = 0 ∨ n ^ 4 % 5 = 1 := by
  have h : n ^ 4 % 5 = (n % 5) ^ 4 % 5 := by
    have := (Int.mod_modEq n 5).symm.pow 4
    exact this
  rw [h]
  have h5 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h5 with h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> norm_num

theorem sq_mod_seven_cases (n : ℤ) : n ^ 2 % 7 = 0 ∨ n ^ 2 % 7 = 1 ∨ n ^ 2 % 7 = 2 ∨ n ^ 2 % 7 = 4 := by
  have h : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rw [pow_two, Int.mul_emod]
  rcases h with h | h | h | h | h | h | h <;> rw [h] <;> norm_num

theorem sq_mod_nine_cases (n : ℤ) : n ^ 2 % 9 = 0 ∨ n ^ 2 % 9 = 1 ∨ n ^ 2 % 9 = 4 ∨ n ^ 2 % 9 = 7 := by
  have h : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 6 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
  rcases h with h | h | h | h | h | h | h | h | h <;>
  · rw [pow_two, Int.mul_emod, h]
    norm_num

theorem two_pow_mod_seven_cases (n : ℕ) : 2 ^ n % 7 = 1 ∨ 2 ^ n % 7 = 2 ∨ 2 ^ n % 7 = 4 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

theorem not_seven_dvd_sq_add_one (n : ℤ) : ¬ (7 : ℤ) ∣ n ^ 2 + 1 := by
  intro hd
  have h0 : (n ^ 2 + 1) % 7 = 0 := Int.emod_eq_zero_of_dvd hd
  have h1 : (n ^ 2 + 1) % 7 = ((n % 7) * (n % 7) % 7 + 1 % 7) % 7 := by
    rw [pow_two, Int.add_emod, Int.mul_emod]
  have h : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rcases h with h | h | h | h | h | h | h <;>
  · rw [h] at h1
    omega

theorem three_dvd_sq_add_sq_iff (a b : ℤ) : (3 : ℤ) ∣ a ^ 2 + b ^ 2 ↔ (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b := by
  constructor
  · intro h
    have h' : (a^2+b^2) % 3 = 0 := Int.emod_eq_zero_of_dvd h
    have ha2 : a^2 % 3 = (a%3)*(a%3) % 3 := by rw [pow_two, Int.mul_emod]
    have hb2 : b^2 % 3 = (b%3)*(b%3) % 3 := by rw [pow_two, Int.mul_emod]
    have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
      rw [ha] at ha2 <;> rw [hb] at hb2 <;> norm_num at ha2 hb2 <;> omega
  · rintro ⟨⟨k, hk⟩, ⟨m, hm⟩⟩
    refine ⟨3*k^2 + 3*m^2, ?_⟩
    rw [hk, hm]
    ring

theorem seven_dvd_sq_add_sq_imp (a b : ℤ) (h : (7 : ℤ) ∣ a ^ 2 + b ^ 2) : (7 : ℤ) ∣ a ∧ (7 : ℤ) ∣ b := by
  have h1 : (a ^ 2 + b ^ 2) % 7 = 0 := Int.emod_eq_zero_of_dvd h
  have h2 : (a ^ 2 + b ^ 2) % 7 = ((a % 7) ^ 2 + (b % 7) ^ 2) % 7 := by
    simp [pow_two, Int.add_emod, Int.mul_emod]
  rw [h2] at h1
  have ha : a % 7 = 0 ∨ a % 7 = 1 ∨ a % 7 = 2 ∨ a % 7 = 3 ∨ a % 7 = 4 ∨ a % 7 = 5 ∨ a % 7 = 6 := by omega
  have hb : b % 7 = 0 ∨ b % 7 = 1 ∨ b % 7 = 2 ∨ b % 7 = 3 ∨ b % 7 = 4 ∨ b % 7 = 5 ∨ b % 7 = 6 := by omega
  rcases ha with ha | ha | ha | ha | ha | ha | ha <;>
  rcases hb with hb | hb | hb | hb | hb | hb | hb <;>
  rw [ha, hb] at h1 <;>
  first | omega | (exfalso; norm_num at h1)

theorem no_sq_modeq_neg_one_mod_three : ¬ ∃ x : ℤ, x ^ 2 ≡ -1 [ZMOD 3] := by
  rintro ⟨x, hx⟩
  unfold Int.ModEq at hx
  have h : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases h with h | h | h
  · rw [pow_two, Int.mul_emod, h] at hx
    norm_num at hx
  · rw [pow_two, Int.mul_emod, h] at hx
    norm_num at hx
  · rw [pow_two, Int.mul_emod, h] at hx
    norm_num at hx

theorem modeq_inverse_unique (a x y n : ℤ) (hx : a * x ≡ 1 [ZMOD n]) (hy : a * y ≡ 1 [ZMOD n]) : x ≡ y [ZMOD n] := by
  have h1 : x * 1 ≡ x * (a * y) [ZMOD n] := Int.ModEq.mul_left x hy.symm
  have h2 : (a * x) * y ≡ 1 * y [ZMOD n] := Int.ModEq.mul_right y hx
  have h3 : x * (a * y) = (a * x) * y := by ring
  rw [h3] at h1
  have h4 := h1.trans h2
  rwa [mul_one, one_mul] at h4

theorem prime_modeq_zero_of_mul_modeq_zero (p : ℕ) (hp : p.Prime) (a b : ℤ) (h : a * b ≡ 0 [ZMOD p]) : a ≡ 0 [ZMOD p] ∨ b ≡ 0 [ZMOD p] := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h' : (p : ℤ) ∣ a * b := Int.modEq_zero_iff_dvd.mp h
  rcases hpz.dvd_or_dvd h' with h1 | h1
  · exact Or.inl (Int.modEq_zero_iff_dvd.mpr h1)
  · exact Or.inr (Int.modEq_zero_iff_dvd.mpr h1)

theorem exists_sq_modeq_neg_one_of_mod_four_eq_one (p : ℕ) (hp : p.Prime) (h : p % 4 = 1) : ∃ x : ℤ, x ^ 2 ≡ -1 [ZMOD p] := by
  haveI := Fact.mk hp
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have h1 : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  obtain ⟨y, hy⟩ := h1
  refine ⟨(y.val : ℤ), ?_⟩
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, sq]
  exact hy.symm

theorem prime_sq_add_two_prime_eq_three (p : ℕ) (hp : p.Prime) (h : (p ^ 2 + 2).Prime) : p = 3 := by
  by_contra hne
  have h3 : ¬ 3 ∣ p := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    omega
  have hd : 3 ∣ p ^ 2 + 2 := by
    have hm : p % 3 = 1 ∨ p % 3 = 2 := by omega
    apply Nat.dvd_of_mod_eq_zero
    rcases hm with hmod | hmod
    · simp [Nat.add_mod, Nat.pow_mod, hmod]
    · simp [Nat.add_mod, Nat.pow_mod, hmod]
  have h4 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h).mp hd
  have h2 := hp.two_le
  nlinarith

theorem prime_add_ten_add_fourteen_eq_three (p : ℕ) (h1 : p.Prime) (h2 : (p + 10).Prime) (h3 : (p + 14).Prime) : p = 3 := by
  have hp2 := h1.two_le
  have h : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h with h | h | h
  · have h4 : 3 ∣ p := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h1).1 h4
    omega
  · have h4 : 3 ∣ p + 14 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h3).1 h4
    omega
  · have h4 : 3 ∣ p + 10 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h2).1 h4
    omega

theorem totient_prime_sq (p : ℕ) (hp : p.Prime) : Nat.totient (p ^ 2) = p * (p - 1) := by
  have h := Nat.totient_prime_pow hp (show 0 < 2 by norm_num)
  simpa using h

theorem totient_two_pow (n : ℕ) (hn : 0 < n) : Nat.totient (2 ^ n) = 2 ^ (n - 1) := by
  have h := Nat.totient_prime_pow Nat.prime_two hn
  simpa using h

theorem totient_two_mul_of_even (n : ℕ) (h : Even n) : Nat.totient (2 * n) = 2 * Nat.totient n := by
  have key := Nat.totient_gcd_mul_totient_mul 2 n
  have g : Nat.gcd 2 n = 2 := Nat.gcd_eq_left (even_iff_two_dvd.mp h)
  rw [g, Nat.totient_two] at key
  omega

theorem divisors_thirty : Nat.divisors 30 = {1, 2, 3, 5, 6, 10, 15, 30} := by
  first
  | decide
  | rfl
  | (ext n
     simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
     constructor
     · rintro ⟨h, _⟩
       have : n ≤ 30 := Nat.le_of_dvd (by norm_num) h
       interval_cases n <;> simp_all <;> omega
     · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num)

theorem card_divisors_prime_pow (p k : ℕ) (hp : p.Prime) : (Nat.divisors (p ^ k)).card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

theorem sum_proper_divisors_496 : ∑ i ∈ Nat.properDivisors 496, i = 496 := by
  first
    | decide +kernel
    | rfl
    | decide
    | simp [Nat.properDivisors, Finset.sum_filter, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]

theorem prime_two_pow_thirteen_sub_one : Nat.Prime (2 ^ 13 - 1) := by
  norm_num

theorem prime_fermat_number_four : Nat.Prime (2 ^ (2 ^ 4) + 1) := by
  norm_num

theorem not_prime_forty_one_poly : ¬ Nat.Prime (41 ^ 2 + 41 + 41) := by
  norm_num

theorem two_dvd_fib_three_mul (n : ℕ) : 2 ∣ Nat.fib (3 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    have h1 : Nat.fib (3*n+1+2) = Nat.fib (3*n+1) + Nat.fib (3*n+1+1) := Nat.fib_add_two
    have h2 : Nat.fib (3*n+2) = Nat.fib (3*n) + Nat.fib (3*n+1) := Nat.fib_add_two
    have h3 : 3*(n+1) = 3*n+1+2 := by ring
    rw [h3]
    refine ⟨k + Nat.fib (3*n+1), ?_⟩
    have h4 : 3*n+1+1 = 3*n+2 := by ring
    rw [h4] at h1
    omega

theorem coprime_two_pow_of_odd (k m : ℕ) (h : Odd m) : Nat.Coprime (2 ^ k) m := by
  obtain ⟨t, ht⟩ := h
  apply Nat.Coprime.pow_left
  apply (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
  intro hd
  omega

theorem gcd_self_add_two_eq_one_or_two (n : ℕ) : Nat.gcd n (n + 2) = 1 ∨ Nat.gcd n (n + 2) = 2 := by
  have h1 : Nat.gcd n (n + 2) ∣ n := Nat.gcd_dvd_left n (n + 2)
  have h2 : Nat.gcd n (n + 2) ∣ n + 2 := Nat.gcd_dvd_right n (n + 2)
  have h3 : Nat.gcd n (n + 2) ∣ 2 := (Nat.dvd_add_right h1).mp h2
  exact (Nat.dvd_prime Nat.prime_two).mp h3

theorem lcm_self_add_two_of_odd (n : ℕ) (h : Odd n) : Nat.lcm n (n + 2) = n * (n + 2) := by
  have hd : Nat.gcd n (n+2) ∣ 2 := by
    have h1 := Nat.gcd_dvd_left n (n+2)
    have h2 := Nat.gcd_dvd_right n (n+2)
    exact (Nat.dvd_add_right h1).mp h2
  have hc : Nat.Coprime n (n+2) := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h1
    · exact h1
    · exfalso
      have h3 := Nat.gcd_dvd_left n (n+2)
      rw [h1] at h3
      exact (Nat.not_even_iff_odd.mpr h) (even_iff_two_dvd.mpr h3)
  exact Nat.Coprime.lcm_eq_mul hc

theorem gcd_two_mul_add_two (n : ℕ) : Nat.gcd (2 * n) (2 * n + 2) = 2 := by
  have h : 2*n+2 = 2*(n+1) := by ring
  rw [h, Nat.gcd_mul_left]
  have h2 : Nat.gcd n (n+1) = 1 := by
    first
    | simp
    | exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n))
    | (rw [Nat.gcd_comm, Nat.gcd_rec]; simp)
  rw [h2]

theorem gcd_1071_462 : Nat.gcd 1071 462 = 21 := by
  norm_num

theorem coprime_self_mul_self_add_one (n : ℕ) : Nat.Coprime n (n * n + 1) := by
  have h1 : Nat.gcd n (n*n+1) ∣ n := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd n (n*n+1) ∣ n*n+1 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd n (n*n+1) ∣ n*n := Dvd.dvd.mul_right h1 n
  have h4 : Nat.gcd n (n*n+1) ∣ 1 := (Nat.dvd_add_right h3).mp h2
  show Nat.gcd n (n*n+1) = 1
  exact Nat.dvd_one.mp h4

theorem sq_sub_sq_ne_four_mul_add_two (x y k : ℤ) : x ^ 2 - y ^ 2 ≠ 4 * k + 2 := by
  intro h
  have h2 := congrArg (fun n : ℤ => (n : ZMod 4)) h
  simp only [Int.cast_sub, Int.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] at h2
  have h4 : (4 : ZMod 4) = 0 := by decide
  rw [h4] at h2
  generalize (x : ZMod 4) = a at h2
  generalize (y : ZMod 4) = b at h2
  generalize (k : ZMod 4) = c at h2
  revert a b c
  decide

theorem factorial_mul_factorial_dvd_factorial_two_mul (n : ℕ) : Nat.factorial n * Nat.factorial n ∣ Nat.factorial (2 * n) := by
  rw [two_mul]
  exact Nat.factorial_mul_factorial_dvd_factorial_add n n

theorem choose_two_mul_add_two_succ (n : ℕ) : Nat.choose (2 * n + 2) (n + 1) = 2 * Nat.choose (2 * n + 1) n := by
  have h : Nat.choose (2*n+1+1) (n+1) = Nat.choose (2*n+1) n + Nat.choose (2*n+1) (n+1) := Nat.choose_succ_succ _ _
  rw [show 2*n+2 = 2*n+1+1 from rfl, h, Nat.choose_symm_half]
  ring

theorem prime_of_prime_two_pow_sub_one (n : ℕ) (h : Nat.Prime (2 ^ n - 1)) : n.Prime := by
  have hn : n ≠ 1 := by
    rintro rfl
    norm_num at h
  first
    | exact (Nat.prime_of_pow_sub_one_prime hn h).2
    | exact (Nat.prime_of_pow_sub_one_prime h hn).2

theorem not_prime_pow_three_add_one (n : ℕ) (hn : 1 < n) : ¬ Nat.Prime (n ^ 3 + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h : (m+1)^3 + 1 = (m+2)*(m^2+m+1) := by ring
  rw [h, Nat.prime_mul_iff]
  rintro (⟨_, h2⟩ | ⟨_, h2⟩)
  · have : 1 ≤ m := by omega
    nlinarith
  · omega

theorem carmichael_561 : ¬ Nat.Prime 561 ∧ 5 ^ 560 % 561 = 1 := by
  constructor
  · norm_num
  · have h : (5:ℕ) ^ 560 = (5 ^ 35) ^ 16 := pow_mul 5 35 16
    rw [h, Nat.pow_mod]
    norm_num

theorem crt_three_five_seven (x : ℕ) : (x ≡ 2 [MOD 3] ∧ x ≡ 3 [MOD 5] ∧ x ≡ 2 [MOD 7]) ↔ x ≡ 23 [MOD 105] := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    unfold Nat.ModEq at *
    omega
  · intro h
    unfold Nat.ModEq at *
    refine ⟨?_, ?_, ?_⟩ <;> omega

theorem linear_congruence_three_mul_mod_seven (x : ℤ) : 3 * x ≡ 4 [ZMOD 7] ↔ x ≡ 6 [ZMOD 7] := by
  unfold Int.ModEq
  omega

theorem no_solution_six_mul_modeq_four_mod_nine : ¬ ∃ x : ℤ, 6 * x ≡ 4 [ZMOD 9] := by
  rintro ⟨x, hx⟩
  unfold Int.ModEq at hx
  omega

theorem int_pow_prime_pred_modeq_one (p : ℕ) (hp : p.Prime) (a : ℤ) (h : ¬ (p : ℤ) ∣ a) : a ^ (p - 1) ≡ 1 [ZMOD p] := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hc : IsCoprime (p : ℤ) a := (Irreducible.coprime_iff_not_dvd hpz.irreducible).2 h
  exact Int.ModEq.pow_card_sub_one_eq_one hp hc.symm

theorem zmod_seven_pow_six (a : ZMod 7) (h : a ≠ 0) : a ^ 6 = 1 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have := ZMod.pow_card_sub_one_eq_one h
  simpa using this

theorem exists_sq_eq_neg_one_zmod_thirteen : ∃ x : ZMod 13, x ^ 2 = -1 := by
  exact ⟨5, by decide⟩

theorem no_sq_eq_neg_one_zmod_seven : ¬ ∃ x : ZMod 7, x ^ 2 = -1 := by
  intro h
  obtain ⟨x, hx⟩ := h
  revert x
  first
    | decide
    | (intro x hx
       fin_cases x <;> revert hx <;> decide)

theorem exists_consecutive_composites (n : ℕ) : ∃ m : ℕ, 0 < m ∧ ∀ k < n, ¬ Nat.Prime (m + k) := by
  refine ⟨Nat.factorial (n+1) + 2, by positivity, ?_⟩
  intro k hk hp
  have hd : (k+2) ∣ Nat.factorial (n+1) + 2 + k := by
    have h : Nat.factorial (n+1) + 2 + k = Nat.factorial (n+1) + (k+2) := by ring
    rw [h]
    exact Nat.dvd_add (Nat.dvd_factorial (by omega) (by omega)) dvd_rfl
  rcases hp.eq_one_or_self_of_dvd _ hd with h | h
  · omega
  · have := Nat.factorial_pos (n+1)
    omega

theorem goldbach_hundred : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 100 := by
  exact ⟨3, 97, by norm_num, by norm_num, by norm_num⟩

theorem nine_mul_repunit_add_one (n : ℕ) : 9 * (∑ i ∈ Finset.range n, 10 ^ i) + 1 = 10 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem gcd_two_pow_sub_one_two_pow_sub_one (m n : ℕ) : Nat.gcd (2 ^ m - 1) (2 ^ n - 1) = 2 ^ (Nat.gcd m n) - 1 := by
  induction m, n using Nat.gcd.induction with
  | H0 n => simp
  | H1 m n hm ih =>
    have hpos : ∀ k : ℕ, 1 ≤ 2 ^ k := fun k => Nat.one_le_two_pow
    have h1 : 2 ^ m ≡ 1 [MOD 2 ^ m - 1] :=
      ((Nat.modEq_iff_dvd' (hpos m)).mpr dvd_rfl).symm
    have h2 : 2 ^ n ≡ 2 ^ (n % m) [MOD 2 ^ m - 1] := by
      calc 2 ^ n = (2 ^ m) ^ (n / m) * 2 ^ (n % m) := by
            rw [← pow_mul, ← pow_add, Nat.div_add_mod]
        _ ≡ 1 ^ (n / m) * 2 ^ (n % m) [MOD 2 ^ m - 1] := (h1.pow _).mul_right _
        _ = 2 ^ (n % m) := by simp
    have h3 : (2 ^ n - 1) % (2 ^ m - 1) = 2 ^ (n % m) - 1 := by
      have h4 : 2 ^ n - 1 ≡ 2 ^ (n % m) - 1 [MOD 2 ^ m - 1] := by
        apply Nat.ModEq.add_right_cancel' 1
        rw [Nat.sub_add_cancel (hpos n), Nat.sub_add_cancel (hpos _)]
        exact h2
      have h5 := h4
      unfold Nat.ModEq at h5
      rw [h5]
      apply Nat.mod_eq_of_lt
      have h6 : 2 ^ (n % m) < 2 ^ m :=
        Nat.pow_lt_pow_right (by norm_num) (Nat.mod_lt _ hm)
      have h7 := hpos (n % m)
      omega
    rw [Nat.gcd_rec m n, ← ih, Nat.gcd_rec (2 ^ m - 1) (2 ^ n - 1), h3]

theorem gcd_pow_pow_eq_pow_gcd (a b n : ℕ) : Nat.gcd (a ^ n) (b ^ n) = (Nat.gcd a b) ^ n := by
  rcases Nat.eq_zero_or_pos (Nat.gcd a b) with h | h
  · have ha : a = 0 := Nat.eq_zero_of_gcd_eq_zero_left h
    have hb : b = 0 := Nat.eq_zero_of_gcd_eq_zero_right h
    subst ha; subst hb
    simp
  · have hc : Nat.Coprime (a / Nat.gcd a b) (b / Nat.gcd a b) :=
      Nat.coprime_div_gcd_div_gcd h
    have ha' : Nat.gcd a b * (a / Nat.gcd a b) = a :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
    have hb' : Nat.gcd a b * (b / Nat.gcd a b) = b :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
    generalize a / Nat.gcd a b = x at *
    generalize b / Nat.gcd a b = y at *
    generalize Nat.gcd a b = g at *
    have e1 : a ^ n = g ^ n * x ^ n := by rw [← mul_pow, ha']
    have e2 : b ^ n = g ^ n * y ^ n := by rw [← mul_pow, hb']
    rw [e1, e2, Nat.gcd_mul_left, Nat.Coprime.pow n n hc]
    simp

theorem gcd_add_two_mul_dvd_three (a b : ℕ) (h : Nat.Coprime a b) : Nat.gcd (a + 2 * b) (2 * a + b) ∣ 3 := by
  have h1 : Nat.gcd (a + 2 * b) (2 * a + b) ∣ a + 2 * b := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (a + 2 * b) (2 * a + b) ∣ 2 * a + b := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (a + 2 * b) (2 * a + b) ∣ 3 * b := by
    have h4 : Nat.gcd (a + 2 * b) (2 * a + b) ∣ 2 * (a + 2 * b) := Dvd.dvd.mul_left h1 2
    have e : 2 * (a + 2 * b) = (2 * a + b) + 3 * b := by ring
    rw [e] at h4
    first
      | exact (Nat.dvd_add_right h2).mp h4
      | exact (Nat.dvd_add_iff_right h2).mpr h4
  have h5 : Nat.gcd (a + 2 * b) (2 * a + b) ∣ 3 * a := by
    have h4 : Nat.gcd (a + 2 * b) (2 * a + b) ∣ 2 * (2 * a + b) := Dvd.dvd.mul_left h2 2
    have e : 2 * (2 * a + b) = (a + 2 * b) + 3 * a := by ring
    rw [e] at h4
    first
      | exact (Nat.dvd_add_right h1).mp h4
      | exact (Nat.dvd_add_iff_right h1).mpr h4
  have h6 := Nat.dvd_gcd h5 h3
  rw [Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one h] at h6
  simpa using h6

theorem gcd_three_mul_add_two_five_mul_add_three (n : ℕ) : Nat.gcd (3 * n + 2) (5 * n + 3) = 1 := by
  have h1 : Nat.gcd (3*n+2) (5*n+3) ∣ 3*n+2 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (3*n+2) (5*n+3) ∣ 5*n+3 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (3*n+2) (5*n+3) ∣ 5*(3*n+2) := Dvd.dvd.mul_left h1 5
  have h4 : Nat.gcd (3*n+2) (5*n+3) ∣ 3*(5*n+3) := Dvd.dvd.mul_left h2 3
  have h5 : 5*(3*n+2) = 3*(5*n+3) + 1 := by ring
  rw [h5] at h3
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h4).mp h3)

theorem two_mul_succ_inverse_mod (n : ℕ) : 2 * (n + 1) ≡ 1 [MOD 2 * n + 1] := by
  have h : 2 * (n + 1) = 1 + (2 * n + 1) * 1 := by ring
  unfold Nat.ModEq
  rw [h]
  exact Nat.add_mul_mod_self_left 1 (2 * n + 1) 1

theorem int_cancel_modeq_of_gcd_one (a b c m : ℤ) (h : a * c ≡ b * c [ZMOD m]) (hc : Int.gcd c m = 1) : a ≡ b [ZMOD m] := by
  have hco : IsCoprime m c := (Int.isCoprime_iff_gcd_eq_one.mpr hc).symm
  have h1 : m ∣ (b - a) * c := by
    have := (Int.modEq_iff_dvd.mp h)
    rw [sub_mul]
    exact this
  exact Int.modEq_iff_dvd.mpr (hco.dvd_of_dvd_mul_right h1)

theorem crt_four_nine (x : ℕ) : (x ≡ 1 [MOD 4] ∧ x ≡ 2 [MOD 9]) ↔ x ≡ 29 [MOD 36] := by
  unfold Nat.ModEq
  constructor
  · rintro ⟨h1, h2⟩
    omega
  · intro h
    constructor <;> omega

theorem ten_pow_six_mul_mod_seven (n : ℕ) : 10 ^ (6 * n) % 7 = 1 := by
  rw [pow_mul, Nat.pow_mod]
  norm_num

theorem two_pow_four_mul_add_one_mod_ten (n : ℕ) : 2 ^ (4 * n + 1) % 10 = 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : 4 * (n + 1) + 1 = (4 * n + 1) + 4 := by ring
    rw [h, pow_add, Nat.mul_mod, ih] <;> norm_num

theorem zmod_eleven_pow_five_cases : ∀ x : ZMod 11, x ^ 5 = 0 ∨ x ^ 5 = 1 ∨ x ^ 5 = -1 := by
  first
  | decide
  | (intro x; fin_cases x <;> decide)
  | (intro x; fin_cases x <;> simp <;> decide)

theorem no_sq_eq_three_zmod_seven : ¬ ∃ x : ZMod 7, x ^ 2 = 3 := by
  rintro ⟨x, hx⟩
  revert x
  decide

theorem no_sq_eq_two_zmod_thirteen : ¬ ∃ x : ZMod 13, x ^ 2 = 2 := by
  decide

theorem orderOf_two_zmod_eleven : orderOf (2 : ZMod 11) = 10 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, ?_⟩
  intro m hm hpos
  interval_cases m <;> decide

theorem sq_mod_sixteen_cases (n : ℤ) : n ^ 2 % 16 = 0 ∨ n ^ 2 % 16 = 1 ∨ n ^ 2 % 16 = 4 ∨ n ^ 2 % 16 = 9 := by
  have h : n^2 % 16 = ((n%16)*(n%16)) % 16 := by rw [pow_two, Int.mul_emod]
  have h0 : 0 ≤ n % 16 := Int.emod_nonneg _ (by norm_num)
  have h1 : n % 16 < 16 := Int.emod_lt_of_pos _ (by norm_num)
  rw [h]
  obtain ⟨r, hr⟩ : ∃ r, r = n % 16 := ⟨_, rfl⟩
  rw [← hr] at h0 h1 ⊢
  interval_cases r <;> omega

theorem sixteen_dvd_odd_pow_four_sub_one (n : ℤ) (h : Odd n) : 16 ∣ n ^ 4 - 1 := by
  obtain ⟨k, hk⟩ := h
  rcases Int.emod_two_eq_zero_or_one k with h2 | h2
  · obtain ⟨m, hm⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    subst hm
    subst hk
    exact ⟨16*m^4 + 16*m^3 + 6*m^2 + m, by ring⟩
  · obtain ⟨m, hm⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    subst hm
    subst hk
    exact ⟨16*m^4 + 48*m^3 + 54*m^2 + 27*m + 5, by ring⟩

theorem eleven_dvd_three_pow_five_mul_sub_one (n : ℕ) : (11 : ℤ) ∣ 3 ^ (5 * n) - 1 := by
  rw [pow_mul]
  have h := sub_dvd_pow_sub_pow ((3:ℤ)^5) 1 n
  rw [one_pow] at h
  exact dvd_trans ⟨22, by norm_num⟩ h

theorem thirteen_dvd_pow_thirteen_sub_self (n : ℤ) : 13 ∣ n ^ 13 - n := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have h : ((n ^ 13 - n : ℤ) : ZMod 13) = 0 := by
    push_cast
    rw [sub_eq_zero]
    exact ZMod.pow_card _
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 13 - n) 13).mp h
  exact_mod_cast h2

theorem seven_dvd_three_pow_add_two_pow (n : ℕ) : 7 ∣ 3 ^ (2 * n + 1) + 2 ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : 3^(2*(n+1)+1) = 9 * 3^(2*n+1) := by ring
    have h2 : 2^(n+1+2) = 2 * 2^(n+2) := by ring
    rw [h1, h2]
    generalize 3^(2*n+1) = a at *
    generalize 2^(n+2) = b at *
    omega

theorem sixtyfour_dvd_nine_pow_sub_eight_mul_sub_one (n : ℕ) : (64 : ℤ) ∣ 9 ^ n - 8 * (n : ℤ) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨9 * k + n, ?_⟩
    push_cast
    rw [pow_succ]
    linarith

theorem twentyfive_dvd_six_pow_sub_five_mul_sub_one (n : ℕ) : (25 : ℤ) ∣ 6 ^ n - 5 * (n : ℤ) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨6 * k + n, ?_⟩
    push_cast
    rw [pow_succ]
    linarith

theorem sum_squares_formula (n : ℕ) : 6 * ∑ i ∈ Finset.range (n + 1), i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem sum_cubes_formula (n : ℕ) : 4 * ∑ i ∈ Finset.range (n + 1), i ^ 3 = (n * (n + 1)) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem odd_sq_add_self_add_one (n : ℕ) : Odd (n ^ 2 + n + 1) := by
  have h : Even (n ^ 2 + n) := by
    have := Nat.even_mul_succ_self n
    have e : n ^ 2 + n = n * (n + 1) := by ring
    rw [e]; exact this
  exact h.add_one

theorem sq_add_sq_add_prod_sq (n : ℤ) : n ^ 2 + (n + 1) ^ 2 + (n * (n + 1)) ^ 2 = (n ^ 2 + n + 1) ^ 2 := by
  ring

theorem brahmagupta_identity (a b c d : ℤ) : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 := by
  ring

theorem pythagorean_parametrization (m n : ℤ) : (m ^ 2 - n ^ 2) ^ 2 + (2 * m * n) ^ 2 = (m ^ 2 + n ^ 2) ^ 2 := by
  ring

theorem prime_eight_sq_add_one_eq_three (p : ℕ) (hp : p.Prime) (h : (8 * p ^ 2 + 1).Prime) : p = 3 := by
  by_contra hne
  have h3 : ¬ 3 ∣ p := by
    intro hd
    exact hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
  have hd : 3 ∣ 8*p^2+1 := by
    have : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases this with h1 | h1
    · obtain ⟨k, hk⟩ : ∃ k, p = 3*k+1 := ⟨p/3, by omega⟩
      subst hk
      exact ⟨24*k^2+16*k+3, by ring⟩
    · obtain ⟨k, hk⟩ : ∃ k, p = 3*k+2 := ⟨p/3, by omega⟩
      subst hk
      exact ⟨24*k^2+32*k+11, by ring⟩
  have h4 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h).mp hd
  have h5 := hp.two_le
  nlinarith

theorem prime_succ_prime_eq_two (p : ℕ) (hp : p.Prime) (h : (p + 1).Prime) : p = 2 := by
  rcases hp.eq_two_or_odd with h2 | hodd
  · exact h2
  · have h1 : 2 ∣ p + 1 := by omega
    have := (Nat.Prime.eq_one_or_self_of_dvd h 2 h1)
    have := hp.one_lt
    omega

theorem prime_pow_sub_one_base_two (a n : ℕ) (ha : 2 ≤ a) (hn : 2 ≤ n) (h : Nat.Prime (a ^ n - 1)) : a = 2 := by
  have hd : a - 1 ∣ a ^ n - 1 := by
    have h1 : 1 ≡ a [MOD a-1] := (Nat.modEq_iff_dvd' (by omega)).mpr dvd_rfl
    have h2 := h1.pow n
    have h3 : 1 ^ n ≤ a ^ n := Nat.pow_le_pow_left (by omega) n
    have := (Nat.modEq_iff_dvd' h3).mp h2
    simpa using this
  have h4 : a < a ^ n := by
    calc a < a * a := by nlinarith
      _ = a ^ 2 := (pow_two a).symm
      _ ≤ a ^ n := Nat.pow_le_pow_right (by omega) hn
  rcases h.eq_one_or_self_of_dvd _ hd with h1 | h1
  · omega
  · omega

theorem not_prime_pow_four_add_sq_add_one (n : ℕ) (hn : 1 < n) : ¬ Nat.Prime (n ^ 4 + n ^ 2 + 1) := by
  intro hp
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h : (k+2)^4 + (k+2)^2 + 1 = (k^2+3*k+3)*(k^2+5*k+7) := by ring
  rw [h] at hp
  rcases Nat.prime_mul_iff.mp hp with ⟨_, h2⟩ | ⟨_, h2⟩
  · nlinarith [sq_nonneg k]
  · nlinarith [sq_nonneg k]

theorem twofortydvd_prime_pow_four_sub_one (p : ℕ) (hp : p.Prime) (h : 5 < p) : (240 : ℤ) ∣ (p : ℤ) ^ 4 - 1 := by
  have h2 : p % 2 ≠ 0 := by
    intro h
    have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h)
    omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  have h5 : p % 5 ≠ 0 := by
    intro h
    have := hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h)
    omega
  have h1 : p^4 % 240 = 1 := by
    rw [Nat.pow_mod]
    have hlt : p % 240 < 240 := Nat.mod_lt _ (by norm_num)
    obtain ⟨r, hr⟩ : ∃ r, r = p % 240 := ⟨_, rfl⟩
    rw [← hr]
    rw [← hr] at hlt
    have a2 : r % 2 ≠ 0 := by omega
    have a3 : r % 3 ≠ 0 := by omega
    have a5 : r % 5 ≠ 0 := by omega
    clear hr h2 h3 h5
    interval_cases r <;> first | (exfalso; omega) | norm_num
  have hk := Nat.div_add_mod (p^4) 240
  rw [h1] at hk
  generalize p^4/240 = q at hk
  refine ⟨(q:ℤ), ?_⟩
  have := congrArg (Nat.cast : ℕ → ℤ) hk
  push_cast at this
  linarith

theorem prime_sum_two_squares_iff_mod_four (p : ℕ) (hp : p.Prime) : (∃ a b : ℕ, a ^ 2 + b ^ 2 = p) ↔ p % 4 ≠ 3 := by
  constructor
  · rintro ⟨a, b, h⟩
    have sq4 : ∀ n : ℕ, n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
      intro n
      have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases this with h | h | h | h <;> simp [pow_two, Nat.mul_mod, h]
    have ha := sq4 a
    have hb := sq4 b
    omega
  · intro h
    haveI := Fact.mk hp
    exact Nat.Prime.sq_add_sq h

theorem exists_prime_gt_mod_four_eq_one (n : ℕ) : ∃ p : ℕ, p.Prime ∧ n < p ∧ p % 4 = 1 := by
  obtain ⟨p, hp, hnp, h⟩ := Nat.exists_prime_gt_modEq_one n (by norm_num : (4:ℕ) ≠ 0)
  refine ⟨p, hp, hnp, ?_⟩
  unfold Nat.ModEq at h
  omega

theorem prime_dvd_prime_pow_eq (p q k : ℕ) (hp : p.Prime) (hq : q.Prime) (h : p ∣ q ^ k) : p = q := by
  exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)

theorem prime_of_factorial_pred_eq_neg_one_zmod (n : ℕ) (hn : 1 < n) (h : ((Nat.factorial (n - 1) : ℕ) : ZMod n) = -1) : n.Prime := by
  exact Nat.prime_of_fac_equiv_neg_one h (by omega)

theorem padicValNat_prime_mul (p n : ℕ) (hp : p.Prime) (hn : n ≠ 0) : padicValNat p (p * n) = padicValNat p n + 1 := by
  have h1 := Nat.factorization_def (p * n) hp
  have h2 := Nat.factorization_def n hp
  have h3 := Nat.factorization_mul hp.ne_zero hn
  have h4 : (p * n).factorization p = n.factorization p + 1 := by
    rw [h3, Finsupp.add_apply, hp.factorization_self, add_comm]
  have e : ∀ m, 0 < m → padicValNat p m = multiplicity p m := by
    intro m hm
    first
      | exact padicValNat_def' hp.ne_one hm
      | exact padicValNat_def hm
      | rfl
      | simp [padicValNat]
  have hpn : 0 < p * n := Nat.mul_pos hp.pos (Nat.pos_of_ne_zero hn)
  rw [e _ hpn, e n (Nat.pos_of_ne_zero hn), ← h1, ← h2]
  exact h4

theorem card_divisors_thirty_six : (Nat.divisors 36).card = 9 := by
  first
    | rfl
    | decide
    | simp
    | norm_num [Nat.divisors]

theorem sum_divisors_twelve : ∑ d ∈ Nat.divisors 12, d = 28 := by
  first
  | decide
  | rfl
  | simp [Nat.divisors, Finset.sum_filter, Finset.sum_range_succ]

theorem sum_divisors_prime_pow_geometric (p k : ℕ) (hp : p.Prime) : (p - 1) * (∑ d ∈ Nat.divisors (p ^ k), d) + 1 = p ^ (k + 1) := by
  rw [Nat.sum_divisors_prime_pow (f := fun d => d) hp]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  have key : ∀ n : ℕ, q * (∑ i ∈ Finset.range n, (q + 1) ^ i) + 1 = (q + 1) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ, mul_add]
      nlinarith [ih]
  have := key (k + 1)
  simpa using this

theorem totient_hundred : Nat.totient 100 = 40 := by
  have h : (100:ℕ) = 2^2 * 5^2 := by norm_num
  rw [h, Nat.totient_mul (by norm_num : Nat.Coprime (2^2) (5^2)),
    Nat.totient_prime_pow Nat.prime_two (by norm_num : 0 < 2),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 5) (by norm_num : 0 < 2)]
  norm_num

theorem five_dvd_fib_five_mul (n : ℕ) : 5 ∣ Nat.fib (5 * n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have e : 5 * (k + 1) = 5 * k + 5 := by ring
    rw [e]
    generalize 5 * k = m at ih ⊢
    have h1 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
    have h3 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
    have h4 : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
    have h5 : Nat.fib (m + 5) = Nat.fib (m + 3) + Nat.fib (m + 4) := Nat.fib_add_two
    omega

theorem coprime_fib_succ (n : ℕ) : Nat.Coprime (Nat.fib n) (Nat.fib (n + 1)) := by
  first
  | exact Nat.fib_coprime_fib_succ n
  | (induction n with
    | zero => simp
    | succ k ih =>
      rw [show k + 1 + 1 = k + 2 from rfl, Nat.fib_add_two]
      exact Nat.coprime_add_self_right.mpr ih.symm)

theorem coprime_sq_add_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a ^ 2) (a + b) := by
  have h1 : Nat.Coprime a (a + b) := by
    unfold Nat.Coprime
    rw [Nat.gcd_self_add_right]
    exact h
  exact Nat.Coprime.pow_left 2 h1

theorem coprime_two_pow_add_one_sub_one (n : ℕ) (hn : 0 < n) : Nat.Coprime (2 ^ n + 1) (2 ^ n - 1) := by
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ n = m + 1 := ⟨2 ^ n - 1, by omega⟩
  have h2 : 2 ∣ 2 ^ n := dvd_pow_self 2 hn.ne'
  have hsub : 2 ^ n - 1 = m := by omega
  rw [hsub, hm]
  rw [hm] at h2
  have hodd : ¬ 2 ∣ m := by omega
  have h1 := Nat.gcd_dvd_left (m + 1 + 1) m
  have h3 := Nat.gcd_dvd_right (m + 1 + 1) m
  have hd : Nat.gcd (m + 1 + 1) m ∣ 2 := by
    have h1' : Nat.gcd (m + 1 + 1) m ∣ m + 2 := h1
    exact (Nat.dvd_add_right h3).mp h1'
  have := (Nat.dvd_prime Nat.prime_two).1 hd
  rcases this with h | h
  · exact h
  · rw [h] at h3
    exact absurd h3 hodd

theorem no_solution_sq_eq_three_sq_add_two : ¬ ∃ x y : ℤ, x ^ 2 = 3 * y ^ 2 + 2 := by
  rintro ⟨x, y, h⟩
  have h2 : (x * x) % 3 = 2 := by
    have : x * x = 3 * y ^ 2 + 2 := by rw [← pow_two]; exact h
    omega
  have h3 : (x * x) % 3 = ((x % 3) * (x % 3)) % 3 := Int.mul_emod x x 3
  have : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases this with h0 | h0 | h0
  · rw [h0] at h3
    omega
  · rw [h0] at h3
    omega
  · rw [h0] at h3
    omega

theorem sum_totient_divisors_twelve : ∑ d ∈ Nat.divisors 12, Nat.totient d = 12 := by
  first
    | exact Nat.sum_totient 12
    | decide
    | rfl

theorem prime_dvd_choose_prime_two (p : ℕ) (hp : p.Prime) (h : 2 < p) : p ∣ Nat.choose p 2 := by
  exact hp.dvd_choose_self (by norm_num) h

theorem perfect_two_pow_mul_mersenne_prime (k : ℕ) (h : Nat.Prime (2 ^ (k + 1) - 1)) : Nat.Perfect (2 ^ k * (2 ^ (k + 1) - 1)) := by
  have hsum : ∑ i ∈ Finset.range (k+1), 2^i = 2^(k+1)-1 := by
    have key : ∀ n, ∑ i ∈ Finset.range n, 2^i + 1 = 2^n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
    have := key (k+1)
    omega
  have hpos : 0 < 2^k * (2^(k+1)-1) := Nat.mul_pos (by positivity) h.pos
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hpos]
  have hcop : Nat.Coprime (2^k) (2^(k+1)-1) := by
    apply Nat.Coprime.pow_left
    rw [Nat.coprime_two_left]
    have h1 : 1 ≤ 2^k := Nat.one_le_two_pow
    have h2 : 2^(k+1) = 2 * 2^k := by ring
    refine ⟨2^k - 1, ?_⟩
    omega
  have hmul := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop
  simp only [ArithmeticFunction.sigma_one_apply] at hmul
  have h2 : ∑ i ∈ Nat.divisors (2^k), i = 2^(k+1)-1 :=
    (Nat.sum_divisors_prime_pow (f := fun i => i) Nat.prime_two).trans hsum
  have h3 : ∑ i ∈ Nat.divisors (2^(k+1)-1), i = (2^(k+1)-1) + 1 :=
    h.sum_divisors (f := fun i => i)
  have h4 : 2^(k+1)-1+1 = 2^(k+1) := Nat.sub_add_cancel Nat.one_le_two_pow
  rw [hmul, h2, h3, h4]
  generalize 2^(k+1)-1 = p
  rw [pow_succ]
  ring

theorem factorial_dvd_prod_consecutive (n k : ℕ) : Nat.factorial k ∣ ∏ i ∈ Finset.range k, (n + i) := by
  rw [← Nat.ascFactorial_eq_prod_range]
  exact Nat.factorial_dvd_ascFactorial n k

theorem twelve_dvd_pow_four_sub_sq (n : ℤ) : 12 ∣ n ^ 4 - n ^ 2 := by
  apply Int.dvd_of_emod_eq_zero
  have h : n % 12 = 0 ∨ n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 3 ∨ n % 12 = 4 ∨ n % 12 = 5 ∨ n % 12 = 6 ∨ n % 12 = 7 ∨ n % 12 = 8 ∨ n % 12 = 9 ∨ n % 12 = 10 ∨ n % 12 = 11 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp [h, pow_succ, Int.sub_emod, Int.mul_emod]

theorem coprime_sq_add_self_add_one_self (n : ℕ) : Nat.Coprime (n ^ 2 + n + 1) n := by
  have hd1 : Nat.gcd (n^2+n+1) n ∣ n^2+n+1 := Nat.gcd_dvd_left _ _
  have hd2 : Nat.gcd (n^2+n+1) n ∣ n := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (n^2+n+1) n ∣ n^2+n := by
    have h := Dvd.dvd.mul_right hd2 (n+1)
    have e : n*(n+1) = n^2+n := by ring
    rwa [e] at h
  have h4 : Nat.gcd (n^2+n+1) n ∣ 1 := (Nat.dvd_add_right h3).mp hd1
  exact Nat.dvd_one.mp h4

theorem int_gcd_self_succ (n : ℤ) : Int.gcd n (n + 1) = 1 := by
  rw [← Int.isCoprime_iff_gcd_eq_one]
  exact ⟨-1, 1, by ring⟩

theorem gcd_self_add_dvd (n k : ℕ) : Nat.gcd n (n + k) ∣ k := by
  have h1 : Nat.gcd n (n + k) ∣ n := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd n (n + k) ∣ n + k := Nat.gcd_dvd_right _ _
  first
    | exact (Nat.dvd_add_right h1).mp h2
    | exact (Nat.dvd_add_iff_right h1).mpr h2
    | exact (Nat.dvd_add_right_iff_of_dvd h1).mp h2
    | (have h3 := Nat.dvd_sub h2 h1
       rwa [Nat.add_sub_cancel_left] at h3)
    | (have h3 := Nat.dvd_sub (Nat.le_add_right n k) h2 h1
       rwa [Nat.add_sub_cancel_left] at h3)

theorem int_gcd_add_sub_dvd_two (a b : ℤ) (h : Int.gcd a b = 1) : (Int.gcd (a + b) (a - b) : ℤ) ∣ 2 := by
  have hc : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr h
  obtain ⟨u, v, huv⟩ := hc
  have h1 : (Int.gcd (a + b) (a - b) : ℤ) ∣ a + b := Int.gcd_dvd_left ..
  have h2 : (Int.gcd (a + b) (a - b) : ℤ) ∣ a - b := Int.gcd_dvd_right ..
  have e : (2:ℤ) = u * ((a + b) + (a - b)) + v * ((a + b) - (a - b)) := by
    linear_combination (-2) * huv
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_add h1 h2) _) (dvd_mul_of_dvd_right (dvd_sub h1 h2) _)

theorem coprime_pow_pow_iff (a b m n : ℕ) (hm : 0 < m) (hn : 0 < n) : Nat.Coprime (a ^ m) (b ^ n) ↔ Nat.Coprime a b := by
  rw [Nat.coprime_pow_left_iff hm, Nat.coprime_pow_right_iff hn]

theorem mul_dvd_of_coprime_of_dvd_of_dvd (a b c : ℕ) (h : Nat.Coprime a b) (ha : a ∣ c) (hb : b ∣ c) : a * b ∣ c := by
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd h ha hb

theorem sq_dvd_sq_iff_dvd_nat (a b : ℕ) : a ^ 2 ∣ b ^ 2 ↔ a ∣ b := by
  first
    | exact Nat.pow_dvd_pow_iff (by norm_num)
    | exact (Nat.pow_dvd_pow_iff (by norm_num : (2:ℕ) ≠ 0))
    | exact pow_dvd_pow_iff (by norm_num)
    | exact ⟨fun h => (Nat.pow_dvd_pow_iff (by norm_num)).mp h, fun h => pow_dvd_pow_of_dvd h 2⟩

theorem sq_ne_sq_add_one_nat (n k : ℕ) (hn : 0 < n) : k ^ 2 ≠ n ^ 2 + 1 := by
  intro h
  rcases Nat.lt_or_ge n k with hk | hk
  · have h1 : (n+1)^2 ≤ k^2 := Nat.pow_le_pow_left hk 2
    have h2 : (n+1)^2 = n^2 + 2*n + 1 := by ring
    omega
  · have h1 : k^2 ≤ n^2 := Nat.pow_le_pow_left hk 2
    omega

theorem mul_succ_ne_sq (n k : ℕ) (hn : 0 < n) : n * (n + 1) ≠ k ^ 2 := by
  intro h
  have h1 : n < k := by
    by_contra hk
    push_neg at hk
    have : k ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hk 2
    nlinarith
  have h2 : k < n + 1 := by
    by_contra hk
    push_neg at hk
    have : (n + 1) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hk 2
    nlinarith
  omega

theorem exists_prime_sq_le_of_not_prime (n : ℕ) (h1 : 1 < n) (h2 : ¬ n.Prime) : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ^ 2 ≤ n := by
  exact ⟨n.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd n, Nat.minFac_sq_le_self (by omega) h2⟩

theorem prime_add_prime_prime_cases (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h : (p + q).Prime) : p = 2 ∨ q = 2 := by
  rcases hp.eq_two_or_odd' with h1 | h1
  · left; exact h1
  rcases hq.eq_two_or_odd' with h2 | h2
  · right; exact h2
  exfalso
  have he : Even (p + q) := h1.add_odd h2
  have h3 := (Nat.Prime.even_iff h).mp he
  have h4 := hp.two_le
  have h5 := hq.two_le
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

theorem prime_sq_add_eight_eq_three (p : ℕ) (hp : p.Prime) (h : (p ^ 2 + 8).Prime) : p = 3 := by
  by_contra hne
  have h3 : ¬ 3 ∣ p := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    exact hne this.symm
  have hmod : p ^ 2 % 3 = 1 := by
    have h0 : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rw [Nat.pow_mod]
    rcases h0 with h0 | h0 <;> simp [h0]
  have hd : 3 ∣ p ^ 2 + 8 := by omega
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h).mp hd
  omega

theorem even_add_of_odd_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) : Even (p + q) := by
  exact Odd.add_odd (hp.odd_of_ne_two hp2) (hq.odd_of_ne_two hq2)

theorem exists_prime_gt_mod_three_eq_one (n : ℕ) : ∃ p : ℕ, p.Prime ∧ n < p ∧ p % 3 = 1 := by
  obtain ⟨p, hp, hn, h⟩ := Nat.exists_prime_gt_modEq_one n (k := 3) (by norm_num)
  have h' : p % 3 = 1 % 3 := h
  exact ⟨p, hp, hn, by omega⟩

theorem prime_dvd_sq_add_sq_of_mod_four_eq_three (p : ℕ) (hp : p.Prime) (h4 : p % 4 = 3) (a b : ℤ) (h : (p : ℤ) ∣ a ^ 2 + b ^ 2) : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  haveI := Fact.mk hp
  have h0 : ((a : ZMod p))^2 + (b : ZMod p)^2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a^2+b^2) p).mpr h
    push_cast at this
    exact this
  have ha : (a : ZMod p) = 0 := by
    by_contra hne
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (x := (b : ZMod p)) (y := (a : ZMod p)) hne
      (by linear_combination h0) h4
  have hb : (b : ZMod p) = 0 := by
    by_contra hne
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (x := (a : ZMod p)) (y := (b : ZMod p)) hne
      (by linear_combination h0) h4
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb⟩

theorem int_modeq_cancel_prime (p : ℕ) (hp : p.Prime) (a b c : ℤ) (hc : ¬ (p : ℤ) ∣ c) (h : a * c ≡ b * c [ZMOD p]) : a ≡ b [ZMOD p] := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h1 := Int.modEq_iff_dvd.mp h
  have h2 : b * c - a * c = (b - a) * c := by ring
  rw [h2] at h1
  rcases hpz.dvd_or_dvd h1 with h3 | h3
  · exact Int.modEq_iff_dvd.mpr h3
  · exact absurd h3 hc

theorem int_mul_pow_prime_sub_two_modeq_one (p : ℕ) (hp : p.Prime) (a : ℤ) (h : ¬ (p : ℤ) ∣ a) : a * a ^ (p - 2) ≡ 1 [ZMOD p] := by
  have hirr : Irreducible (p : ℤ) := (Nat.prime_iff_prime_int.mp hp).irreducible
  have hcop : IsCoprime (p : ℤ) a := (Irreducible.coprime_iff_not_dvd hirr).mpr h
  have key := Int.ModEq.pow_card_sub_one_eq_one hp hcop.symm
  have h2 := hp.two_le
  have e : p - 1 = (p - 2) + 1 := by omega
  rw [e, pow_succ'] at key
  exact key

theorem two_pow_prime_pred_modeq_one (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : 2 ^ (p - 1) ≡ 1 [MOD p] := by
  have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm h)
  have := Nat.ModEq.pow_totient hc
  rwa [Nat.totient_prime hp] at this

theorem crt_five_seven (x : ℕ) : (x ≡ 2 [MOD 5] ∧ x ≡ 3 [MOD 7]) ↔ x ≡ 17 [MOD 35] := by
  unfold Nat.ModEq
  omega

theorem modeq_mul_of_coprime_of_modeq (a b m n : ℕ) (h : Nat.Coprime m n) (h1 : a ≡ b [MOD m]) (h2 : a ≡ b [MOD n]) : a ≡ b [MOD m * n] := by
  exact (Nat.modEq_and_modEq_iff_modEq_mul h).1 ⟨h1, h2⟩

theorem dvd_sum_range_of_odd (p : ℕ) (h : Odd p) : p ∣ ∑ i ∈ Finset.range p, i := by
  obtain ⟨k, hk⟩ := h
  have h2 := Finset.sum_range_id_mul_two p
  have h3 : p - 1 = 2 * k := by omega
  rw [h3] at h2
  exact ⟨k, by nlinarith⟩

theorem exists_div_mod_int (a b : ℤ) (hb : b ≠ 0) : ∃ q r : ℤ, a = b * q + r ∧ 0 ≤ r ∧ r < |b| := by
  refine ⟨a / b, a % b, ?_, Int.emod_nonneg a hb, ?_⟩
  · first
      | (have h := Int.emod_def a b; linarith)
      | (have h := Int.mul_ediv_add_emod a b; linarith)
      | (have h := Int.ediv_add_emod a b; linarith)
      | (have h := Int.emod_add_ediv a b; linarith)
  · rw [Int.abs_eq_natAbs]
    exact Int.emod_lt a hb

theorem odd_eq_sq_sub_sq (n : ℤ) (h : Odd n) : ∃ a b : ℤ, n = a ^ 2 - b ^ 2 := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, k, by rw [hk]; ring⟩

theorem pythagorean_four_dvd_mul (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : 4 ∣ a * b := by
  have sq : ∀ x : ℤ, x % 4 = 0 ∨ x^2 % 16 = 1 ∨ x^2 % 16 = 9 ∨ x^2 % 16 = 4 := by
    intro x
    have h16 : x%16=0 ∨ x%16=1 ∨ x%16=2 ∨ x%16=3 ∨ x%16=4 ∨ x%16=5 ∨ x%16=6 ∨ x%16=7 ∨ x%16=8 ∨ x%16=9 ∨ x%16=10 ∨ x%16=11 ∨ x%16=12 ∨ x%16=13 ∨ x%16=14 ∨ x%16=15 := by omega
    rcases h16 with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
      first
        | (left; omega)
        | (right; norm_num [pow_two, Int.mul_emod, h])
  have sqc : ∀ x : ℤ, x^2 % 16 = 0 ∨ x^2 % 16 = 1 ∨ x^2 % 16 = 4 ∨ x^2 % 16 = 9 := by
    intro x
    have h16 : x%16=0 ∨ x%16=1 ∨ x%16=2 ∨ x%16=3 ∨ x%16=4 ∨ x%16=5 ∨ x%16=6 ∨ x%16=7 ∨ x%16=8 ∨ x%16=9 ∨ x%16=10 ∨ x%16=11 ∨ x%16=12 ∨ x%16=13 ∨ x%16=14 ∨ x%16=15 := by omega
    rcases h16 with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
      norm_num [pow_two, Int.mul_emod, h]
  have ha := sq a
  have hb := sq b
  have hc := sqc c
  have key : a % 4 = 0 ∨ b % 4 = 0 := by
    generalize a^2 = A at ha h
    generalize b^2 = B at hb h
    generalize c^2 = C at hc h
    omega
  rcases key with k | k
  · exact Dvd.dvd.mul_right (by omega) b
  · exact Dvd.dvd.mul_left (by omega) a

theorem three_dvd_fib_four_mul (n : ℕ) : 3 ∣ Nat.fib (4 * n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : Nat.fib (4*k+2) = Nat.fib (4*k) + Nat.fib (4*k+1) := Nat.fib_add_two
    have h2 : Nat.fib (4*k+3) = Nat.fib (4*k+1) + Nat.fib (4*k+2) := Nat.fib_add_two
    have h3 : Nat.fib (4*k+4) = Nat.fib (4*k+2) + Nat.fib (4*k+3) := Nat.fib_add_two
    have h : 4 * (k+1) = 4*k+4 := by ring
    rw [h]
    omega

theorem two_pow_dvd_factorial_two_mul (n : ℕ) : 2 ^ n ∣ Nat.factorial (2 * n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have this : 2*(k+1) = (2*k+1)+1 := by ring
    rw [this, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    have h1 : 2 ∣ (2*k+1+1) := ⟨k+1, by ring⟩
    have h2 := mul_dvd_mul ih h1
    exact h2.trans ⟨2*k+1, by ring⟩

theorem card_filter_dvd_Icc (n d : ℕ) : (Finset.filter (fun k => d ∣ k) (Finset.Icc 1 n)).card = n / d := by
  have h : Finset.Icc 1 n = Finset.Ioc 0 n := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [h]
  exact Nat.Ioc_filter_dvd_card_eq_div n d

theorem card_two_or_three_dvd_hundred : (Finset.filter (fun k => 2 ∣ k ∨ 3 ∣ k) (Finset.Icc 1 100)).card = 67 := by
  first
    | rfl
    | decide
    | simp (config := {decide := true})

theorem lcm_one_to_ten : (Finset.Icc 1 10).lcm id = 2520 := by
  first
    | decide
    | rfl
    | (have h : Finset.Icc 1 10 = ({1,2,3,4,5,6,7,8,9,10} : Finset ℕ) := by decide
       rw [h]
       simp [Finset.lcm_insert, Nat.lcm]
       )

theorem card_primes_below_hundred : ((Finset.range 100).filter Nat.Prime).card = 25 := by
  first
    | decide +kernel
    | decide
    | rfl
    | (simp (config := {decide := true}))

theorem amicable_220_284 : (∑ i ∈ Nat.properDivisors 220, i = 284) ∧ (∑ i ∈ Nat.properDivisors 284, i = 220) := by
  refine ⟨?_, ?_⟩
  · first
      | rfl
      | decide
      | decide +kernel
  · first
      | rfl
      | decide
      | decide +kernel

theorem perfect_six : Nat.Perfect 6 := by
  refine ⟨?_, by norm_num⟩
  first
    | decide
    | rfl
    | (simp [Nat.properDivisors]; decide)

theorem abundant_twelve : 12 < ∑ i ∈ Nat.properDivisors 12, i := by
  first
  | decide
  | (rw [show Nat.properDivisors 12 = {1,2,3,4,6} from by decide]; decide)
  | (rw [show Nat.properDivisors 12 = {1,2,3,4,6} from by rfl]; decide)
  | simp [Nat.properDivisors, Finset.sum_filter, Finset.sum_range_succ]

theorem totient_thirty_six : Nat.totient 36 = 12 := by
  first
  | decide
  | rfl
  | (have h : (36:ℕ) = 4 * 9 := by norm_num
     rw [h, Nat.totient_mul (by norm_num)]
     have h4 : Nat.totient 4 = 2 := by
       have := Nat.totient_prime_pow Nat.prime_two (n := 2) (by norm_num)
       simpa using this
     have h9 : Nat.totient 9 = 6 := by
       have := Nat.totient_prime_pow Nat.prime_three (n := 2) (by norm_num)
       simpa using this
     rw [h4, h9])

theorem totient_two_mul_prime (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : Nat.totient (2 * p) = p - 1 := by
  have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm h)
  rw [Nat.totient_mul hc, Nat.totient_two, Nat.totient_prime hp, one_mul]

theorem gcd_2024_748 : Nat.gcd 2024 748 = 44 := by
  norm_num

theorem lcm_twelve_eighteen : Nat.lcm 12 18 = 36 := by
  decide

theorem primeFactors_threehundred_sixty : Nat.primeFactors 360 = {2, 3, 5} := by
  have h : (360:ℕ) = 2^3 * 3^2 * 5 := by norm_num
  rw [h, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three,
    Nat.Prime.primeFactors (by norm_num : Nat.Prime 5)]
  first | rfl | decide | simp

theorem three_dvd_sum_cubes_iff (a b c : ℤ) : 3 ∣ a ^ 3 + b ^ 3 + c ^ 3 ↔ 3 ∣ a + b + c := by
  have h : ∀ x y z : ZMod 3, (x^3+y^3+z^3 = 0 ↔ x+y+z = 0) := by decide
  have h1 := ZMod.intCast_zmod_eq_zero_iff_dvd (a^3+b^3+c^3) 3
  have h2 := ZMod.intCast_zmod_eq_zero_iff_dvd (a+b+c) 3
  push_cast at h1 h2
  rw [← h1, ← h2]
  exact h _ _ _

theorem six_dvd_sum_cubes_iff (a b c : ℤ) : 6 ∣ a ^ 3 + b ^ 3 + c ^ 3 ↔ 6 ∣ a + b + c := by
  have key : ∀ x : ℤ, 6 ∣ x^3 - x := by
    intro x
    apply Int.dvd_of_emod_eq_zero
    have : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5 := by omega
    rcases this with h | h | h | h | h | h <;>
      simp [pow_succ, Int.sub_emod, Int.mul_emod, h]
  have ha := key a
  have hb := key b
  have hc := key c
  generalize a ^ 3 = A at *
  generalize b ^ 3 = B at *
  generalize c ^ 3 = C at *
  omega

theorem six_dvd_cube_add_five_mul (n : ℤ) : 6 ∣ n ^ 3 + 5 * n := by
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rw [Int.dvd_iff_emod_eq_zero]
  rcases h with h | h | h | h | h | h <;> simp [h, pow_succ, Int.add_emod, Int.mul_emod]

theorem fortyeight_dvd_three_consecutive_evens (n : ℤ) : 48 ∣ (2 * n) * (2 * n + 2) * (2 * n + 4) := by
  have key : (6:ℤ) ∣ n * (n + 1) * (n + 2) := by
    rw [Int.dvd_iff_emod_eq_zero]
    have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
    rcases h with h | h | h | h | h | h <;> simp [h, Int.mul_emod, Int.add_emod]
  have e : (2 * n) * (2 * n + 2) * (2 * n + 4) = 8 * (n * (n + 1) * (n + 2)) := by ring
  rw [e]
  have h2 := mul_dvd_mul_left (8:ℤ) key
  norm_num at h2
  exact h2

theorem sq_ne_five_mul_add_two : ¬ ∃ x y : ℤ, x ^ 2 = 5 * y + 2 := by
  rintro ⟨x, y, h⟩
  have h1 : (x ^ 2) % 5 = 2 := by omega
  have h2 : (x ^ 2) % 5 = ((x % 5) * (x % 5)) % 5 := by
    rw [pow_two, Int.mul_emod]
  have h3 : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  rcases h3 with h3 | h3 | h3 | h3 | h3 <;> rw [h3] at h2 <;> omega

theorem orderOf_three_zmod_seven : orderOf (3 : ZMod 7) = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

theorem exists_sq_eq_neg_one_zmod_five : ∃ x : ZMod 5, x ^ 2 = -1 := by
  exact ⟨2, by decide⟩

theorem seven_pow_mod_six (n : ℕ) : 7 ^ n % 6 = 1 := by
  rw [Nat.pow_mod]
  norm_num

theorem three_pow_mod_four_cases (n : ℕ) : 3 ^ n % 4 = 1 ∨ 3 ^ n % 4 = 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h
    · rw [h]; norm_num
    · rw [h]; norm_num

theorem pow_sub_one_dvd_pow_mul_sub_one (a m n : ℕ) : a ^ m - 1 ∣ a ^ (m * n) - 1 := by
  have key : ∀ k n : ℕ, k ∣ (k+1)^n - 1 := by
    intro k n
    induction n with
    | zero => simp
    | succ n ih =>
      have hpos : 1 ≤ (k+1)^n := Nat.one_le_pow _ _ (Nat.succ_pos k)
      have e : (k+1)^(n+1) - 1 = (k+1)^n * k + ((k+1)^n - 1) := by
        rw [pow_succ, mul_add, mul_one]
        omega
      rw [e]
      exact dvd_add (dvd_mul_left _ _) ih
  rw [pow_mul]
  rcases Nat.eq_zero_or_pos (a^m) with h | h
  · rw [h]
    cases n <;> simp
  · obtain ⟨k, hk⟩ : ∃ k, a^m = k+1 := ⟨a^m-1, by omega⟩
    rw [hk, Nat.add_sub_cancel]
    exact key k n

theorem odd_sq_add_odd_sq_ne_sq (a b c : ℤ) (ha : Odd a) (hb : Odd b) : a ^ 2 + b ^ 2 ≠ c ^ 2 := by
  intro h
  obtain ⟨k, hk⟩ := ha
  obtain ⟨m, hm⟩ := hb
  have h1 : a^2 + b^2 = 4*(k^2+k+m^2+m) + 2 := by
    subst hk; subst hm; ring
  rcases Int.even_or_odd' c with ⟨n, hn | hn⟩
  · have h2 : c^2 = 4*(n^2) := by
      subst hn; ring
    rw [h1, h2] at h
    generalize k^2+k+m^2+m = x at h
    generalize n^2 = y at h
    omega
  · have h2 : c^2 = 4*(n^2+n) + 1 := by
      subst hn; ring
    rw [h1, h2] at h
    generalize k^2+k+m^2+m = x at h
    generalize n^2+n = y at h
    omega

theorem sq_mod_three_eq_one_of_not_dvd (n : ℤ) (h : ¬ (3 : ℤ) ∣ n) : n ^ 2 % 3 = 1 := by
  have h0 : n % 3 ≠ 0 := fun h' => h (Int.dvd_of_emod_eq_zero h')
  have h12 : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rw [pow_two, Int.mul_emod]
  rcases h12 with h1 | h2
  · rw [h1]; norm_num
  · rw [h2]; norm_num

theorem two_pow_mod_three_cases (n : ℕ) : 2 ^ n % 3 = 1 ∨ 2 ^ n % 3 = 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    omega

theorem two_mul_sum_range_succ (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem add_dvd_pow_add_pow_odd (a b : ℤ) (n : ℕ) : a + b ∣ a ^ (2 * n + 1) + b ^ (2 * n + 1) := by
  first
  | exact Odd.add_dvd_pow_add_pow a b (odd_two_mul_add_one n)
  | exact (odd_two_mul_add_one n).add_dvd_pow_add_pow a b

theorem orderOf_two_zmod_thirteen : orderOf (2 : ZMod 13) = 12 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, ?_⟩
  intro m hm hpos
  interval_cases m <;> decide

theorem no_sq_eq_neg_one_zmod_eleven : ¬ ∃ x : ZMod 11, x ^ 2 = -1 := by
  rintro ⟨x, hx⟩
  revert x
  decide

theorem exists_sq_eq_two_zmod_seven : ∃ x : ZMod 7, x ^ 2 = 2 := by
  exact ⟨3, by decide⟩

theorem chicken_mcnugget_three_five (n : ℕ) (h : 8 ≤ n) : ∃ a b : ℕ, 3 * a + 5 * b = n := by
  have key : ∀ k : ℕ, ∃ a b : ℕ, 3 * a + 5 * b = k + 8 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 3
      · interval_cases k
        · exact ⟨1, 1, by norm_num⟩
        · exact ⟨3, 0, by norm_num⟩
        · exact ⟨0, 2, by norm_num⟩
      · obtain ⟨a, b, hab⟩ := ih (k - 3) (by omega)
        exact ⟨a + 1, b, by omega⟩
  obtain ⟨a, b, hab⟩ := key (n - 8)
  exact ⟨a, b, by omega⟩

theorem coprime_succ_sq_add_self_add_one (n : ℕ) : Nat.Coprime (n + 1) (n ^ 2 + n + 1) := by
  have h1 : Nat.gcd (n+1) (n^2+n+1) ∣ n+1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (n+1) (n^2+n+1) ∣ n^2+n+1 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (n+1) (n^2+n+1) ∣ (n+1)*n := Dvd.dvd.mul_right h1 n
  have h4 : n^2+n+1 = (n+1)*n + 1 := by ring
  have h2' : Nat.gcd (n+1) (n^2+n+1) ∣ (n+1)*n + 1 := by
    rw [← h4]; exact h2
  have h5 : Nat.gcd (n+1) (n^2+n+1) ∣ 1 := (Nat.dvd_add_right h3).mp h2'
  exact Nat.dvd_one.mp h5

theorem two_pow_mod_nine_cases (n : ℕ) : 2 ^ n % 9 = 1 ∨ 2 ^ n % 9 = 2 ∨ 2 ^ n % 9 = 4 ∨ 2 ^ n % 9 = 8 ∨ 2 ^ n % 9 = 7 ∨ 2 ^ n % 9 = 5 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    omega

theorem fourth_power_mod_ten_cases (n : ℕ) : n ^ 4 % 10 = 0 ∨ n ^ 4 % 10 = 1 ∨ n ^ 4 % 10 = 5 ∨ n ^ 4 % 10 = 6 := by
  have h : n ^ 4 % 10 = (n % 10) ^ 4 % 10 := Nat.pow_mod n 4 10
  have h2 : n % 10 < 10 := Nat.mod_lt _ (by norm_num)
  rw [h]
  generalize n % 10 = m at h2 ⊢
  interval_cases m <;> first | decide | simp

theorem sq_mod_eleven_cases (n : ℤ) : n ^ 2 % 11 = 0 ∨ n ^ 2 % 11 = 1 ∨ n ^ 2 % 11 = 3 ∨ n ^ 2 % 11 = 4 ∨ n ^ 2 % 11 = 5 ∨ n ^ 2 % 11 = 9 := by
  have key : n ^ 2 % 11 = ((n % 11) * (n % 11)) % 11 := by
    rw [pow_two, Int.mul_emod]
  have h : n % 11 = 0 ∨ n % 11 = 1 ∨ n % 11 = 2 ∨ n % 11 = 3 ∨ n % 11 = 4 ∨ n % 11 = 5 ∨ n % 11 = 6 ∨ n % 11 = 7 ∨ n % 11 = 8 ∨ n % 11 = 9 ∨ n % 11 = 10 := by
    omega
  rw [key]
  rcases h with h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> norm_num

theorem sq_mod_twentyfour_eq_one (n : ℤ) (h2 : ¬ (2 : ℤ) ∣ n) (h3 : ¬ (3 : ℤ) ∣ n) : n ^ 2 % 24 = 1 := by
  have key : n ^ 2 % 24 = ((n % 24) * (n % 24)) % 24 := by
    rw [sq, Int.mul_emod]
  rw [key]
  have h0 : 0 ≤ n % 24 := by omega
  have h1 : n % 24 < 24 := by omega
  obtain ⟨r, hr⟩ : ∃ r, r = n % 24 := ⟨_, rfl⟩
  rw [← hr] at h0 h1 ⊢
  interval_cases r <;> omega

theorem eighty_dvd_pow_four_sub_one (n : ℤ) (h2 : ¬ (2 : ℤ) ∣ n) (h5 : ¬ (5 : ℤ) ∣ n) : (80 : ℤ) ∣ n ^ 4 - 1 := by
  have h : n ^ 4 % 80 = (n % 80) ^ 4 % 80 := by
    simp [pow_succ, Int.mul_emod]
  have h0 : 0 ≤ n % 80 := by omega
  have h1 : n % 80 < 80 := by omega
  have h2' : n % 80 % 2 = 1 := by omega
  have h5' : n % 80 % 5 ≠ 0 := by omega
  generalize n % 80 = r at h h0 h1 h2' h5'
  interval_cases r <;> first | omega | (norm_num at h; omega)

theorem pow_six_mod_seven_of_not_dvd (n : ℤ) (h : ¬ (7 : ℤ) ∣ n) : n ^ 6 % 7 = 1 := by
  have h1 : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by
    omega
  rcases h1 with h1 | h1 | h1 | h1 | h1 | h1
  · have h2 : n ≡ 1 [ZMOD 7] := by unfold Int.ModEq; omega
    have h3 := h2.pow 6
    unfold Int.ModEq at h3
    rw [h3]; norm_num
  · have h2 : n ≡ 2 [ZMOD 7] := by unfold Int.ModEq; omega
    have h3 := h2.pow 6
    unfold Int.ModEq at h3
    rw [h3]; norm_num
  · have h2 : n ≡ 3 [ZMOD 7] := by unfold Int.ModEq; omega
    have h3 := h2.pow 6
    unfold Int.ModEq at h3
    rw [h3]; norm_num
  · have h2 : n ≡ 4 [ZMOD 7] := by unfold Int.ModEq; omega
    have h3 := h2.pow 6
    unfold Int.ModEq at h3
    rw [h3]; norm_num
  · have h2 : n ≡ 5 [ZMOD 7] := by unfold Int.ModEq; omega
    have h3 := h2.pow 6
    unfold Int.ModEq at h3
    rw [h3]; norm_num
  · have h2 : n ≡ 6 [ZMOD 7] := by unfold Int.ModEq; omega
    have h3 := h2.pow 6
    unfold Int.ModEq at h3
    rw [h3]; norm_num

theorem three_dvd_two_pow_add_one_iff (n : ℕ) : 3 ∣ 2 ^ n + 1 ↔ Odd n := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h : 4^k % 3 = 1 := by
      rw [Nat.pow_mod]; norm_num
    have e : 2^(2*k) = 4^k := by
      rw [pow_mul]; norm_num
    rw [e]
    constructor
    · intro hd
      omega
    · intro ho
      exfalso
      rw [Nat.odd_iff] at ho
      omega
  · have h : 4^k % 3 = 1 := by
      rw [Nat.pow_mod]; norm_num
    have e : 2^(2*k+1) = 4^k*2 := by
      rw [pow_succ, pow_mul]; norm_num
    rw [e]
    constructor
    · intro _
      exact ⟨k, rfl⟩
    · intro _
      omega

theorem seven_dvd_two_pow_sub_one_iff (n : ℕ) : 7 ∣ 2 ^ n - 1 ↔ 3 ∣ n := by
  have h8 : (2^3)^(n/3) % 7 = 1 := by
    rw [Nat.pow_mod]; norm_num
  have h : 2^n % 7 = 2^(n%3) % 7 := by
    conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul]
    rw [Nat.mul_mod, h8]
    simp
  have hpos : 1 ≤ 2^n := Nat.one_le_two_pow
  have hc : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hc with h0 | h0 | h0
  · rw [h0] at h
    norm_num at h
    generalize 2^n = x at *
    omega
  · rw [h0] at h
    norm_num at h
    generalize 2^n = x at *
    omega
  · rw [h0] at h
    norm_num at h
    generalize 2^n = x at *
    omega

theorem eq_of_gcd_eq_lcm (a b : ℕ) (h : Nat.gcd a b = Nat.lcm a b) : a = b := by
  have h1 : a ∣ Nat.lcm a b := Nat.dvd_lcm_left a b
  have h2 : b ∣ Nat.lcm a b := Nat.dvd_lcm_right a b
  have h3 : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
  have h4 : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
  rw [← h] at h1 h2
  have ha : Nat.gcd a b = a := Nat.dvd_antisymm h3 h1
  have hb : Nat.gcd a b = b := Nat.dvd_antisymm h4 h2
  exact ha.symm.trans hb

theorem coprime_self_pow_add_one (a n : ℕ) (hn : 0 < n) : Nat.Coprime a (a ^ n + 1) := by
  have h1 : Nat.gcd a (a ^ n + 1) ∣ a := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd a (a ^ n + 1) ∣ a ^ n + 1 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd a (a ^ n + 1) ∣ a ^ n := dvd_pow h1 (by omega)
  have h4 : Nat.gcd a (a ^ n + 1) ∣ 1 := (Nat.dvd_add_right h3).mp h2
  exact Nat.dvd_one.mp h4

theorem eleven_dvd_pow_eleven_sub_self (n : ℤ) : (11 : ℤ) ∣ n ^ 11 - n := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have h : (((n ^ 11 - n : ℤ)) : ZMod 11) = 0 := by
    push_cast
    rw [ZMod.pow_card, sub_self]
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 11 - n) 11).mp h
  exact_mod_cast h2

theorem four_dvd_sq_add_sq_imp_even (a b : ℤ) (h : (4 : ℤ) ∣ a ^ 2 + b ^ 2) : Even a ∧ Even b := by
  have h' : (a ^ 2 + b ^ 2) % 4 = 0 := by omega
  rw [Int.add_emod, pow_two, pow_two, Int.mul_emod a a, Int.mul_emod b b] at h'
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rw [Int.even_iff, Int.even_iff]
  rcases ha with h1 | h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2 | h2 <;>
    rw [h1, h2] at h' <;> first | omega | (exfalso; norm_num at h')

theorem not_eleven_dvd_sq_add_one (n : ℤ) : ¬ (11 : ℤ) ∣ n ^ 2 + 1 := by
  intro h
  have hn : n = 11 * (n / 11) + n % 11 := by omega
  have h0 : 0 ≤ n % 11 := by omega
  have h1 : n % 11 < 11 := by omega
  generalize n / 11 = k at hn
  generalize n % 11 = r at hn h0 h1
  have e : n ^ 2 + 1 = 11 * (11 * k ^ 2 + 2 * k * r) + (r ^ 2 + 1) := by
    subst hn
    ring
  rw [e] at h
  have h2 : (11:ℤ) ∣ r ^ 2 + 1 := (Int.dvd_add_right (dvd_mul_right 11 _)).mp h
  interval_cases r <;> omega

theorem linear_congruence_seven_mul_mod_ten (x : ℤ) : 7 * x ≡ 1 [ZMOD 10] ↔ x ≡ 3 [ZMOD 10] := by
  unfold Int.ModEq
  omega

theorem sq_modeq_one_mod_eight_iff_odd (x : ℤ) : x ^ 2 ≡ 1 [ZMOD 8] ↔ Odd x := by
  have key : x^2 % 8 = (x%8)^2 % 8 := by
    rw [pow_two, pow_two, Int.mul_emod]
  have h8 : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by
    omega
  unfold Int.ModEq
  rw [Int.odd_iff]
  constructor
  · intro h
    rcases h8 with h|h|h|h|h|h|h|h <;> rw [h] at key <;> norm_num at key <;> omega
  · intro h
    have h' : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
    rcases h' with h|h|h|h <;> rw [h] at key <;> norm_num at key <;> omega

theorem sq_modeq_one_mod_fifteen_iff (x : ℤ) : x ^ 2 ≡ 1 [ZMOD 15] ↔ (x ≡ 1 [ZMOD 15] ∨ x ≡ 4 [ZMOD 15] ∨ x ≡ 11 [ZMOD 15] ∨ x ≡ 14 [ZMOD 15]) := by
  unfold Int.ModEq
  rw [pow_two, Int.mul_emod]
  have h : x % 15 = 0 ∨ x % 15 = 1 ∨ x % 15 = 2 ∨ x % 15 = 3 ∨ x % 15 = 4 ∨ x % 15 = 5 ∨ x % 15 = 6 ∨ x % 15 = 7 ∨ x % 15 = 8 ∨ x % 15 = 9 ∨ x % 15 = 10 ∨ x % 15 = 11 ∨ x % 15 = 12 ∨ x % 15 = 13 ∨ x % 15 = 14 := by omega
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> simp [h]

theorem prime_cube_add_cube_eq_two (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (h : (a ^ 3 + b ^ 3).Prime) : a = 1 ∧ b = 1 := by
  have hd : a + b ∣ a ^ 3 + b ^ 3 := Odd.nat_add_dvd_pow_add_pow a b (by decide)
  rcases (Nat.dvd_prime h).1 hd with h1 | h1
  · omega
  · have ha3 : a ≤ a ^ 3 := Nat.le_self_pow (by norm_num) a
    have hb3 : b ≤ b ^ 3 := Nat.le_self_pow (by norm_num) b
    have e1 : a ^ 3 = a := by omega
    have e2 : b ^ 3 = b := by omega
    constructor
    · by_contra hne
      have h2 : 2 ≤ a := by omega
      have h4 : 2 ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left h2 2
      have : a ^ 3 = a * a ^ 2 := by ring
      nlinarith
    · by_contra hne
      have h2 : 2 ≤ b := by omega
      have h4 : 2 ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left h2 2
      have : b ^ 3 = b * b ^ 2 := by ring
      nlinarith

theorem three_pow_twenty_mod_hundred : 3 ^ 20 % 100 = 1 := by
  norm_num

theorem three_pow_hundred_mod_seven : 3 ^ 100 % 7 = 4 := by
  norm_num

theorem two_pow_2024_mod_ten : 2 ^ 2024 % 10 = 6 := by
  have h : ∀ k : ℕ, (2 ^ 4) ^ (k + 1) % 10 = 6 := by
    intro k
    induction k with
    | zero => norm_num
    | succ n ih =>
      have ih' := ih
      rw [pow_succ]
      omega
  rw [show (2024 : ℕ) = 4 * (505 + 1) by norm_num, pow_mul]
  exact h 505

theorem ten_dvd_factorial_of_five_le (n : ℕ) (h : 5 ≤ n) : 10 ∣ Nat.factorial n := by
  have h1 : (5:ℕ).factorial ∣ n.factorial := Nat.factorial_dvd_factorial h
  have h2 : 10 ∣ (5:ℕ).factorial := ⟨12, by decide⟩
  exact dvd_trans h2 h1

theorem three_dvd_mul_add_two_add_four (n : ℕ) : 3 ∣ n * (n + 2) * (n + 4) := by
  obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, n = 3*k ∨ n = 3*k+1 ∨ n = 3*k+2 := ⟨n/3, by omega⟩
  · exact ⟨k*(3*k+2)*(3*k+4), by ring⟩
  · exact ⟨(3*k+1)*(k+1)*(3*k+5), by ring⟩
  · exact ⟨(3*k+2)*(3*k+4)*(k+2), by ring⟩

theorem six_dvd_cube_add_eleven_mul (n : ℤ) : 6 ∣ n ^ 3 + 11 * n := by
  apply Int.dvd_of_emod_eq_zero
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;>
  simp [pow_succ, Int.add_emod, Int.mul_emod, h]

theorem prime_dvd_two_pow_sub_two (p : ℕ) (hp : p.Prime) : p ∣ 2 ^ p - 2 := by
  haveI := Fact.mk hp
  have h2 : 2 ≤ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp.one_lt.le
  have h : (2 : ZMod p) ^ p = 2 := ZMod.pow_card 2
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h2]
  push_cast
  rw [h]
  simp

theorem prime_ne_sq (p a : ℕ) (hp : p.Prime) : a ^ 2 ≠ p := by
  intro h
  have hd : a ∣ p := ⟨a, by rw [← h]; ring⟩
  have h2 := hp.two_le
  rcases hp.eq_one_or_self_of_dvd a hd with h1 | h1
  · rw [h1] at h
    norm_num at h
    omega
  · rw [h1] at h
    nlinarith

theorem divisors_twenty_eight : Nat.divisors 28 = {1, 2, 4, 7, 14, 28} := by
  first
    | decide
    | rfl
    | simp
    | decide +kernel

theorem card_divisors_hundred : (Nat.divisors 100).card = 9 := by
  first
    | decide
    | rfl
    | (simp [Nat.divisors]; decide)

theorem squarefree_thirty_not_twelve : Squarefree 30 ∧ ¬ Squarefree 12 := by
  constructor
  · intro x hx
    have h1 : x * x ≤ 30 := Nat.le_of_dvd (by norm_num) hx
    have h2 : x ≤ 5 := by nlinarith
    interval_cases x <;> first | exact isUnit_one | (exfalso; revert hx; decide)
  · intro h
    have h3 := h 2 (by decide)
    have := Nat.isUnit_iff.mp h3
    omega

theorem minFac_ninety_one : Nat.minFac 91 = 7 := by
  first
  | norm_num
  | decide
  | rfl

theorem factorization_threehundred_sixty_two : (Nat.factorization 360) 2 = 3 := by
  rw [Nat.factorization_def _ Nat.prime_two]
  have h : (360:ℕ) = 2^3 * 45 := by norm_num
  rw [h, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by norm_num)]

theorem prime_seven_thousand_nine_hundred_nineteen : Nat.Prime 7919 := by
  norm_num

theorem not_prime_thousand_and_one : ¬ Nat.Prime 1001 := by
  intro h
  have := h.eq_one_or_self_of_dvd 7 (by norm_num)
  omega

theorem totient_one_thousand : Nat.totient 1000 = 400 := by
  have h : (1000:ℕ) = 2^3 * 5^3 := by norm_num
  rw [h, Nat.totient_mul (by first | norm_num | decide),
    Nat.totient_prime_pow (by norm_num) (by norm_num),
    Nat.totient_prime_pow (by norm_num) (by norm_num)]
  norm_num

theorem int_gcd_mul_add_eq_one_of_coprime (a b : ℤ) (h : Int.gcd a b = 1) : Int.gcd (a * b) (a + b) = 1 := by
  have h1 : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr h
  obtain ⟨u, v, huv⟩ := h1
  have h2 : IsCoprime a (a+b) := ⟨u-v, v, by linear_combination huv⟩
  have h3 : IsCoprime b (a+b) := ⟨v-u, u, by linear_combination huv⟩
  exact Int.isCoprime_iff_gcd_eq_one.mp (h2.mul_left h3)

theorem dvd_succ_pow_sub_one (n k : ℕ) : (n : ℤ) ∣ ((n : ℤ) + 1) ^ k - 1 := by
  have h := sub_dvd_pow_sub_pow ((n:ℤ)+1) 1 k
  rw [add_sub_cancel_right, one_pow] at h
  exact h

theorem sum_divisors_thirty_six : ∑ d ∈ Nat.divisors 36, d = 91 := by
  first
    | decide
    | rfl
    | simp (config := {decide := true}) [Nat.divisors, Finset.sum_filter, Finset.sum_Ico_succ_top]

theorem no_int_sq_eq_seven_mul_add_three : ¬ ∃ x y : ℤ, x ^ 2 = 7 * y + 3 := by
  rintro ⟨x, y, h⟩
  have h1 : x ^ 2 % 7 = 3 := by omega
  have h2 : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
  rcases h2 with h | h | h | h | h | h | h <;>
  simp [pow_two, Int.mul_emod, h] at h1

theorem zmod_seven_pow_seven (x : ZMod 7) : x ^ 7 = x := by
  revert x
  decide

end NumberTheory
