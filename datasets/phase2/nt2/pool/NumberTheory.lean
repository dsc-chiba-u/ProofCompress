import Mathlib

namespace NumberTheory

theorem six_dvd_cube_sub_self (n : ℤ) : 6 ∣ n ^ 3 - n := by
  apply Int.dvd_of_emod_eq_zero
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;>
    simp [h, pow_succ, Int.sub_emod, Int.mul_emod]

theorem thirty_dvd_fifth_power_sub_self (n : ℤ) : 30 ∣ n ^ 5 - n := by
  have h2 : (2:ℤ) ∣ n ^ 5 - n := by
    rw [Int.dvd_iff_emod_eq_zero]
    have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases h with h | h <;> simp [pow_succ, Int.sub_emod, Int.mul_emod, h]
  have h3 : (3:ℤ) ∣ n ^ 5 - n := by
    rw [Int.dvd_iff_emod_eq_zero]
    have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases h with h | h | h <;> simp [pow_succ, Int.sub_emod, Int.mul_emod, h]
  have h5 : (5:ℤ) ∣ n ^ 5 - n := by
    rw [Int.dvd_iff_emod_eq_zero]
    have h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases h with h | h | h | h | h <;> simp [pow_succ, Int.sub_emod, Int.mul_emod, h]
  generalize n ^ 5 - n = x at h2 h3 h5 ⊢
  omega

theorem sq_emod_four_zero_or_one (n : ℤ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]

theorem odd_sq_sub_one_dvd_eight (n : ℤ) (h : Odd n) : 8 ∣ n ^ 2 - 1 := by
  obtain ⟨k, hk⟩ := h
  subst hk
  rcases Int.even_or_odd' k with ⟨m, hm | hm⟩
  · subst hm
    exact ⟨m*(2*m+1), by ring⟩
  · subst hm
    exact ⟨(2*m+1)*(m+1), by ring⟩

theorem coprime_self_succ (n : ℕ) : Nat.Coprime n (n + 1) := by
  first
    | exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n))
    | simp
    | exact (Nat.coprime_succ_self n).symm
    | (show Nat.gcd n (n+1) = 1
       simp)

theorem gcd_two_mul_add_one_self (n : ℕ) : Nat.gcd (2 * n + 1) n = 1 := by
  have h1 : Nat.gcd (2 * n + 1) n ∣ 2 * n + 1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (2 * n + 1) n ∣ n := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (2 * n + 1) n ∣ 2 * n := Dvd.dvd.mul_left h2 2
  have h4 : Nat.gcd (2 * n + 1) n ∣ 1 := (Nat.dvd_add_right h3).mp h1
  exact Nat.dvd_one.mp h4

theorem prime_dvd_of_dvd_sq (p a : ℕ) (hp : Nat.Prime p) (h : p ∣ a ^ 2) : p ∣ a := by
  exact hp.dvd_of_dvd_pow h

theorem prime_ne_two_odd (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : p % 2 = 1 := by
  have h2 : p % 2 = 0 ∨ p % 2 = 1 := by omega
  rcases h2 with h2 | h2
  · have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h2
    rcases hp.eq_one_or_self_of_dvd 2 hd with h3 | h3
    · omega
    · omega
  · exact h2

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

theorem exists_inverse_mod_of_coprime (a n : ℕ) (h : Nat.Coprime a n) : ∃ x : ℕ, a * x ≡ 1 [MOD n] := by
  by_cases h0 : n = 0
  · subst h0
    have : a = 1 := by simpa [Nat.Coprime] using h
    subst this
    exact ⟨1, rfl⟩
  · have : NeZero n := ⟨h0⟩
    refine ⟨ZMod.val ((((ZMod.unitOfCoprime a h)⁻¹ : (ZMod n)ˣ)) : ZMod n), ?_⟩
    have h3 : (a : ZMod n) * (((ZMod.unitOfCoprime a h)⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := by
      have := Units.mul_inv (ZMod.unitOfCoprime a h)
      rwa [ZMod.coe_unitOfCoprime] at this
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, h3, Nat.cast_one]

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

theorem not_prime_pow_four_add_four (n : ℕ) (h : 1 < n) : ¬ Nat.Prime (n ^ 4 + 4) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have e : (k + 1) ^ 4 + 4 = (k ^ 2 + 4 * k + 5) * (k ^ 2 + 1) := by ring
  intro hp
  rw [e] at hp
  rcases hp.eq_one_or_self_of_dvd (k ^ 2 + 1) (Dvd.intro_left _ rfl) with h1 | h1
  · nlinarith
  · have : 0 < (k ^ 2 + 4 * k + 4) * (k ^ 2 + 1) := by positivity
    nlinarith

theorem sum_properDivisors_28 : ∑ i ∈ Nat.properDivisors 28, i = 28 := by
  first
    | decide
    | rfl
    | simp [Nat.properDivisors, Finset.sum_filter, Finset.sum_Ico_succ_top]

theorem card_divisors_12 : (Nat.divisors 12).card = 6 := by
  decide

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

theorem seven_dvd_sq_add_sq (x y : ℤ) (h : (7 : ℤ) ∣ x ^ 2 + y ^ 2) : (7 : ℤ) ∣ x ∧ (7 : ℤ) ∣ y := by
  have h1 : (x^2+y^2) % 7 = 0 := Int.emod_eq_zero_of_dvd h
  rw [Int.add_emod, pow_two, pow_two, Int.mul_emod x x, Int.mul_emod y y] at h1
  rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero]
  have hx : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
  have hy : y % 7 = 0 ∨ y % 7 = 1 ∨ y % 7 = 2 ∨ y % 7 = 3 ∨ y % 7 = 4 ∨ y % 7 = 5 ∨ y % 7 = 6 := by omega
  rcases hx with hx | hx | hx | hx | hx | hx | hx <;>
  rcases hy with hy | hy | hy | hy | hy | hy | hy <;>
  rw [hx, hy] at h1 <;> first | omega | (constructor <;> assumption) | (exfalso; revert h1; decide)

theorem three_pow_mod_four (n : ℕ) : 3 ^ n % 4 = 1 ∨ 3 ^ n % 4 = 3 := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> norm_num

theorem seven_dvd_eight_pow_sub_one (n : ℕ) : (7 : ℤ) ∣ 8 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨8 * k + 1, ?_⟩
    have h : (8:ℤ)^n = 7*k+1 := by linarith
    rw [pow_succ, h]
    ring

theorem dvd_133_eleven_twelve (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    have h1 : (11:ℕ)^(n+1+2) = 11 * 11^(n+2) := by ring
    have h2 : (12:ℕ)^(2*(n+1)+1) = 144 * 12^(2*n+1) := by ring
    rw [h1, h2]
    exact ⟨11*k + 12^(2*n+1), by linarith⟩

theorem exists_bezout_int_gcd (a b : ℤ) : ∃ x y : ℤ, a * x + b * y = (Int.gcd a b : ℤ) := by
  exact ⟨Int.gcdA a b, Int.gcdB a b, (Int.gcd_eq_gcd_ab a b).symm⟩

theorem coprime_exists_bezout_one (a b : ℕ) (h : Nat.Coprime a b) : ∃ x y : ℤ, (a : ℤ) * x + (b : ℤ) * y = 1 := by
  refine ⟨Nat.gcdA a b, Nat.gcdB a b, ?_⟩
  have h1 := Nat.gcd_eq_gcd_ab a b
  have h2 : Nat.gcd a b = 1 := h
  rw [h2] at h1
  simpa using h1.symm

theorem gcd_dvd_lcm_nat (a b : ℕ) : Nat.gcd a b ∣ Nat.lcm a b := by
  exact dvd_trans (Nat.gcd_dvd_left a b) (Nat.dvd_lcm_left a b)

theorem coprime_mul_dvd_of_dvd_of_dvd_nat (a b c : ℕ) (h : Nat.Coprime a b) (ha : a ∣ c) (hb : b ∣ c) : a * b ∣ c := by
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd h ha hb

theorem freshman_dream_modEq_prime (p : ℕ) (hp : Nat.Prime p) (a b : ℕ) : (a + b) ^ p ≡ a ^ p + b ^ p [MOD p] := by
  have := Fact.mk hp
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  first
    | exact add_pow_char (p := p) (a : ZMod p) (b : ZMod p)
    | exact add_pow_char (ZMod p) (a : ZMod p) (b : ZMod p)

theorem prime_dvd_prime_eq (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ∣ q) : p = q := by
  rcases (Nat.dvd_prime hq).mp h with h1 | h1
  · exact absurd (h1 ▸ hp) Nat.not_prime_one
  · exact h1

theorem prime_sq_mod_24 (p : ℕ) (hp : Nat.Prime p) (h : 5 ≤ p) : p ^ 2 % 24 = 1 := by
  have h2 : p % 2 ≠ 0 := by
    intro h0
    have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    omega
  have h3 : p % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    omega
  rw [Nat.pow_mod]
  have hlt : p % 24 < 24 := Nat.mod_lt _ (by norm_num)
  interval_cases hx : p % 24 <;> first | omega | norm_num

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

theorem odd_dvd_sum_range (n : ℕ) (h : Odd n) : n ∣ ∑ i ∈ Finset.range n, i := by
  obtain ⟨k, hk⟩ := h
  subst hk
  have h1 := Finset.sum_range_id_mul_two (2*k+1)
  have h2 : 2*k+1-1 = 2*k := by omega
  rw [h2] at h1
  refine ⟨k, ?_⟩
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by norm_num)
  rw [h1]
  ring

theorem sq_modEq_prime_cases (p : ℕ) (hp : Nat.Prime p) (a b : ℤ) (h : a ^ 2 ≡ b ^ 2 [ZMOD (p : ℤ)]) : a ≡ b [ZMOD (p : ℤ)] ∨ a ≡ -b [ZMOD (p : ℤ)] := by
  have hp' : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have h1 : (p:ℤ) ∣ b^2 - a^2 := (Int.modEq_iff_dvd).mp h
  have h2 : (p:ℤ) ∣ (b - a) * (b + a) := by
    have : (b-a)*(b+a) = b^2 - a^2 := by ring
    rw [this]; exact h1
  rcases hp'.dvd_or_dvd h2 with h3 | h3
  · left
    exact (Int.modEq_iff_dvd).mpr h3
  · right
    apply (Int.modEq_iff_dvd).mpr
    have : -b - a = -(b + a) := by ring
    rw [this]
    exact (dvd_neg).mpr h3

theorem zmod_sq_eq_one_cases (p : ℕ) [Fact (Nat.Prime p)] (x : ZMod p) (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  have h1 : (x - 1) * (x + 1) = 0 := by
    calc (x - 1) * (x + 1) = x ^ 2 - 1 := by ring
      _ = 0 := by rw [h]; ring
  rcases mul_eq_zero.mp h1 with h2 | h2
  · left
    exact sub_eq_zero.mp h2
  · right
    exact eq_neg_of_add_eq_zero_left h2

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

theorem factorial_add_not_prime (n k : ℕ) (h2 : 2 ≤ k) (hk : k ≤ n + 1) : ¬ Nat.Prime (Nat.factorial (n + 1) + k) := by
  intro hp
  have hd : k ∣ Nat.factorial (n + 1) + k :=
    Nat.dvd_add (Nat.dvd_factorial (by omega) hk) dvd_rfl
  rcases hp.eq_one_or_self_of_dvd k hd with h | h
  · omega
  · have := Nat.factorial_pos (n + 1)
    omega

theorem gcd_mul_of_coprime_nat (k m n : ℕ) (h : Nat.Coprime m n) : Nat.gcd k (m * n) = Nat.gcd k m * Nat.gcd k n := by
  first
    | exact Nat.Coprime.gcd_mul k h
    | simpa using Nat.Coprime.gcd_mul k h

theorem lcm_eq_mul_of_coprime_nat (a b : ℕ) (h : Nat.Coprime a b) : Nat.lcm a b = a * b := by
  first
  | exact Nat.Coprime.lcm_eq_mul h
  | (have h2 := Nat.gcd_mul_lcm a b
     rw [Nat.Coprime.gcd_eq_one h] at h2
     simpa using h2)

theorem gcd_mul_right_cancel_nat (a b c : ℕ) : Nat.gcd (a * c) (b * c) = Nat.gcd a b * c := by
  exact Nat.gcd_mul_right a c b

theorem fermat_little_int_modEq (p : ℕ) (hp : Nat.Prime p) (a : ℤ) : a ^ p ≡ a [ZMOD (p : ℤ)] := by
  haveI := Fact.mk hp
  have h : ((a ^ p : ℤ) : ZMod p) = ((a : ℤ) : ZMod p) := by
    push_cast
    exact ZMod.pow_card _
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mp h

theorem nine_dvd_three_consecutive_cubes (n : ℤ) : 9 ∣ n ^ 3 + (n + 1) ^ 3 + (n + 2) ^ 3 := by
  apply Int.dvd_of_emod_eq_zero
  have h : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 6 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
  rcases h with h | h | h | h | h | h | h | h | h <;>
    simp [pow_succ, Int.add_emod, Int.mul_emod, h]

theorem twentyfour_dvd_four_consecutive_product (n : ℕ) : 24 ∣ n * (n + 1) * (n + 2) * (n + 3) := by
  apply Nat.dvd_of_mod_eq_zero
  have h : n % 24 < 24 := Nat.mod_lt _ (by norm_num)
  have e : n * (n + 1) * (n + 2) * (n + 3) % 24
      = (n % 24) * ((n % 24 + 1) % 24) * ((n % 24 + 2) % 24) * ((n % 24 + 3) % 24) % 24 := by
    simp [Nat.mul_mod, Nat.add_mod]
  rw [e]
  generalize n % 24 = k at h ⊢
  interval_cases k <;> rfl

theorem gcd_self_add_two_dvd_two (a : ℕ) : Nat.gcd a (a + 2) ∣ 2 := by
  have h : Nat.gcd a (a + 2) ∣ a := Nat.gcd_dvd_left a (a + 2)
  have h2 : Nat.gcd a (a + 2) ∣ a + 2 := Nat.gcd_dvd_right a (a + 2)
  first
    | exact (Nat.dvd_add_right h).mp h2
    | (have h3 := Nat.dvd_sub h2 h; simpa using h3)
    | (have h3 := Nat.dvd_sub (by omega) h2 h; simpa using h3)
    | exact (Nat.dvd_add_iff_right h).mpr h2

theorem gcd_eq_of_modEq_nat (a b n : ℕ) (h : a ≡ b [MOD n]) : Nat.gcd a n = Nat.gcd b n := by
  first
  | exact h.gcd_eq
  | (unfold Nat.ModEq at h
     rw [Nat.gcd_comm a n, Nat.gcd_comm b n, Nat.gcd_rec n a, Nat.gcd_rec n b, h])

theorem prime_dvd_not_dvd_succ (p n : ℕ) (hp : Nat.Prime p) (h : p ∣ n) : ¬ p ∣ n + 1 := by
  intro h2
  have h3 : p ∣ 1 := by
    first
      | exact (Nat.dvd_add_right h).mp h2
      | exact (Nat.dvd_add_iff_right h).mpr h2
      | exact (Nat.dvd_add_right_iff_of_dvd h).mp h2
      | omega
  have := Nat.le_of_dvd (by norm_num) h3
  have := hp.one_lt
  omega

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

theorem gcd_two_pow_sub_one (m n : ℕ) : Nat.gcd (2 ^ m - 1) (2 ^ n - 1) = 2 ^ (Nat.gcd m n) - 1 := by
  refine Nat.gcd.induction (P := fun m n => Nat.gcd (2^m-1) (2^n-1) = 2^(Nat.gcd m n)-1) m n ?_ ?_
  · intro n
    simp
  · intro m n hm ih
    have ih' : Nat.gcd (2^(n%m)-1) (2^m-1) = 2^(Nat.gcd (n%m) m)-1 := ih
    have h1 : 2^m ≡ 1 [MOD 2^m-1] := by
      have : 1 ≤ 2^m := Nat.one_le_two_pow
      exact ((Nat.modEq_iff_dvd' this).mpr dvd_rfl).symm
    have h2 : 2^n ≡ 2^(n%m) [MOD 2^m-1] := by
      calc 2^n = (2^m)^(n/m) * 2^(n%m) := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
        _ ≡ 1^(n/m) * 2^(n%m) [MOD 2^m-1] := (h1.pow _).mul_right _
        _ = 2^(n%m) := by simp
    have h3 : 2^n - 1 ≡ 2^(n%m) - 1 [MOD 2^m-1] := by
      apply Nat.ModEq.add_right_cancel' 1
      rwa [Nat.sub_add_cancel Nat.one_le_two_pow, Nat.sub_add_cancel Nat.one_le_two_pow]
    show Nat.gcd (2^m-1) (2^n-1) = 2^(Nat.gcd m n)-1
    rw [Nat.gcd_comm (2^m-1) (2^n-1), h3.gcd_eq, ih', Nat.gcd_rec m n]

theorem coprime_fib_succ (n : ℕ) : Nat.Coprime (Nat.fib n) (Nat.fib (n + 1)) := by
  first
  | exact Nat.fib_coprime_fib_succ n
  | (induction n with
     | zero => simp
     | succ k ih =>
       rw [Nat.fib_add_two]
       exact Nat.coprime_add_self_right.mpr ih.symm)

theorem int_sq_emod_three (n : ℤ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rw [pow_two, Int.mul_emod]
  rcases h with h | h | h <;> rw [h] <;> norm_num

theorem odd_int_sq_emod_eight (n : ℤ) (h : Odd n) : n ^ 2 % 8 = 1 := by
  obtain ⟨k, hk⟩ := h
  rcases Int.even_or_odd' k with ⟨m, hm | hm⟩
  · have h1 : n ^ 2 = 8 * (2 * m ^ 2 + m) + 1 := by
      subst hk
      subst hm
      ring
    rw [h1]
    generalize 2 * m ^ 2 + m = q
    omega
  · have h1 : n ^ 2 = 8 * (2 * m ^ 2 + 3 * m + 1) + 1 := by
      subst hk
      subst hm
      ring
    rw [h1]
    generalize 2 * m ^ 2 + 3 * m + 1 = q
    omega

theorem sq_sub_sq_emod_four_ne_two (x y : ℤ) : (x ^ 2 - y ^ 2) % 4 ≠ 2 := by
  have key : ∀ z : ℤ, z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := by
    intro z
    have hz : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
    rw [pow_two, Int.mul_emod]
    rcases hz with h | h | h | h <;> rw [h] <;> norm_num
  have hx := key x
  have hy := key y
  generalize x ^ 2 = a at *
  generalize y ^ 2 = b at *
  omega

theorem coprime_pow_pow_of_coprime_nat (a b m n : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a ^ m) (b ^ n) := by
  exact Nat.Coprime.pow m n h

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

theorem totient_prime_sq (p : ℕ) (hp : Nat.Prime p) : Nat.totient (p ^ 2) = p * (p - 1) := by
  rw [Nat.totient_prime_pow hp (by norm_num)]
  simp

theorem euler_theorem_modEq_nat (a n : ℕ) (h : Nat.Coprime a n) : a ^ Nat.totient n ≡ 1 [MOD n] := by
  exact Nat.ModEq.pow_totient h

theorem prime_dvd_two_pow_sub_two (p : ℕ) (hp : Nat.Prime p) : (p : ℤ) ∣ 2 ^ p - 2 := by
  haveI := Fact.mk hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card, sub_self]

theorem card_divisors_prime_pow_eq (p k : ℕ) (hp : Nat.Prime p) : (Nat.divisors (p ^ k)).card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

theorem sum_divisors_prime_sq (p : ℕ) (hp : Nat.Prime p) : ∑ d ∈ Nat.divisors (p ^ 2), d = 1 + p + p ^ 2 := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp [Finset.sum_range_succ] <;> ring

theorem perfect_496 : Nat.Perfect 496 := by
  rw [Nat.perfect_iff_sum_properDivisors (by norm_num)]
  decide +kernel

theorem modEq_mul_of_coprime_of_modEq_both (a b m n : ℕ) (h : Nat.Coprime m n) (h1 : a ≡ b [MOD m]) (h2 : a ≡ b [MOD n]) : a ≡ b [MOD m * n] := by
  first
  | exact (Nat.modEq_and_modEq_iff_modEq_mul h).1 ⟨h1, h2⟩
  | exact ((Nat.modEq_iff_dvd).2 (IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.2 h) ((Nat.modEq_iff_dvd).1 h1) ((Nat.modEq_iff_dvd).1 h2))) |> fun x => by push_cast at x; exact x

theorem prime_dvd_sq_add_one_cases (p : ℕ) (hp : Nat.Prime p) (n : ℤ) (h : (p : ℤ) ∣ n ^ 2 + 1) : p = 2 ∨ p % 4 = 1 := by
  rcases hp.eq_two_or_odd with h2 | h2
  · left; exact h2
  · right
    haveI := Fact.mk hp
    have h0 : ((n^2+1 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    push_cast at h0
    have hsq : IsSquare (-1 : ZMod p) := ⟨(n : ZMod p), by linear_combination (-1 : ZMod p) * h0⟩
    have := ZMod.exists_sq_eq_neg_one_iff.mp hsq
    omega

theorem exists_prime_gt_modEq_one_nat (n k : ℕ) (hk : k ≠ 0) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≡ 1 [MOD k] := by
  exact Nat.exists_prime_gt_modEq_one n hk

theorem no_rat_sq_eq_two : ¬ ∃ q : ℚ, q ^ 2 = 2 := by
  rintro ⟨q, hq⟩
  have h2 : (q:ℝ)^2 = 2 := by exact_mod_cast hq
  have h3 : Real.sqrt 2 = |(q:ℝ)| := by
    rw [← h2, Real.sqrt_sq_eq_abs]
  apply irrational_sqrt_two
  refine ⟨|q|, ?_⟩
  rw [Rat.cast_abs]
  exact h3.symm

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

theorem factorial_mul_factorial_dvd_factorial_add_nat (m n : ℕ) : Nat.factorial m * Nat.factorial n ∣ Nat.factorial (m + n) := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m n)
  rw [Nat.add_sub_cancel_left] at h
  exact Dvd.intro_left ((m + n).choose m) (by rw [← h]; ring)

theorem sixteen_dvd_odd_fourth_pow_sub_one (n : ℤ) (h : Odd n) : 16 ∣ n ^ 4 - 1 := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self k
  refine ⟨m * (2*k^2+2*k+1), ?_⟩
  have h1 : (2*k+1)^4 - 1 = 8*(k*(k+1))*(2*k^2+2*k+1) := by ring
  rw [h1, hm]
  ring

theorem seven_dvd_seventh_power_sub_self (n : ℤ) : (7 : ℤ) ∣ n ^ 7 - n := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h : (((n ^ 7 - n : ℤ)) : ZMod 7) = 0 := by
    push_cast
    have h2 := ZMod.pow_card (n : ZMod 7)
    simp [h2]
  have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 7 - n) 7).mp h
  exact_mod_cast h3

theorem fermat_little_pow_sub_one_modEq (p : ℕ) (hp : Nat.Prime p) (a : ℤ) (h : ¬ (p : ℤ) ∣ a) : a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ)] := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hc : IsCoprime (p : ℤ) a := (Irreducible.coprime_iff_not_dvd hp'.irreducible).mpr h
  exact Int.ModEq.pow_card_sub_one_eq_one hp hc.symm

theorem wilson_factorial_zmod (p : ℕ) [Fact (Nat.Prime p)] : ((Nat.factorial (p - 1) : ℕ) : ZMod p) = -1 := by
  exact ZMod.wilsons_lemma p

theorem orderOf_zmod_dvd_prime_sub_one (p : ℕ) [Fact (Nat.Prime p)] (a : ZMod p) (ha : a ≠ 0) : orderOf a ∣ p - 1 := by
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha)

theorem primeFactors_thirty : Nat.primeFactors 30 = {2, 3, 5} := by
  have h2 : Nat.primeFactors 2 = {2} := Nat.Prime.primeFactors Nat.prime_two
  have h3 : Nat.primeFactors 3 = {3} := Nat.Prime.primeFactors Nat.prime_three
  have h5 : Nat.primeFactors 5 = {5} := Nat.Prime.primeFactors Nat.prime_five
  have h23 : Nat.primeFactors (2*3) = Nat.primeFactors 2 ∪ Nat.primeFactors 3 :=
    Nat.primeFactors_mul (by norm_num) (by norm_num)
  have h235 : Nat.primeFactors (2*3*5) = Nat.primeFactors (2*3) ∪ Nat.primeFactors 5 :=
    Nat.primeFactors_mul (by norm_num) (by norm_num)
  have h30 : Nat.primeFactors 30 = Nat.primeFactors (2*3*5) := rfl
  rw [h30, h235, h23, h2, h3, h5]
  decide

theorem totient_thirty_six : Nat.totient 36 = 12 := by
  first
    | decide +kernel
    | rfl
    | decide
    | (simp [Nat.totient]; decide)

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

theorem prime_dvd_two_pow_eq_two (p n : ℕ) (hp : Nat.Prime p) (h : p ∣ 2 ^ n) : p = 2 := by
  have h2 : p ∣ 2 := hp.dvd_of_dvd_pow h
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2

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

theorem ten_pow_modEq_one_nine (n : ℕ) : (10 : ℤ) ^ n ≡ 1 [ZMOD 9] := by
  have h : (10 : ℤ) ≡ 1 [ZMOD 9] := by decide
  have h2 := h.pow n
  simpa using h2

theorem coprime_add_self_right_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a + b) b := by
  first
    | exact Nat.coprime_add_self_left.mpr h
    | simpa [Nat.Coprime] using h
    | (have h2 : Nat.Coprime (a + 1 * b) b := by
         simpa using h
       simpa using h2)

theorem int_sub_one_dvd_pow_sub_one (a : ℤ) (k : ℕ) : a - 1 ∣ a ^ k - 1 := by
  have h := sub_dvd_pow_sub_pow a 1 k
  rwa [one_pow] at h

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

theorem odd_prime_dvd_two_pow_pred_sub_one (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : p ∣ 2 ^ (p - 1) - 1 := by
  haveI := Fact.mk hp
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h1 : ((2:ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    have h3 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h1
    exact h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h3)
  rw [← ZMod.natCast_eq_zero_iff]
  have hle : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
  rw [Nat.cast_sub hle]
  push_cast
  rw [ZMod.pow_card_sub_one_eq_one h2]
  simp

theorem nat_sq_mod_three_cases (n : ℕ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rw [Nat.pow_mod]
  rcases h with h | h | h <;> rw [h] <;> norm_num

theorem nat_pow_five_mod_ten (n : ℕ) : n ^ 5 % 10 = n % 10 := by
  rw [Nat.pow_mod]
  have h : n % 10 < 10 := Nat.mod_lt _ (by norm_num)
  obtain ⟨r, hr, hr'⟩ : ∃ r, r < 10 ∧ n % 10 = r := ⟨_, h, rfl⟩
  rw [hr']
  interval_cases r <;> norm_num

theorem int_cube_emod_seven_cases (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  have h : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rcases h with h | h | h | h | h | h | h <;> simp [pow_succ, Int.mul_emod, h]

theorem int_sq_emod_five_cases (n : ℤ) : n ^ 2 % 5 = 0 ∨ n ^ 2 % 5 = 1 ∨ n ^ 2 % 5 = 4 := by
  have h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rw [pow_two, Int.mul_emod]
  rcases h with h | h | h | h | h <;> rw [h] <;> norm_num

theorem int_fourth_pow_emod_five_of_not_dvd (n : ℤ) (h : ¬ (5 : ℤ) ∣ n) : n ^ 4 % 5 = 1 := by
  have h' : n % 5 ≠ 0 := fun h0 => h (Int.dvd_of_emod_eq_zero h0)
  have : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases this with h1 | h1 | h1 | h1 <;>
    simp [pow_succ, Int.mul_emod, h1]

theorem two_pow_mod_seven_cases (n : ℕ) : 2 ^ n % 7 = 1 ∨ 2 ^ n % 7 = 2 ∨ 2 ^ n % 7 = 4 := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

theorem three_dvd_two_pow_add_one_of_odd (n : ℕ) (h : Odd n) : 3 ∣ 2 ^ n + 1 := by
  obtain ⟨k, rfl⟩ := h
  have h1 : 2 ^ (2 * k + 1) = 4 ^ k * 2 := by
    rw [pow_succ, pow_mul]
    norm_num
  have h2 : ∀ k : ℕ, 3 ∣ 4 ^ k * 2 + 1 := by
    intro k
    induction k with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ]
      omega
  rw [h1]
  exact h2 k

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

theorem sixtyfour_dvd_nine_pow_sub_eight_mul_sub_one (n : ℕ) : (64 : ℤ) ∣ 9 ^ n - 8 * n - 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨9 * k + n, ?_⟩
    have h : (9:ℤ)^n = 64*k + 8*n + 1 := by linarith
    push_cast
    rw [pow_succ, h]
    ring

theorem ten_pow_modEq_neg_one_pow_eleven (n : ℕ) : (10 : ℤ) ^ n ≡ (-1) ^ n [ZMOD 11] := by
  have h : (10 : ℤ) ≡ -1 [ZMOD 11] := by
    unfold Int.ModEq
    norm_num
  exact h.pow n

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

theorem int_sum_three_squares_emod_eight_ne_seven (a b c : ℤ) : (a ^ 2 + b ^ 2 + c ^ 2) % 8 ≠ 7 := by
  have h : ∀ x : ℤ, x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4 := by
    intro x
    have : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
    rcases this with h | h | h | h | h | h | h | h <;> simp [pow_two, Int.mul_emod, h]
  have ha := h a
  have hb := h b
  have hc := h c
  generalize a ^ 2 = x at *
  generalize b ^ 2 = y at *
  generalize c ^ 2 = z at *
  omega

theorem no_int_solution_six_nine_hundred : ¬ ∃ x y : ℤ, 6 * x + 9 * y = 100 := by
  rintro ⟨x, y, h⟩
  omega

theorem exists_sq_add_sq_mul_sq_add_sq (a b c d : ℤ) : ∃ x y : ℤ, (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = x ^ 2 + y ^ 2 := by
  exact ⟨a * c - b * d, a * d + b * c, by ring⟩

theorem odd_sq_add_self_add_one (n : ℤ) : Odd (n ^ 2 + n + 1) := by
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨2*k^2 + k, by ring⟩
  · exact ⟨2*k^2 + 3*k + 1, by ring⟩

theorem not_three_dvd_sq_add_one (n : ℤ) : ¬ (3 : ℤ) ∣ n ^ 2 + 1 := by
  intro h
  have h1 : (n ^ 2 + 1) % 3 = 0 := Int.emod_eq_zero_of_dvd h
  have h2 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rw [Int.add_emod, pow_two, Int.mul_emod] at h1
  rcases h2 with h3 | h3 | h3 <;> rw [h3] at h1 <;> norm_num at h1

theorem not_five_dvd_sq_add_self_add_one (n : ℤ) : ¬ (5 : ℤ) ∣ n ^ 2 + n + 1 := by
  intro h
  have h1 : (n^2+n+1) % 5 = 0 := Int.emod_eq_zero_of_dvd h
  have h2 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h2 with h2|h2|h2|h2|h2 <;> simp [pow_two, Int.add_emod, Int.mul_emod, h2] at h1

theorem six_dvd_cube_sum_of_six_dvd_sum (a b c : ℤ) (h : (6 : ℤ) ∣ a + b + c) : (6 : ℤ) ∣ a ^ 3 + b ^ 3 + c ^ 3 := by
  have key : ∀ x : ℤ, (6 : ℤ) ∣ x ^ 3 - x := by
    intro x
    rw [Int.dvd_iff_emod_eq_zero]
    have h : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5 := by omega
    rcases h with h | h | h | h | h | h <;>
      simp [h, pow_succ, Int.mul_emod, Int.sub_emod]
  have e : a ^ 3 + b ^ 3 + c ^ 3 = (a ^ 3 - a) + (b ^ 3 - b) + (c ^ 3 - c) + (a + b + c) := by ring
  rw [e]
  exact dvd_add (dvd_add (dvd_add (key a) (key b)) (key c)) h

theorem pythagorean_four_dvd_mul (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : (4 : ℤ) ∣ a * b := by
  have e : ∀ x : ℤ, x^2 % 8 = (x%8)^2 % 8 := by
    intro x
    rw [pow_two, pow_two, Int.mul_emod]
  have hc : c^2 % 8 = 0 ∨ c^2 % 8 = 1 ∨ c^2 % 8 = 4 := by
    have e3 := e c
    rcases (by omega : c%8=0 ∨ c%8=1 ∨ c%8=2 ∨ c%8=3 ∨ c%8=4 ∨ c%8=5 ∨ c%8=6 ∨ c%8=7) with h|h|h|h|h|h|h|h <;>
    · rw [h] at e3
      omega
  have e1 := e a
  have e2 := e b
  have hm : a*b % 8 = (a%8)*(b%8) % 8 := Int.mul_emod _ _ _
  rcases (by omega : a%8=0 ∨ a%8=1 ∨ a%8=2 ∨ a%8=3 ∨ a%8=4 ∨ a%8=5 ∨ a%8=6 ∨ a%8=7) with ha|ha|ha|ha|ha|ha|ha|ha <;>
  rcases (by omega : b%8=0 ∨ b%8=1 ∨ b%8=2 ∨ b%8=3 ∨ b%8=4 ∨ b%8=5 ∨ b%8=6 ∨ b%8=7) with hb|hb|hb|hb|hb|hb|hb|hb <;>
  · rw [ha] at e1 hm
    rw [hb] at e2 hm
    omega

theorem pythagorean_five_dvd_mul_mul (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : (5 : ℤ) ∣ a * b * c := by
  rw [Int.dvd_iff_emod_eq_zero]
  have h5 : (a^2+b^2) % 5 = c^2 % 5 := by rw [h]
  have ha : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
  have hb : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
  have hc : c % 5 = 0 ∨ c % 5 = 1 ∨ c % 5 = 2 ∨ c % 5 = 3 ∨ c % 5 = 4 := by omega
  rcases ha with ha|ha|ha|ha|ha <;> rcases hb with hb|hb|hb|hb|hb <;>
    rcases hc with hc|hc|hc|hc|hc <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, ha, hb, hc] at h5 ⊢ <;> omega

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

theorem no_rat_sq_eq_three : ¬ ∃ q : ℚ, q ^ 2 = 3 := by
  rintro ⟨q, hq⟩
  have h := Nat.Prime.irrational_sqrt (show Nat.Prime 3 by norm_num)
  have h' : Irrational (Real.sqrt 3) := by simpa using h
  have this : ((q:ℝ))^2 = 3 := by exact_mod_cast hq
  refine h' ⟨|q|, ?_⟩
  push_cast
  rw [show (3:ℝ) = (q:ℝ)^2 from this.symm, Real.sqrt_sq_eq_abs]

theorem gcd_self_add_dvd_right_nat (n k : ℕ) : Nat.gcd n (n + k) ∣ k := by
  have h1 : Nat.gcd n (n + k) ∣ n := Nat.gcd_dvd_left n (n + k)
  have h2 : Nat.gcd n (n + k) ∣ n + k := Nat.gcd_dvd_right n (n + k)
  first
    | exact (Nat.dvd_add_right h1).mp h2
    | exact (Nat.dvd_add_iff_right h1).mpr h2
    | simpa using Nat.dvd_sub' h2 h1

theorem odd_gcd_self_add_two (n : ℕ) (h : Odd n) : Nat.gcd n (n + 2) = 1 := by
  obtain ⟨k, hk⟩ := h
  have hdn : Nat.gcd n (n + 2) ∣ n := Nat.gcd_dvd_left _ _
  have hdm : Nat.gcd n (n + 2) ∣ n + 2 := Nat.gcd_dvd_right _ _
  have hd2 : Nat.gcd n (n + 2) ∣ 2 := (Nat.dvd_add_right hdn).mp hdm
  generalize Nat.gcd n (n + 2) = d at hdn hdm hd2 ⊢
  have hle : d ≤ 2 := Nat.le_of_dvd (by norm_num) hd2
  interval_cases d
  · have := Nat.eq_zero_of_zero_dvd hd2
    omega
  · rfl
  · omega

theorem coprime_mul_add_one_left_nat (a b : ℕ) : Nat.Coprime (a * b + 1) a := by
  have h1 : Nat.gcd (a * b + 1) a ∣ a * b + 1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (a * b + 1) a ∣ a * b :=
    Dvd.dvd.mul_right (Nat.gcd_dvd_right _ _) b
  have h3 : Nat.gcd (a * b + 1) a ∣ 1 := (Nat.dvd_add_right h2).mp h1
  exact Nat.dvd_one.mp h3

theorem coprime_self_sq_add_one (n : ℕ) : Nat.Coprime n (n ^ 2 + 1) := by
  have h1 : Nat.gcd n (n^2+1) ∣ n := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd n (n^2+1) ∣ n^2+1 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd n (n^2+1) ∣ n^2 := Dvd.dvd.pow h1 (by norm_num)
  have h4 : Nat.gcd n (n^2+1) ∣ 1 := (Nat.dvd_add_right h3).mp h2
  exact Nat.dvd_one.mp h4

theorem coprime_two_pow_sub_one_of_coprime (m n : ℕ) (h : Nat.Coprime m n) : Nat.Coprime (2 ^ m - 1) (2 ^ n - 1) := by
  set d := Nat.gcd (2^m - 1) (2^n - 1) with hd
  have hm : ((2^m - 1 : ℕ) : ZMod d) = 0 :=
    (CharP.cast_eq_zero_iff (ZMod d) d _).2 (Nat.gcd_dvd_left _ _)
  have hn : ((2^n - 1 : ℕ) : ZMod d) = 0 :=
    (CharP.cast_eq_zero_iff (ZMod d) d _).2 (Nat.gcd_dvd_right _ _)
  rw [Nat.cast_sub Nat.one_le_two_pow] at hm hn
  push_cast at hm hn
  have hm' : (2:ZMod d)^m = 1 := sub_eq_zero.1 hm
  have hn' : (2:ZMod d)^n = 1 := sub_eq_zero.1 hn
  have hg : (2:ZMod d)^(Nat.gcd m n) = 1 := by
    first
      | exact pow_gcd_eq_one.2 ⟨hm', hn'⟩
      | exact pow_gcd_eq_one _ hm' hn'
  rw [h.gcd_eq_one] at hg
  have h2 : (2:ZMod d) = 1 := by simpa using hg
  have key : (1 : ZMod d) = 0 := by
    have e : (1:ZMod d) = 2 - 1 := by ring
    rw [e, h2]
    simp
  have hdvd : d ∣ 1 := by
    apply (CharP.cast_eq_zero_iff (ZMod d) d 1).1
    simpa using key
  exact Nat.dvd_one.1 hdvd

theorem prime_sq_sub_one_dvd_twentyfour (p : ℕ) (hp : Nat.Prime p) (h : 5 ≤ p) : 24 ∣ p ^ 2 - 1 := by
  have h2 : p % 2 ≠ 0 := by
    intro h0
    have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have h3 : p % 3 ≠ 0 := by
    intro h0
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have key : p ^ 2 % 24 = 1 := by
    have hr : p % 24 < 24 := Nat.mod_lt _ (by norm_num)
    have h2' : (p % 24) % 2 ≠ 0 := by omega
    have h3' : (p % 24) % 3 ≠ 0 := by omega
    rw [Nat.pow_mod]
    generalize p % 24 = r at hr h2' h3' ⊢
    interval_cases r <;> first | omega | simp_all
  omega

theorem prime_succ_prime_eq_two (p : ℕ) (hp : Nat.Prime p) (h : Nat.Prime (p + 1)) : p = 2 := by
  rcases hp.eq_two_or_odd with h2 | h1
  · exact h2
  · rcases h.eq_two_or_odd with h3 | h4
    · have : p = 1 := by omega
      subst this
      exact absurd hp Nat.not_prime_one
    · omega

theorem exists_prime_sq_le_of_not_prime (n : ℕ) (h2 : 2 ≤ n) (h : ¬ Nat.Prime n) : ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ p ^ 2 ≤ n := by
  refine ⟨n.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd n, ?_⟩
  exact Nat.minFac_sq_le_self (by omega) h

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

theorem totient_two_mul_of_odd (n : ℕ) (h : Odd n) : Nat.totient (2 * n) = Nat.totient n := by
  have hc : Nat.Coprime 2 n := Nat.coprime_two_left.mpr h
  rw [Nat.totient_mul hc, Nat.totient_two, one_mul]

theorem euler_pow_add_totient_modEq (a n k : ℕ) (h : Nat.Coprime a n) : a ^ (k + Nat.totient n) ≡ a ^ k [MOD n] := by
  have h1 := (Nat.ModEq.pow_totient h).mul_left (a ^ k)
  rw [mul_one] at h1
  rw [pow_add]
  exact h1

theorem sum_properDivisors_12 : ∑ i ∈ Nat.properDivisors 12, i = 16 := by
  first
  | decide
  | rfl
  | (rw [show Nat.properDivisors 12 = {1,2,3,4,6} by decide]; rfl)

theorem totient_one_hundred : Nat.totient 100 = 40 := by
  first
  | decide
  | rfl
  | (have h : Nat.totient 100 = Nat.totient 4 * Nat.totient 25 :=
        Nat.totient_mul (by norm_num)
     have h4 : Nat.totient 4 = 2 := by
       have := Nat.totient_prime_pow Nat.prime_two (show 0 < 2 by norm_num)
       simpa using this
     have h25 : Nat.totient 25 = 20 := by
       have := Nat.totient_prime_pow (Nat.prime_five) (show 0 < 2 by norm_num)
       simpa using this
     rw [h, h4, h25])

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

theorem fermat_five_dvd_641 : 641 ∣ 2 ^ 32 + 1 := by
  exact ⟨6700417, by norm_num⟩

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

theorem gcd_prime_eq_one_or_self (p n : ℕ) (hp : Nat.Prime p) : Nat.gcd p n = 1 ∨ Nat.gcd p n = p := by
  exact (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p n)

theorem sum_range_odd_eq_sq (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem int_gcd_add_mul_self (a b k : ℤ) : Int.gcd a (b + k * a) = Int.gcd a b := by
  first
  | exact Int.gcd_add_mul_right_right a b k
  | (apply Nat.dvd_antisymm
     · have h1 : ((Int.gcd a (b + k * a) : ℕ) : ℤ) ∣ a := by
         first | exact Int.gcd_dvd_left | exact Int.gcd_dvd_left _ _
       have h2 : ((Int.gcd a (b + k * a) : ℕ) : ℤ) ∣ b + k * a := by
         first | exact Int.gcd_dvd_right | exact Int.gcd_dvd_right _ _
       have h3 : ((Int.gcd a (b + k * a) : ℕ) : ℤ) ∣ b := by
         have : ((Int.gcd a (b + k * a) : ℕ) : ℤ) ∣ k * a := Dvd.dvd.mul_left h1 k
         have h4 := dvd_sub h2 this
         simpa using h4
       have := Int.dvd_gcd h1 h3
       exact Int.natCast_dvd_natCast.mp this
     · have h1 : ((Int.gcd a b : ℕ) : ℤ) ∣ a := by
         first | exact Int.gcd_dvd_left | exact Int.gcd_dvd_left _ _
       have h2 : ((Int.gcd a b : ℕ) : ℤ) ∣ b := by
         first | exact Int.gcd_dvd_right | exact Int.gcd_dvd_right _ _
       have h3 : ((Int.gcd a b : ℕ) : ℤ) ∣ b + k * a :=
         dvd_add h2 (Dvd.dvd.mul_left h1 k)
       have := Int.dvd_gcd h1 h3
       exact Int.natCast_dvd_natCast.mp this)

theorem prime_dvd_sq_sub_one_int (p : ℕ) (hp : Nat.Prime p) (n : ℤ) (h : (p : ℤ) ∣ n ^ 2 - 1) : (p : ℤ) ∣ n - 1 ∨ (p : ℤ) ∣ n + 1 := by
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h2 : n ^ 2 - 1 = (n - 1) * (n + 1) := by ring
  rw [h2] at h
  exact hpi.dvd_or_dvd h

theorem coprime_sq_succ_nat (n : ℕ) : Nat.Coprime (n ^ 2) (n + 1) := by
  have h : Nat.Coprime n (n + 1) := by
    first
      | simp [Nat.coprime_self_add_right]
      | (unfold Nat.Coprime; simp)
      | exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n))
      | (rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_succ]; simp)
  exact Nat.Coprime.pow_left 2 h

theorem two_pow_add_one_dvd_two_pow_mul_odd (n m : ℕ) (hm : Odd m) : 2 ^ n + 1 ∣ 2 ^ (n * m) + 1 := by
  have h := Odd.nat_add_dvd_pow_add_pow (2^n) 1 hm
  rw [one_pow, ← pow_mul] at h
  exact h

theorem prime_add_odd_eq_two (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : Odd (p + q)) : p = 2 ∨ q = 2 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2⟩ := hcon
  have ho1 : Odd p := by
    rcases hp.eq_two_or_odd' with h' | h'
    · exact absurd h' h1
    · exact h'
  have ho2 : Odd q := by
    rcases hq.eq_two_or_odd' with h' | h'
    · exact absurd h' h2
    · exact h'
  have he : Even (p + q) := Odd.add_odd ho1 ho2
  exact (Nat.not_even_iff_odd.mpr h) he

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

theorem sum_properDivisors_220 : ∑ i ∈ Nat.properDivisors 220, i = 284 := by
  first
    | rfl
    | decide
    | (simp [Nat.properDivisors, Finset.sum_filter, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ])

theorem gcd_1071_462 : Nat.gcd 1071 462 = 21 := by
  norm_num

theorem lcm_84_90 : Nat.lcm 84 90 = 1260 := by
  norm_num [Nat.lcm]

theorem two_pow_hundred_modEq_one_101 : 2 ^ 100 ≡ 1 [MOD 101] := by
  unfold Nat.ModEq
  norm_num

theorem seven_pow_2024_mod_ten : 7 ^ 2024 % 10 = 1 := by
  have h1 : (7 ^ 4) ^ 506 % 10 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have h2 : (7:ℕ) ^ 2024 = (7 ^ 4) ^ 506 := pow_mul (7:ℕ) 4 506
  rw [h2]
  exact h1

theorem crt_unique_mod_105 (x : ℕ) (h3 : x % 3 = 2) (h5 : x % 5 = 3) (h7 : x % 7 = 2) : x % 105 = 23 := by
  omega

theorem int_linear_diophantine_three_five (x y : ℤ) (h : 3 * x + 5 * y = 1) : ∃ t : ℤ, x = 2 + 5 * t ∧ y = -1 - 3 * t := by
  refine ⟨(x - 2) / 5, ?_, ?_⟩ <;> omega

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

theorem lcm_odd_add_two (n : ℕ) (h : Odd n) : Nat.lcm n (n + 2) = n * (n + 2) := by
  have hcop : Nat.Coprime n (n + 2) := by
    have h1 : Nat.gcd n (n + 2) ∣ n := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd n (n + 2) ∣ n + 2 := Nat.gcd_dvd_right _ _
    have h3 : Nat.gcd n (n + 2) ∣ 2 := (Nat.dvd_add_right h1).mp h2
    rcases (Nat.dvd_prime Nat.prime_two).mp h3 with h4 | h4
    · exact h4
    · exfalso
      rw [h4] at h1
      have := Nat.odd_iff.mp h
      omega
  exact Nat.Coprime.lcm_eq_mul hcop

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

theorem zmod_seven_pow_six : ∀ a : ZMod 7, a ≠ 0 → a ^ 6 = 1 := by
  intro a ha
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact ZMod.pow_card_sub_one_eq_one ha

theorem zmod_thirteen_exists_sq_neg_one : ∃ x : ZMod 13, x ^ 2 = -1 := by
  refine ⟨5, ?_⟩
  first
    | decide
    | rfl
    | norm_num

theorem zmod_seven_no_sq_neg_one : ¬ ∃ x : ZMod 7, x ^ 2 = -1 := by
  intro h
  obtain ⟨x, hx⟩ := h
  revert x
  decide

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

theorem ten_pow_pred_modEq_one_of_prime (p : ℕ) (hp : Nat.Prime p) (h2 : p ≠ 2) (h5 : p ≠ 5) : 10 ^ (p - 1) ≡ 1 [MOD p] := by
  have hcop : Nat.Coprime 10 p := by
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    have hle : p ≤ 10 := Nat.le_of_dvd (by norm_num) h
    interval_cases p <;> first | omega | (norm_num at hp) | (norm_num at h) | simp_all
  have := Nat.ModEq.pow_totient hcop
  rwa [Nat.totient_prime hp] at this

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

theorem int_gcd_sq_add_one_succ_dvd_two (n : ℤ) : ((Int.gcd (n ^ 2 + 1) (n + 1) : ℕ) : ℤ) ∣ 2 := by
  have h1 : ((Int.gcd (n ^ 2 + 1) (n + 1) : ℕ) : ℤ) ∣ n ^ 2 + 1 := Int.gcd_dvd_left ..
  have h2 : ((Int.gcd (n ^ 2 + 1) (n + 1) : ℕ) : ℤ) ∣ n + 1 := Int.gcd_dvd_right ..
  have h3 : ((Int.gcd (n ^ 2 + 1) (n + 1) : ℕ) : ℤ) ∣ (n + 1) * (n - 1) :=
    Dvd.dvd.mul_right h2 _
  have key : ((Int.gcd (n ^ 2 + 1) (n + 1) : ℕ) : ℤ) ∣ (n ^ 2 + 1) - (n + 1) * (n - 1) :=
    dvd_sub h1 h3
  have e : (n ^ 2 + 1) - (n + 1) * (n - 1) = 2 := by ring
  rwa [e] at key

theorem fifteen_dvd_two_pow_four_mul_sub_one (n : ℕ) : (15 : ℤ) ∣ 2 ^ (4 * n) - 1 := by
  have h : ∀ n : ℕ, (15 : ℤ) ∣ 16 ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨16 * k + 1, by rw [pow_succ]; linarith⟩
  have : (2 : ℤ) ^ (4 * n) = 16 ^ n := by
    rw [pow_mul]; norm_num
  rw [this]; exact h n

theorem six_dvd_cube_add_five_mul (n : ℤ) : (6 : ℤ) ∣ n ^ 3 + 5 * n := by
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  apply Int.dvd_of_emod_eq_zero
  rcases h with h | h | h | h | h | h <;> simp [pow_succ, Int.add_emod, Int.mul_emod, h]

theorem five_pow_mod_four (n : ℕ) : 5 ^ n % 4 = 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

theorem two_pow_odd_mod_three (n : ℕ) : 2 ^ (2 * n + 1) % 3 = 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : 2 ^ (2 * (n + 1) + 1) = 2 ^ (2 * n + 1) * 4 := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, pow_add]
      norm_num
    rw [h]
    generalize 2 ^ (2 * n + 1) = x at ih ⊢
    omega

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

theorem modEq_zero_mul_prime_cases (p : ℕ) (hp : Nat.Prime p) (a b : ℤ) (h : a * b ≡ 0 [ZMOD (p : ℤ)]) : a ≡ 0 [ZMOD (p : ℤ)] ∨ b ≡ 0 [ZMOD (p : ℤ)] := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rw [Int.modEq_zero_iff_dvd] at h
  rcases hp'.dvd_or_dvd h with h1 | h1
  · left
    exact (Int.modEq_zero_iff_dvd).mpr h1
  · right
    exact (Int.modEq_zero_iff_dvd).mpr h1

theorem modEq_cancel_right_of_prime (p : ℕ) (hp : Nat.Prime p) (a b c : ℤ) (hc : ¬ (p : ℤ) ∣ c) (h : a * c ≡ b * c [ZMOD (p : ℤ)]) : a ≡ b [ZMOD (p : ℤ)] := by
  have h1 := Int.modEq_iff_dvd.mp h
  have h2 : (p:ℤ) ∣ (b - a) * c := by
    have : (b - a) * c = b*c - a*c := by ring
    rw [this]
    exact h1
  have hp' : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hp'.dvd_or_dvd h2 with h3 | h3
  · exact Int.modEq_iff_dvd.mpr h3
  · exact absurd h3 hc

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

theorem int_fourth_add_fourth_emod_sixteen_ne_three (x y : ℤ) : (x ^ 4 + y ^ 4) % 16 ≠ 3 := by
  have h : ∀ z : ℤ, z ^ 4 % 16 = 0 ∨ z ^ 4 % 16 = 1 := by
    intro z
    have hz : z % 16 = 0 ∨ z % 16 = 1 ∨ z % 16 = 2 ∨ z % 16 = 3 ∨ z % 16 = 4 ∨ z % 16 = 5 ∨ z % 16 = 6 ∨ z % 16 = 7 ∨ z % 16 = 8 ∨ z % 16 = 9 ∨ z % 16 = 10 ∨ z % 16 = 11 ∨ z % 16 = 12 ∨ z % 16 = 13 ∨ z % 16 = 14 ∨ z % 16 = 15 := by omega
    rcases hz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz <;>
      simp [pow_succ, Int.mul_emod, hz]
  have hx := h x
  have hy := h y
  omega

theorem int_sq_emod_seven_cases (n : ℤ) : n ^ 2 % 7 = 0 ∨ n ^ 2 % 7 = 1 ∨ n ^ 2 % 7 = 2 ∨ n ^ 2 % 7 = 4 := by
  have h : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rw [pow_two, Int.mul_emod n n 7]
  rcases h with h | h | h | h | h | h | h <;> rw [h] <;> norm_num

theorem int_sq_emod_nine_cases (n : ℤ) : n ^ 2 % 9 = 0 ∨ n ^ 2 % 9 = 1 ∨ n ^ 2 % 9 = 4 ∨ n ^ 2 % 9 = 7 := by
  have h : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 6 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
  rw [sq, Int.mul_emod]
  rcases h with h | h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num

theorem int_sixth_pow_emod_seven_of_not_dvd (n : ℤ) (h : ¬ (7 : ℤ) ∣ n) : n ^ 6 % 7 = 1 := by
  have h0 : n % 7 ≠ 0 := fun h' => h (Int.dvd_of_emod_eq_zero h')
  have hr : (n % 7)^6 % 7 = n^6 % 7 := by
    have := (Int.mod_modEq n 7).pow 6
    exact this
  have h1 : 0 ≤ n % 7 := Int.emod_nonneg n (by norm_num)
  have h2 : n % 7 < 7 := Int.emod_lt_of_pos n (by norm_num)
  have key : ∀ r : ℤ, 0 ≤ r → r < 7 → r ≠ 0 → r^6 % 7 = 1 := by
    intro r h1 h2 h3
    interval_cases r <;> first | exact absurd rfl h3 | norm_num
  exact hr.symm.trans (key (n % 7) h1 h2 h0)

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

theorem carmichael_561_pow (a : ℕ) (h : Nat.Coprime a 561) : a ^ 560 ≡ 1 [MOD 561] := by
  have key : ∀ p : ℕ, p.Prime → p ∣ 561 → (p - 1) ∣ 560 → a ^ 560 ≡ 1 [MOD p] := by
    intro p hp hd hk
    have c : Nat.Coprime a p := Nat.Coprime.coprime_dvd_right hd h
    have h1 := Nat.ModEq.pow_totient c
    rw [Nat.totient_prime hp] at h1
    obtain ⟨m, hm⟩ := hk
    rw [hm, pow_mul]
    have h2 := h1.pow m
    rwa [one_pow] at h2
  have k3 : a ^ 560 ≡ 1 [MOD 3] := key 3 (by norm_num) (by norm_num) (by norm_num)
  have k11 : a ^ 560 ≡ 1 [MOD 11] := key 11 (by norm_num) (by norm_num) (by norm_num)
  have k17 : a ^ 560 ≡ 1 [MOD 17] := key 17 (by norm_num) (by norm_num) (by norm_num)
  have h1117 : a ^ 560 ≡ 1 [MOD 11 * 17] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num)).mp ⟨k11, k17⟩
  have hall : a ^ 560 ≡ 1 [MOD 3 * (11 * 17)] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num)).mp ⟨k3, h1117⟩
  have e : (561 : ℕ) = 3 * (11 * 17) := by norm_num
  rw [e]
  exact hall

theorem mersenne_seven_prime : Nat.Prime (2 ^ 7 - 1) := by
  norm_num

theorem sum_properDivisors_prime_eq_one (p : ℕ) (hp : Nat.Prime p) : ∑ d ∈ Nat.properDivisors p, d = 1 := by
  rw [Nat.Prime.properDivisors hp]
  simp

theorem six_mul_sum_range_sq (n : ℕ) : 6 * ∑ i ∈ Finset.range (n + 1), i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem int_sq_sub_sq_dvd_eight_of_odd (a b : ℤ) (ha : Odd a) (hb : Odd b) : 8 ∣ a ^ 2 - b ^ 2 := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  obtain ⟨k, hk⟩ := Int.even_mul_succ_self m
  obtain ⟨l, hl⟩ := Int.even_mul_succ_self n
  subst hm
  subst hn
  refine ⟨k - l, ?_⟩
  nlinarith [hk, hl]

theorem not_prime_sq_add_two_of_ne_three (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 3) : ¬ Nat.Prime (p ^ 2 + 2) := by
  intro hq
  have h3 : ¬ 3 ∣ p := fun hd => h ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
  have hd : 3 ∣ p^2+2 := by
    have : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases this with h1 | h1 <;> simp [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, h1]
  have h4 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
  have h2 := hp.two_le
  nlinarith

theorem inverse_mod_unique_nat (a n x y : ℕ) (hx : a * x ≡ 1 [MOD n]) (hy : a * y ≡ 1 [MOD n]) : x ≡ y [MOD n] := by
  calc x = x * 1 := by ring
    _ ≡ x * (a * y) [MOD n] := Nat.ModEq.mul_left x hy.symm
    _ = (a * x) * y := by ring
    _ ≡ 1 * y [MOD n] := Nat.ModEq.mul_right y hx
    _ = y := by ring

theorem forty_two_dvd_seventh_power_sub_self (n : ℤ) : (42 : ℤ) ∣ n ^ 7 - n := by
  have key : ∀ x : ZMod 42, x ^ 7 - x = 0 := by decide
  have h : (((n ^ 7 - n : ℤ)) : ZMod 42) = 0 := by
    push_cast
    exact key _
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 7 - n) 42).mp h
  exact_mod_cast h2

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

theorem nat_mod_twelve_of_mod_four_mod_six (x : ℕ) (h4 : x % 4 = 3) (h6 : x % 6 = 5) : x % 12 = 11 := by
  omega

theorem int_modEq_two_of_seven_mul_modEq_three (x : ℤ) (h : 7 * x ≡ 3 [ZMOD 11]) : x ≡ 2 [ZMOD 11] := by
  unfold Int.ModEq at *
  omega

theorem no_int_sq_eq_seven_sq_add_three : ¬ ∃ x y : ℤ, x ^ 2 = 7 * y ^ 2 + 3 := by
  rintro ⟨x, y, h⟩
  have h1 : x ^ 2 % 7 = 3 := by
    have : x ^ 2 = 7 * y ^ 2 + 3 := h
    generalize x ^ 2 = a at *
    generalize y ^ 2 = b at *
    omega
  have h2 : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by
    omega
  rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 <;>
  simp [pow_two, Int.mul_emod, h2] at h1

theorem no_int_cube_modEq_three_mod_seven : ¬ ∃ x : ℤ, x ^ 3 ≡ 3 [ZMOD 7] := by
  rintro ⟨x, h⟩
  unfold Int.ModEq at h
  have h1 : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
  rcases h1 with h1|h1|h1|h1|h1|h1|h1 <;>
    simp [pow_succ, Int.mul_emod, h1] at h

theorem int_sq_add_succ_sq_emod_four (n : ℤ) : (n ^ 2 + (n + 1) ^ 2) % 4 = 1 := by
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, h]

theorem nat_prod_four_consecutive_add_one_sq (n : ℕ) : ∃ k : ℕ, n * (n + 1) * (n + 2) * (n + 3) + 1 = k ^ 2 := by
  exact ⟨n ^ 2 + 3 * n + 1, by ring⟩

theorem zmod_pow_eq_pow_mod_pred (p : ℕ) [Fact (Nat.Prime p)] (x : ZMod p) (hx : x ≠ 0) (n : ℕ) : x ^ n = x ^ (n % (p - 1)) := by
  have h := ZMod.pow_card_sub_one_eq_one hx
  calc x ^ n = x ^ ((p - 1) * (n / (p - 1)) + n % (p - 1)) := by
        rw [Nat.div_add_mod n (p - 1)]
    _ = x ^ (n % (p - 1)) := by
        rw [pow_add, pow_mul, h, one_pow, one_mul]

theorem exists_prime_gt_le_factorial_add_one (n : ℕ) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ Nat.factorial n + 1 := by
  have hne : Nat.factorial n + 1 ≠ 1 := by
    have := Nat.factorial_pos n
    omega
  have hp : Nat.Prime (Nat.minFac (Nat.factorial n + 1)) := Nat.minFac_prime hne
  refine ⟨Nat.minFac (Nat.factorial n + 1), hp, ?_, ?_⟩
  · by_contra h
    push_neg at h
    have h1 : Nat.minFac (Nat.factorial n + 1) ∣ Nat.factorial n :=
      Nat.dvd_factorial hp.pos h
    have h2 : Nat.minFac (Nat.factorial n + 1) ∣ Nat.factorial n + 1 :=
      Nat.minFac_dvd _
    have h3 : Nat.minFac (Nat.factorial n + 1) ∣ 1 := (Nat.dvd_add_right h1).mp h2
    exact hp.ne_one (Nat.dvd_one.mp h3)
  · exact Nat.minFac_le (Nat.succ_pos _)

theorem exists_prime_gt_lt_two_mul (n : ℕ) (h : 2 ≤ n) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p < 2 * n := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  refine ⟨p, hp, h1, lt_of_le_of_ne h2 ?_⟩
  intro heq
  have := hp.eq_one_or_self_of_dvd 2 ⟨n, heq⟩
  omega

theorem not_squarefree_sq (n : ℕ) (h : 2 ≤ n) : ¬ Squarefree (n ^ 2) := by
  intro hsq
  have h1 : IsUnit n := hsq n ⟨1, by ring⟩
  rw [Nat.isUnit_iff] at h1
  omega

theorem exists_nat_four_seven_sum (n : ℕ) (h : 18 ≤ n) : ∃ a b : ℕ, 4 * a + 7 * b = n := by
  have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h4 with h1 | h1 | h1 | h1
  · exact ⟨n / 4, 0, by omega⟩
  · exact ⟨(n - 21) / 4, 3, by omega⟩
  · exact ⟨(n - 14) / 4, 2, by omega⟩
  · exact ⟨(n - 7) / 4, 1, by omega⟩

theorem no_nat_four_seven_seventeen : ¬ ∃ a b : ℕ, 4 * a + 7 * b = 17 := by
  rintro ⟨a, b, h⟩
  omega

theorem card_multiples_three_range_hundred : ((Finset.range 100).filter (fun k => 3 ∣ k)).card = 34 := by
  decide

theorem prime_dvd_factorial_pred_add_one (p : ℕ) (hp : Nat.Prime p) : p ∣ Nat.factorial (p - 1) + 1 := by
  haveI := Fact.mk hp
  have h : (((Nat.factorial (p - 1) + 1 : ℕ)) : ZMod p) = 0 := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.wilsons_lemma]
    ring
  exact (ZMod.natCast_eq_zero_iff _ _).mp h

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

theorem prime_dvd_add_of_dvd_pow_add_pow (p : ℕ) (hp : Nat.Prime p) (a b : ℤ) (h : (p : ℤ) ∣ a ^ p + b ^ p) : (p : ℤ) ∣ a + b := by
  haveI := Fact.mk hp
  have h1 : ((a^p + b^p : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  have h2 : ((a + b : ℤ) : ZMod p) = 0 := by
    push_cast at h1 ⊢
    rw [ZMod.pow_card, ZMod.pow_card] at h1
    exact h1
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h2

theorem orderOf_two_zmod_seven : orderOf (2 : ZMod 7) = 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [orderOf_eq_prime_iff]
  constructor
  · first | decide | rfl
  · decide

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

theorem gcd_2024_1024 : Nat.gcd 2024 1024 = 8 := by
  norm_num

theorem lcm_12_18 : Nat.lcm 12 18 = 36 := by
  decide

theorem prime_7919 : Nat.Prime 7919 := by
  norm_num

theorem not_prime_1001 : ¬ Nat.Prime 1001 := by
  intro h
  have := h.eq_one_or_self_of_dvd 7 (by norm_num)
  omega

theorem two_pow_2025_modEq_one_seven : 2 ^ 2025 ≡ 1 [MOD 7] := by
  have h : 2 ^ 3 ≡ 1 [MOD 7] := by
    unfold Nat.ModEq
    norm_num
  have h2 := h.pow 675
  have e : (2:ℕ) ^ 2025 = (2 ^ 3) ^ 675 := by
    rw [← pow_mul]
  rw [e]
  simpa using h2

theorem int_gcd_sub_self_right (a b : ℤ) : Int.gcd (a - b) b = Int.gcd a b := by
  apply Nat.dvd_antisymm
  · have h1 : ((Int.gcd (a-b) b : ℕ):ℤ) ∣ a-b := Int.gcd_dvd_left ..
    have h2 : ((Int.gcd (a-b) b : ℕ):ℤ) ∣ b := Int.gcd_dvd_right ..
    have h3 : ((Int.gcd (a-b) b : ℕ):ℤ) ∣ a := by
      have := dvd_add h1 h2
      simpa using this
    exact Int.dvd_gcd h3 h2
  · have h1 : ((Int.gcd a b : ℕ):ℤ) ∣ a := Int.gcd_dvd_left ..
    have h2 : ((Int.gcd a b : ℕ):ℤ) ∣ b := Int.gcd_dvd_right ..
    have h3 : ((Int.gcd a b : ℕ):ℤ) ∣ a - b := dvd_sub h1 h2
    exact Int.dvd_gcd h3 h2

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

theorem twelve_dvd_sq_mul_sq_sub_one (n : ℤ) : (12 : ℤ) ∣ n ^ 2 * (n ^ 2 - 1) := by
  have h : n % 12 = 0 ∨ n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 3 ∨ n % 12 = 4 ∨ n % 12 = 5 ∨ n % 12 = 6 ∨ n % 12 = 7 ∨ n % 12 = 8 ∨ n % 12 = 9 ∨ n % 12 = 10 ∨ n % 12 = 11 := by omega
  rw [Int.dvd_iff_emod_eq_zero]
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp [pow_two, Int.mul_emod, Int.sub_emod, h]

theorem eq_two_of_prime_pow_sub_one (a n : ℕ) (ha : 2 ≤ a) (hn : 2 ≤ n) (h : Nat.Prime (a ^ n - 1)) : a = 2 := by
  have key : ∀ k, a - 1 ∣ a^k - 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hpos : 1 ≤ a^k := Nat.one_le_pow _ _ (by omega)
      have e : a^(k+1) - 1 = a*(a^k-1) + (a-1) := by
        obtain ⟨p, hp⟩ : ∃ p, a^k = p+1 := ⟨a^k-1, by omega⟩
        rw [pow_succ, hp]
        have : (p+1)*a = a*p + a := by ring
        rw [this]
        simp only [Nat.add_sub_cancel]
        generalize a*p = q
        omega
      rw [e]
      exact dvd_add (Dvd.dvd.mul_left ih a) dvd_rfl
  have hd : a - 1 ∣ a^n - 1 := key n
  rcases (Nat.dvd_prime h).1 hd with h1 | h1
  · omega
  · exfalso
    have h2 : a^2 ≤ a^n := Nat.pow_le_pow_right (by omega) hn
    have h3 : a^2 = a*a := sq a
    have h4 : 2*a ≤ a*a := Nat.mul_le_mul_right a ha
    have h5 : a < a^n := by nlinarith [h2, h3, h4]
    generalize a^n = m at h1 h5
    omega

theorem prime_sq_mod_twelve (p : ℕ) (hp : Nat.Prime p) (h : 5 ≤ p) : p ^ 2 % 12 = 1 := by
  have h2 : ¬ 2 ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
  have h3 : ¬ 3 ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  have hr : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  rw [Nat.pow_mod]
  rcases hr with h | h | h | h <;> simp [h]

theorem not_prime_eight_sq_add_one_of_ne_three (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 3) : ¬ Nat.Prime (8 * p ^ 2 + 1) := by
  intro hq
  have h3 : ¬ 3 ∣ p := by
    intro hd
    exact h ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
  have hp3 : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hdiv : 3 ∣ 8 * p ^ 2 + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rcases hp3 with h1 | h1
    · simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h1]
    · simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h1]
  have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hdiv
  have hp2 := hp.two_le
  have : p ^ 2 ≥ 4 := by nlinarith
  omega

theorem eq_of_gcd_eq_lcm_nat (a b : ℕ) (h : Nat.gcd a b = Nat.lcm a b) : a = b := by
  have h1 : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
  have h2 : a ∣ Nat.lcm a b := Nat.dvd_lcm_left a b
  have h3 : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
  have h4 : b ∣ Nat.lcm a b := Nat.dvd_lcm_right a b
  rw [← h] at h2 h4
  have ha := Nat.dvd_antisymm h1 h2
  have hb := Nat.dvd_antisymm h3 h4
  omega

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

theorem sum_properDivisors_prime_sq (p : ℕ) (hp : Nat.Prime p) : ∑ d ∈ Nat.properDivisors (p ^ 2), d = 1 + p := by
  rw [Nat.properDivisors_prime_pow hp]
  simp [Finset.sum_range_succ]

theorem three_pow_even_modEq_one_eight (n : ℕ) : 3 ^ (2 * n) ≡ 1 [MOD 8] := by
  have h : 3 ^ 2 ≡ 1 [MOD 8] := by
    unfold Nat.ModEq
    norm_num
  have h2 := h.pow n
  rw [one_pow, ← pow_mul] at h2
  exact h2

theorem thirteen_dvd_three_pow_add_four_pow (n : ℕ) : (13 : ℤ) ∣ 3 ^ (n + 2) + 4 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨3 * m + 4 ^ (2 * k + 1), ?_⟩
    have h1 : (3:ℤ) ^ (k + 1 + 2) = 3 * 3 ^ (k + 2) := by ring
    have h2 : (4:ℤ) ^ (2 * (k + 1) + 1) = 16 * 4 ^ (2 * k + 1) := by ring
    rw [h1, h2]
    linarith

theorem exists_pos_pow_modEq_one_of_coprime (a n : ℕ) (h : Nat.Coprime a n) (hn : 0 < n) : ∃ k : ℕ, 0 < k ∧ a ^ k ≡ 1 [MOD n] := by
  refine ⟨Nat.totient n, ?_, Nat.ModEq.pow_totient h⟩
  first
    | exact Nat.totient_pos.mpr hn
    | exact Nat.totient_pos hn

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

theorem three_dvd_mul_mul_add_mul_sub_int (a b : ℤ) : (3 : ℤ) ∣ a * b * (a + b) * (a - b) := by
  apply Int.dvd_of_emod_eq_zero
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ha with h | h | h <;> rcases hb with h' | h' | h' <;>
    simp [Int.mul_emod, Int.add_emod, Int.sub_emod, h, h']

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

theorem gcd_mul_gcd_dvd_gcd_mul_nat (a b c d : ℕ) : Nat.gcd a b * Nat.gcd c d ∣ Nat.gcd (a * c) (b * d) := by
  apply Nat.dvd_gcd
  · exact mul_dvd_mul (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_left c d)
  · exact mul_dvd_mul (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_right c d)

theorem gcd_dvd_gcd_add_mul_nat (a b : ℕ) : Nat.gcd a b ∣ Nat.gcd (a + b) (a * b) := by
  apply Nat.dvd_gcd
  · exact Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
  · exact Dvd.dvd.mul_right (Nat.gcd_dvd_left a b) b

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

theorem four_dvd_iff_dvd_mod_hundred (n : ℕ) : 4 ∣ n ↔ 4 ∣ n % 100 := by
  omega

theorem eight_dvd_iff_dvd_mod_thousand (n : ℕ) : 8 ∣ n ↔ 8 ∣ n % 1000 := by
  omega

theorem seven_dvd_iff_sub_double_last_digit (n : ℤ) : (7 : ℤ) ∣ n ↔ (7 : ℤ) ∣ n / 10 - 2 * (n % 10) := by
  omega

theorem eleven_dvd_iff_sub_last_digit (n : ℤ) : (11 : ℤ) ∣ n ↔ (11 : ℤ) ∣ n / 10 - n % 10 := by
  omega

theorem prime_mul_eq_one_or (a b : ℕ) (h : Nat.Prime (a * b)) : a = 1 ∨ b = 1 := by
  rcases (Nat.Prime.eq_one_or_self_of_dvd h a (dvd_mul_right a b)) with h1 | h2
  · left; exact h1
  · right
    have ha : a ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at h
      exact Nat.not_prime_zero h
    have hpos : 0 < a := Nat.pos_of_ne_zero ha
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [mul_one]
    exact h2.symm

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

theorem divisors_twentyeight : Nat.divisors 28 = {1, 2, 4, 7, 14, 28} := by
  first
  | decide
  | rfl
  | (ext n; simp [Nat.mem_divisors]; constructor <;> intro h <;> omega)

theorem card_divisors_threeSixty : (Nat.divisors 360).card = 24 := by
  first
    | rfl
    | decide
    | simp (config := {decide := true}) [Nat.divisors]

theorem perfect_twentyeight : Nat.Perfect 28 := by
  refine ⟨?_, by norm_num⟩
  first
    | decide
    | rfl
    | simp [Nat.properDivisors, Finset.sum_filter, Finset.sum_Ico_succ_top]

theorem sum_properDivisors_284 : ∑ i ∈ Nat.properDivisors 284, i = 220 := by
  first
  | rfl
  | decide
  | (simp (config := {decide := true}) [Nat.properDivisors])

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

theorem totient_thirty : Nat.totient 30 = 8 := by
  first
  | decide
  | rfl
  | (have h : Nat.totient (2 * 15) = Nat.totient 2 * Nat.totient 15 :=
        Nat.totient_mul (by norm_num)
     have h2 : Nat.totient (3 * 5) = Nat.totient 3 * Nat.totient 5 :=
        Nat.totient_mul (by norm_num)
     have p2 : Nat.totient 2 = 2 - 1 := Nat.totient_prime (by norm_num)
     have p3 : Nat.totient 3 = 3 - 1 := Nat.totient_prime (by norm_num)
     have p5 : Nat.totient 5 = 5 - 1 := Nat.totient_prime (by norm_num)
     norm_num at h h2
     rw [h, h2, p2, p3, p5])

theorem totient_two_pow_succ (n : ℕ) : Nat.totient (2 ^ (n + 1)) = 2 ^ n := by
  have h := Nat.totient_prime_pow_succ Nat.prime_two n
  rw [h]
  simp

theorem orderOf_unit_zmod_dvd_totient (n : ℕ) [NeZero n] (u : (ZMod n)ˣ) : orderOf u ∣ Nat.totient n := by
  have h := orderOf_dvd_card (G := (ZMod n)ˣ) (x := u)
  rwa [ZMod.card_units_eq_totient] at h

theorem exists_primitive_root_zmod (p : ℕ) [Fact (Nat.Prime p)] : ∃ g : (ZMod p)ˣ, orderOf g = p - 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  refine ⟨g, ?_⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
  exact ZMod.card_units p

theorem zmod_neg_one_ne_one_of_ne_two (p : ℕ) [Fact (Nat.Prime p)] (h : p ≠ 2) : (-1 : ZMod p) ≠ 1 := by
  haveI : Fact (2 < p) := ⟨lt_of_le_of_ne (Fact.out : Nat.Prime p).two_le (Ne.symm h)⟩
  exact ZMod.neg_one_ne_one

theorem zmod_inv_eq_pow_sub_two (p : ℕ) [Fact (Nat.Prime p)] (x : ZMod p) (hx : x ≠ 0) : x⁻¹ = x ^ (p - 2) := by
  have h := ZMod.pow_card_sub_one_eq_one hx
  have hp : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have h2 : p - 1 = (p - 2) + 1 := by omega
  rw [h2, pow_succ] at h
  exact (eq_inv_of_mul_eq_one_left h).symm

theorem orderOf_neg_one_zmod (p : ℕ) [Fact (Nat.Prime p)] (h : p ≠ 2) : orderOf (-1 : ZMod p) = 2 := by
  rw [orderOf_neg_one, ZMod.ringChar_zmod_n, if_neg h]

theorem orderOf_three_zmod_seven : orderOf (3 : ZMod 7) = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

theorem int_modEq_mul_of_coprime_of_modEq_both (a b : ℤ) (m n : ℕ) (h : Nat.Coprime m n) (h1 : a ≡ b [ZMOD (m : ℤ)]) (h2 : a ≡ b [ZMOD (n : ℤ)]) : a ≡ b [ZMOD ((m * n : ℕ) : ℤ)] := by
  exact Int.modEq_iff_dvd.2 (by
    push_cast
    exact (Nat.isCoprime_iff_coprime.2 h).mul_dvd (Int.modEq_iff_dvd.1 h1) (Int.modEq_iff_dvd.1 h2))

theorem exists_unique_residue_lt (a n : ℕ) (hn : 0 < n) : ∃! r : ℕ, r < n ∧ a ≡ r [MOD n] := by
  refine ⟨a % n, ⟨Nat.mod_lt _ hn, ?_⟩, ?_⟩
  · exact (Nat.mod_modEq a n).symm
  · rintro r ⟨hr, h⟩
    have h2 : a % n = r % n := h
    rw [Nat.mod_eq_of_lt hr] at h2
    exact h2.symm

theorem no_int_sq_sub_two_sq_eq_three : ¬ ∃ x y : ℤ, x ^ 2 - 2 * y ^ 2 = 3 := by
  rintro ⟨x, y, h⟩
  have h2 := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast at h2
  generalize (x : ZMod 8) = a at h2
  generalize (y : ZMod 8) = b at h2
  revert a b
  decide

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

theorem nat_pow_add_four_mod_ten (n k : ℕ) (hk : 1 ≤ k) : n ^ (k + 4) % 10 = n ^ k % 10 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h5 : n ^ 5 % 10 = n % 10 := by
    have h : n % 10 < 10 := Nat.mod_lt _ (by norm_num)
    rw [Nat.pow_mod]
    generalize n % 10 = r at h ⊢
    interval_cases r <;> norm_num
  have h1 : n ^ (j + 1 + 4) = n ^ j * n ^ 5 := by ring
  have h2 : n ^ (j + 1) = n ^ j * n := by ring
  rw [h1, h2, Nat.mul_mod, h5, ← Nat.mul_mod]

theorem sq_dvd_succ_pow_sub_one_sub_mul (n : ℤ) (k : ℕ) : n ^ 2 ∣ (n + 1) ^ k - 1 - (k : ℤ) * n := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨(n+1)*c + k, ?_⟩
    have h : (n+1)^k = 1 + (k:ℤ)*n + n^2*c := by linarith
    push_cast
    rw [pow_succ, h]
    ring

theorem prime_mod_thirty_cases (p : ℕ) (hp : Nat.Prime p) (h : 5 < p) : p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 11 ∨ p % 30 = 13 ∨ p % 30 = 17 ∨ p % 30 = 19 ∨ p % 30 = 23 ∨ p % 30 = 29 := by
  have h2 : ¬ 2 ∣ p := by
    intro hd
    have := Nat.Prime.eq_one_or_self_of_dvd hp 2 hd
    omega
  have h3 : ¬ 3 ∣ p := by
    intro hd
    have := Nat.Prime.eq_one_or_self_of_dvd hp 3 hd
    omega
  have h5 : ¬ 5 ∣ p := by
    intro hd
    have := Nat.Prime.eq_one_or_self_of_dvd hp 5 hd
    omega
  have h2' : p % 2 ≠ 0 := fun h0 => h2 (Nat.dvd_of_mod_eq_zero h0)
  have h3' : p % 3 ≠ 0 := fun h0 => h3 (Nat.dvd_of_mod_eq_zero h0)
  have h5' : p % 5 ≠ 0 := fun h0 => h5 (Nat.dvd_of_mod_eq_zero h0)
  have e2 : p % 2 = (p % 30) % 2 := (Nat.mod_mod_of_dvd p (by norm_num : 2 ∣ 30)).symm
  have e3 : p % 3 = (p % 30) % 3 := (Nat.mod_mod_of_dvd p (by norm_num : 3 ∣ 30)).symm
  have e5 : p % 5 = (p % 30) % 5 := (Nat.mod_mod_of_dvd p (by norm_num : 5 ∣ 30)).symm
  have hr : p % 30 < 30 := Nat.mod_lt _ (by norm_num)
  clear h2 h3 h5 hp
  generalize p % 30 = r at *
  interval_cases r <;> omega

theorem not_prime_euler_polynomial_forty : ¬ Nat.Prime (40 ^ 2 + 40 + 41) := by
  first
    | norm_num
    | (intro h
       have h2 : (41:ℕ) ∣ 40 ^ 2 + 40 + 41 := by norm_num
       have := (Nat.prime_dvd_prime_iff_eq (by norm_num) h).mp h2
       norm_num at this)

theorem prime_two_pow_sixteen_add_one : Nat.Prime (2 ^ 16 + 1) := by
  norm_num

theorem prime_two_pow_thirteen_sub_one : Nat.Prime (2 ^ 13 - 1) := by
  norm_num

theorem not_prime_two_pow_twentythree_sub_one : ¬ Nat.Prime (2 ^ 23 - 1) := by
  intro h
  have h47 : 47 ∣ 2 ^ 23 - 1 := by norm_num
  have := h.eq_one_or_self_of_dvd 47 h47
  norm_num at this

theorem pseudoprime_341 : 2 ^ 340 ≡ 1 [MOD 341] ∧ ¬ Nat.Prime 341 := by
  constructor
  · have h : 2 ^ 10 ≡ 1 [MOD 341] := by
      norm_num [Nat.ModEq]
    have h2 : (2:ℕ) ^ 340 = (2 ^ 10) ^ 34 := by
      first
        | exact (pow_mul 2 10 34 : _)
        | rw [← pow_mul]
    rw [h2]
    have h3 := h.pow 34
    rwa [one_pow] at h3
  · norm_num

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

theorem sq_between_consecutive_not_square (n m : ℕ) (h1 : n ^ 2 < m) (h2 : m < (n + 1) ^ 2) : ¬ ∃ k : ℕ, k ^ 2 = m := by
  rintro ⟨k, rfl⟩
  rcases le_or_gt k n with h | h
  · have : k^2 ≤ n^2 := Nat.pow_le_pow_left h 2
    linarith
  · have h' : n + 1 ≤ k := h
    have : (n+1)^2 ≤ k^2 := Nat.pow_le_pow_left h' 2
    linarith

theorem exists_nat_prime_sum_two_squares (p : ℕ) (hp : Nat.Prime p) (h : p % 4 = 1) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := by
  haveI : Fact p.Prime := ⟨hp⟩
  exact Nat.Prime.sq_add_sq (by omega)

theorem gcd_eq_gcd_sub_nat (a b : ℕ) (h : b ≤ a) : Nat.gcd a b = Nat.gcd (a - b) b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  first
    | simp
    | (rw [Nat.gcd_comm, Nat.gcd_comm c b]; simp)
    | (rw [Nat.gcd_rec, Nat.gcd_rec c b]; simp [Nat.add_mod_left])

theorem dvd_of_sq_dvd_sq_nat (a b : ℕ) (h : a ^ 2 ∣ b ^ 2) : a ∣ b := by
  first
    | exact (Nat.pow_dvd_pow_iff (by norm_num)).mp h
    | exact (pow_dvd_pow_iff (by norm_num)).mp h
    | exact (Nat.pow_dvd_pow_iff_left (by norm_num)).mp h
    | exact (Nat.pow_dvd_pow_iff_left (by norm_num : 2 ≠ 0)).1 h

theorem prime_dvd_mul_prime_cases (p q r : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r) (h : p ∣ q * r) : p = q ∨ p = r := by
  rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h1
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq).mp h1)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp hr).mp h1)

theorem three_pow_mod_eight_cases (n : ℕ) : 3 ^ n % 8 = 1 ∨ 3 ^ n % 8 = 3 := by
  induction n with
  | zero => left; norm_num
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h
    · rw [h]; norm_num
    · rw [h]; norm_num

theorem two_pow_mul_six_modEq_one_nine (n : ℕ) : 2 ^ (6 * n) ≡ 1 [MOD 9] := by
  have h : (2:ℕ)^6 ≡ 1 [MOD 9] := by norm_num [Nat.ModEq]
  have := h.pow n
  rw [one_pow] at this
  rw [pow_mul]
  exact this

end NumberTheory
