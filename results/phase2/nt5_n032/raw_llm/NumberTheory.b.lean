import Mathlib

namespace NumberTheory

theorem prime_triple_p_add_two_add_four (p : ℕ) (hp : Nat.Prime p) (h2 : Nat.Prime (p + 2)) (h4 : Nat.Prime (p + 4)) : p = 3 := by
  obtain h | h | h : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  · have h3 : 3 ∣ p := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3
    omega
  · have h3 : 3 ∣ p + 2 := by omega
    have h5 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h2).mp h3
    have h1 : p = 1 := by omega
    subst h1
    exact absurd hp Nat.not_prime_one
  · have h3 : 3 ∣ p + 4 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h4).mp h3
    omega

theorem totient_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Nat.totient (p * q) = (p - 1) * (q - 1) := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr h), Nat.totient_prime hp, Nat.totient_prime hq]

theorem two_pow_add_three_modEq_seven (n : ℕ) : 2 ^ (n + 3) ≡ 2 ^ n [MOD 7] := by
  have h : 2 ^ (n+3) = 2^n * 8 := by rw [pow_add]; norm_num
  rw [h]
  have h2 : (8:ℕ) ≡ 1 [MOD 7] := by decide
  calc 2^n * 8 ≡ 2^n * 1 [MOD 7] := h2.mul_left _
    _ = 2^n := mul_one _

theorem pow_emod_cases (n m : ℤ) (k : ℕ) (hm : 0 < m) (P : ℤ → Prop)
    (h : ∀ r : Fin m.toNat, P (((r : ℕ) : ℤ) ^ k % m)) : P (n ^ k % m) := by
  have h0 := Int.emod_nonneg n hm.ne'
  have h1 := Int.emod_lt_of_pos n hm
  have : P ((((n % m).toNat : ℕ) : ℤ) ^ k % m) := h ⟨(n % m).toNat, by omega⟩
  have e : (n % m) ^ k % m = n ^ k % m := (Int.mod_modEq n m).pow k
  rwa [Int.toNat_of_nonneg h0, e] at this

theorem int_cube_mod_seven (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := pow_emod_cases n 7 3 (by norm_num) (fun v => v = 0 ∨ v = 1 ∨ v = 6) (by decide)

theorem int_sq_mod_ten (n : ℤ) : n ^ 2 % 10 = 0 ∨ n ^ 2 % 10 = 1 ∨ n ^ 2 % 10 = 4 ∨ n ^ 2 % 10 = 5 ∨ n ^ 2 % 10 = 6 ∨ n ^ 2 % 10 = 9 := pow_emod_cases n 10 2 (by norm_num)
    (fun v => v = 0 ∨ v = 1 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 9) (by decide)

theorem sum_three_squares_mod_eight_ne_seven (x y z : ℤ) : (x ^ 2 + y ^ 2 + z ^ 2) % 8 ≠ 7 := by
  have sq : ∀ x : ℤ, x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := fun x =>
    pow_emod_cases x 8 2 (by norm_num) (fun v => v = 0 ∨ v = 1 ∨ v = 4) (by decide)
  have ha := sq x
  have hb := sq y
  have hc := sq z
  omega

theorem three_dvd_both_of_dvd_sum_two_squares (a b : ℤ) (h : (3 : ℤ) ∣ a ^ 2 + b ^ 2) : (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b := by
  have key : ∀ x y : ZMod 3, x^2 + y^2 = 0 → x = 0 ∧ y = 0 := by decide
  have h0 : ((3:ℕ):ℤ) ∣ a^2 + b^2 := by exact_mod_cast h
  have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a^2+b^2) 3).2 h0
  push_cast at h1
  obtain ⟨ha, hb⟩ := key _ _ h1
  have ha' := (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).1 ha
  have hb' := (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).1 hb
  constructor
  · exact_mod_cast ha'
  · exact_mod_cast hb'

theorem thirteen_dvd_pow_twenty_seven_sub_one (n : ℕ) : (13 : ℤ) ∣ 27 ^ n - 1 := by
  have h : (27 : ℤ) - 1 ∣ 27 ^ n - 1 ^ n := sub_dvd_pow_sub_pow _ _ _
  rw [one_pow] at h
  refine dvd_trans ?_ h
  norm_num

theorem exists_prime_between_and_factorial_succ (n : ℕ) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ Nat.factorial n + 1 := by
  have hpos : 0 < Nat.factorial n := Nat.factorial_pos n
  have hne : Nat.factorial n + 1 ≠ 1 := by omega
  have hp : Nat.Prime (Nat.factorial n + 1).minFac := Nat.minFac_prime hne
  refine ⟨(Nat.factorial n + 1).minFac, hp, ?_, ?_⟩
  · by_contra h
    have h' := not_lt.mp h
    have h1 : (Nat.factorial n + 1).minFac ∣ Nat.factorial n := Nat.dvd_factorial hp.pos h'
    have h2 : (Nat.factorial n + 1).minFac ∣ Nat.factorial n + 1 := Nat.minFac_dvd _
    have h3 : (Nat.factorial n + 1).minFac ∣ 1 := by
      first
        | exact (Nat.dvd_add_right h1).mp h2
        | exact (Nat.dvd_add_iff_right h1).mpr h2
        | exact (dvd_add_right h1).mp h2
    exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
  · exact Nat.minFac_le (by omega)

theorem zmod_pow_mul_pow_eq_one_of_add (p : ℕ) [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) (m n : ℕ) (h : m + n = p - 1) : a ^ m * a ^ n = 1 := by
  rw [← pow_add, h]
  exact ZMod.pow_card_sub_one_eq_one ha

theorem int_pow_prime_sub_one_modEq_one (p : ℕ) (hp : Nat.Prime p) (a : ℤ) (h : ¬ (p : ℤ) ∣ a) : a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ)] := by
  haveI := Fact.mk hp
  rw [← ZMod.intCast_eq_intCast_iff]
  simpa using zmod_pow_mul_pow_eq_one_of_add p a (by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]) 0 (p - 1) (zero_add _)

theorem zmod_isUnit_iff_coprime (a n : ℕ) : IsUnit (a : ZMod n) ↔ Nat.Coprime a n := by
  first
  | exact ZMod.isUnit_iff_coprime a n
  | exact (ZMod.isUnit_iff_coprime a n)
  | (rw [← ZMod.natCast_zmod_val (a : ZMod n)]; simp [ZMod.isUnit_iff_coprime])

theorem two_pow_hundred_mod_seven : 2 ^ 100 % 7 = 2 := by
  norm_num

theorem int_fourth_pow_mod_three (n : ℤ) : n ^ 4 % 3 = 0 ∨ n ^ 4 % 3 = 1 := pow_emod_cases n 3 4 (by norm_num) (fun v => v = 0 ∨ v = 1) (by decide)

theorem gcd_dvd_of_lin (x y a b c : ℕ) (h : a * x = b * y + c) : Nat.gcd x y ∣ c := by
  have := Dvd.dvd.mul_left (Nat.gcd_dvd_left x y) a
  rw [h] at this
  exact (Nat.dvd_add_right (Dvd.dvd.mul_left (Nat.gcd_dvd_right x y) b)).mp this

theorem gcd_three_mul_add_two_five_mul_add_three (n : ℕ) : Nat.gcd (3 * n + 2) (5 * n + 3) = 1 := Nat.dvd_one.mp (gcd_dvd_of_lin _ _ 5 3 1 (by ring))

theorem sum_properDivisors_prime (p : ℕ) (hp : Nat.Prime p) : ∑ i ∈ Nat.properDivisors p, i = 1 := by
  rw [Nat.Prime.properDivisors hp]
  simp

theorem sq_dvd_succ_pow_sub_one (n : ℕ) : (n : ℤ) ^ 2 ∣ ((n : ℤ) + 1) ^ n - 1 := by
  have key : ∀ k : ℕ, (n:ℤ)^2 ∣ ((n:ℤ)+1)^k - 1 - (k:ℤ)*n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : ((n:ℤ)+1)^(k+1) - 1 - ((k+1:ℕ):ℤ)*n
          = ((n:ℤ)+1)*(((n:ℤ)+1)^k - 1 - (k:ℤ)*n) + (k:ℤ)*(n:ℤ)^2 := by
        push_cast; ring
      rw [e]
      exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_left _ _)
  have h1 := key n
  have h2 : (n:ℤ)^2 ∣ (n:ℤ)*n := ⟨1, by ring⟩
  have h3 := dvd_add h1 h2
  have e : ((n:ℤ)+1)^n - 1 = (((n:ℤ)+1)^n - 1 - (n:ℤ)*n) + (n:ℤ)*n := by ring
  rw [e]
  exact h3

theorem two_pow_mod_nine_mem (n : ℕ) : 2 ^ n % 9 = 1 ∨ 2 ^ n % 9 = 2 ∨ 2 ^ n % 9 = 4 ∨ 2 ^ n % 9 = 5 ∨ 2 ^ n % 9 = 7 ∨ 2 ^ n % 9 = 8 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

theorem thirteen_dvd_four_pow_add_three_pow (n : ℕ) : 13 ∣ 4 ^ (2 * n + 1) + 3 ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : 4 ^ (2 * (n + 1) + 1) + 3 ^ (n + 1 + 2)
        = 3 * (4 ^ (2 * n + 1) + 3 ^ (n + 2)) + 13 * 4 ^ (2 * n + 1) := by
      have e1 : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by ring
      have e2 : n + 1 + 2 = (n + 2) + 1 := by ring
      rw [e1, e2, pow_add, pow_succ]
      ring
    rw [h1]
    exact dvd_add (dvd_mul_of_dvd_right ih 3) (dvd_mul_right 13 _)

theorem coprime_of_mul_modEq_one (a b n : ℕ) (h : a * b ≡ 1 [MOD n]) : Nat.Coprime a n := by
  have h2 : Nat.Coprime (a * b) n := by
    unfold Nat.Coprime
    rw [h.gcd_eq]
    simp
  exact Nat.Coprime.coprime_dvd_left (dvd_mul_right a b) h2

theorem prime_dvd_central_binom_of_lt_le (p n : ℕ) (hp : Nat.Prime p) (h1 : n < p) (h2 : p ≤ 2 * n) : p ∣ Nat.choose (2 * n) n := by
  have h : Nat.choose (2*n) n * Nat.factorial n * Nat.factorial (2*n-n) = Nat.factorial (2*n) :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have e : 2*n-n = n := by omega
  rw [e] at h
  have hd : p ∣ Nat.factorial (2*n) := (hp.dvd_factorial).2 h2
  rw [← h] at hd
  have hn : ¬ p ∣ Nat.factorial n := fun h' => absurd ((hp.dvd_factorial).1 h') (by omega)
  rcases (Nat.Prime.dvd_mul hp).1 hd with h3 | h3
  · rcases (Nat.Prime.dvd_mul hp).1 h3 with h4 | h4
    · exact h4
    · exact absurd h4 hn
  · exact absurd h3 hn

theorem totient_thirty_six : Nat.totient 36 = 12 := by
  have h4 : Nat.totient (2^2) = 2^(2-1)*(2-1) :=
    Nat.totient_prime_pow Nat.prime_two (by norm_num)
  have h9 : Nat.totient (3^2) = 3^(2-1)*(3-1) :=
    Nat.totient_prime_pow Nat.prime_three (by norm_num)
  norm_num at h4 h9
  have h : (36:ℕ) = 4 * 9 := by norm_num
  rw [h, Nat.totient_mul (by norm_num), h4, h9]

theorem prime_fourth_pow_sub_one_dvd_240 (p : ℕ) (hp : Nat.Prime p) (h : 7 ≤ p) : 240 ∣ p ^ 4 - 1 := by
  have h2 : p % 2 ≠ 0 := by
    intro h0
    have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have h3 : p % 3 ≠ 0 := by
    intro h0
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have h5 : p % 5 ≠ 0 := by
    intro h0
    have := hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have aux : ∀ r : ℕ, r < 240 → r % 2 ≠ 0 → r % 3 ≠ 0 → r % 5 ≠ 0 → r ^ 4 % 240 = 1 := by
    intro r hr a b c
    interval_cases r <;> omega
  have key : p ^ 4 % 240 = 1 := by
    have e : p ^ 4 % 240 = (p % 240) ^ 4 % 240 := Nat.pow_mod _ _ _
    rw [e]
    apply aux
    · omega
    · omega
    · omega
    · omega
  have hpos : 1 ≤ p ^ 4 := Nat.one_le_pow _ _ hp.pos
  omega

theorem sixteen_dvd_iff_sixteen_dvd_mod_ten_thousand (n : ℕ) : 16 ∣ n ↔ 16 ∣ n % 10000 := by
  omega

theorem gcd_self_add_two_dvd_two (n : ℕ) : Nat.gcd n (n + 2) ∣ 2 := by
  rw [Nat.gcd_comm]
  exact gcd_dvd_of_lin _ _ 1 1 2 (by ring)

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
  have h3 : ∀ m : ℕ, 3 ∣ 2^(2*m+1)+1 := by
    intro m
    induction m with
    | zero => norm_num
    | succ k ih =>
      have e : 2^(2*(k+1)+1) = 2^(2*k+1)*4 := by ring
      rw [e]
      omega
  have h := hp.eq_one_or_self_of_dvd 3 (h3 n)
  have h8 : 8 ≤ 2^(2*n+1) := by
    calc 8 = 2^3 := by norm_num
      _ ≤ 2^(2*n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem prime_succ_prime_eq_two (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : q = p + 1) : p = 2 := by
  rcases hp.eq_two_or_odd' with h2 | ho
  · exact h2
  · exfalso
    obtain ⟨k, hk⟩ := ho
    have hd : 2 ∣ q := ⟨k+1, by omega⟩
    rcases hq.eq_one_or_self_of_dvd 2 hd with h1 | h1
    · omega
    · have : p = 1 := by omega
      rw [this] at hp
      exact Nat.not_prime_one hp

theorem sum_divisors_twenty : ∑ d ∈ Nat.divisors 20, d = 42 := by
  first
  | decide
  | rfl
  | simp [Nat.divisors, Finset.sum_filter, Finset.sum_Ico_succ_top]

theorem zmod_mul_pow_sub_two_eq_one (p : ℕ) [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) : a * a ^ (p - 2) = 1 := by
  simpa using zmod_pow_mul_pow_eq_one_of_add p a ha 1 (p - 2) (by have := (Fact.out : p.Prime).two_le; omega)

theorem modEq_lcm_of_modEq_of_modEq (a b m n : ℕ) (hm : a ≡ b [MOD m]) (hn : a ≡ b [MOD n]) : a ≡ b [MOD Nat.lcm m n] := by
  rw [Nat.modEq_iff_dvd] at hm hn ⊢
  rw [Int.natCast_dvd] at hm hn ⊢
  exact Nat.lcm_dvd hm hn

end NumberTheory
