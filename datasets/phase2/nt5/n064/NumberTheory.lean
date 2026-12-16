import Mathlib

namespace NumberTheory

theorem gcd_add_mul_self (a b k : ℕ) : Nat.gcd a (b + k * a) = Nat.gcd a b := by
  first
  | exact Nat.gcd_add_mul_self a b k
  | simp
  | (rw [Nat.gcd_comm, Nat.gcd_comm a b]; simp)

theorem dvd_133_eleven_twelve_pow (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    have h1 : (11:ℕ)^(n+1+2) = 11^(n+2)*11 := by ring
    have h2 : (12:ℕ)^(2*(n+1)+1) = 12^(2*n+1)*144 := by
      rw [show 2*(n+1)+1 = (2*n+1)+2 by ring, pow_add]
      norm_num
    rw [h1, h2]
    exact ⟨11*k + 12^(2*n+1), by linarith⟩

theorem odd_sq_mod_eight (n : ℕ) (h : Odd n) : n ^ 2 % 8 = 1 := by
  obtain ⟨k, hk⟩ := h
  have h8 : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rw [Nat.pow_mod]
  rcases h8 with h | h | h | h <;> simp [h]

theorem not_prime_pow_four_add_four (n : ℕ) (h : 2 ≤ n) : ¬ Nat.Prime (n ^ 4 + 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e : (m + 2) ^ 4 + 4 = (m ^ 2 + 2 * m + 2) * (m ^ 2 + 6 * m + 10) := by ring
  rw [e]
  intro hp
  rcases Nat.prime_mul_iff.mp hp with ⟨_, h1⟩ | ⟨_, h1⟩
  · nlinarith [Nat.zero_le (m ^ 2), Nat.zero_le m]
  · nlinarith [Nat.zero_le (m ^ 2), Nat.zero_le m]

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

theorem exists_run_of_composites (n : ℕ) : ∃ m : ℕ, ∀ k : ℕ, 2 ≤ k → k ≤ n + 1 → ¬ Nat.Prime (m + k) := by
  refine ⟨Nat.factorial (n+1), fun k hk1 hk2 hp => ?_⟩
  have hd : k ∣ Nat.factorial (n+1) := Nat.dvd_factorial (by omega) hk2
  have h2 : k ∣ Nat.factorial (n+1) + k := dvd_add hd dvd_rfl
  rcases (Nat.dvd_prime hp).1 h2 with h | h
  · omega
  · have := Nat.factorial_pos (n+1)
    omega

theorem int_cube_mod_seven (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  have h : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rcases h with h | h | h | h | h | h | h <;>
  simp [pow_succ, Int.mul_emod, h]

theorem int_sq_mod_ten (n : ℤ) : n ^ 2 % 10 = 0 ∨ n ^ 2 % 10 = 1 ∨ n ^ 2 % 10 = 4 ∨ n ^ 2 % 10 = 5 ∨ n ^ 2 % 10 = 6 ∨ n ^ 2 % 10 = 9 := by
  have key : n^2 % 10 = (n%10)*(n%10) % 10 := by
    rw [pow_two, Int.mul_emod]
  have h : n % 10 = 0 ∨ n % 10 = 1 ∨ n % 10 = 2 ∨ n % 10 = 3 ∨ n % 10 = 4 ∨ n % 10 = 5 ∨ n % 10 = 6 ∨ n % 10 = 7 ∨ n % 10 = 8 ∨ n % 10 = 9 := by omega
  rw [key]
  rcases h with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num

theorem sum_three_squares_mod_eight_ne_seven (x y z : ℤ) : (x ^ 2 + y ^ 2 + z ^ 2) % 8 ≠ 7 := by
  have sq : ∀ x : ℤ, x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
    intro x
    have h : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
    rcases h with h|h|h|h|h|h|h|h <;> simp [pow_two, Int.mul_emod, h]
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

theorem seven_dvd_iff_seven_dvd_truncated (n : ℕ) : (7 : ℤ) ∣ (n : ℤ) ↔ (7 : ℤ) ∣ ((n / 10 : ℕ) : ℤ) - 2 * ((n % 10 : ℕ) : ℤ) := by
  have h := Nat.div_add_mod n 10
  have h2 : (n:ℤ) = 10 * ((n/10 : ℕ):ℤ) + ((n%10 : ℕ):ℤ) := by
    exact_mod_cast h.symm
  generalize ((n/10 : ℕ):ℤ) = a at *
  generalize ((n%10 : ℕ):ℤ) = b at *
  omega

theorem prime_sq_add_two_prime_eq_three (p : ℕ) (hp : Nat.Prime p) (h : Nat.Prime (p ^ 2 + 2)) : p = 3 := by
  by_contra hne
  have hdvd : 3 ∣ p ^ 2 + 2 := by
    have h3 : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases h3 with h3 | h3 | h3
    · exfalso
      have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h3
      rcases (Nat.Prime.eq_one_or_self_of_dvd hp 3 this) with h1 | h1
      · omega
      · exact hne h1.symm
    · apply Nat.dvd_of_mod_eq_zero
      simp [Nat.add_mod, Nat.pow_mod, h3]
    · apply Nat.dvd_of_mod_eq_zero
      simp [Nat.add_mod, Nat.pow_mod, h3]
  rcases (Nat.Prime.eq_one_or_self_of_dvd h 3 hdvd) with h1 | h1
  · omega
  · have h2 := hp.two_le
    nlinarith

theorem prime_dvd_sq_add_one_imp (p n : ℕ) (hp : Nat.Prime p) (h : p ∣ n ^ 2 + 1) : p = 2 ∨ p % 4 = 1 := by
  haveI := Fact.mk hp
  by_cases h2 : p = 2
  · left; exact h2
  · right
    have hsq : IsSquare (-1 : ZMod p) := ⟨(n : ZMod p), by
      have h0 : ((n ^ 2 + 1 : ℕ) : ZMod p) = 0 := by
        first
          | exact (ZMod.natCast_eq_zero_iff _ _).mpr h
          | exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr h
      push_cast at h0
      linear_combination (-1 : ZMod p) * h0⟩
    have h3 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
    have h4 := hp.eq_two_or_odd
    omega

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

theorem gcd_two_mul_add_one_nine_mul_add_four (n : ℕ) : Nat.gcd (2 * n + 1) (9 * n + 4) = 1 := by
  have h : 9 * (2 * n + 1) = 2 * (9 * n + 4) + 1 := by ring
  have h1 : Nat.gcd (2 * n + 1) (9 * n + 4) ∣ 2 * (9 * n + 4) :=
    Dvd.dvd.mul_left (Nat.gcd_dvd_right _ _) 2
  have h2 : Nat.gcd (2 * n + 1) (9 * n + 4) ∣ 9 * (2 * n + 1) :=
    Dvd.dvd.mul_left (Nat.gcd_dvd_left _ _) 9
  rw [h] at h2
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h1).mp h2)

theorem coprime_iff_exists_bezout (a b : ℕ) : Nat.Coprime a b ↔ ∃ x y : ℤ, (a : ℤ) * x + (b : ℤ) * y = 1 := by
  constructor
  · intro h
    refine ⟨Nat.gcdA a b, Nat.gcdB a b, ?_⟩
    have := Nat.gcd_eq_gcd_ab a b
    rw [h.gcd_eq_one] at this
    simpa using this.symm
  · rintro ⟨x, y, h⟩
    rw [← Nat.isCoprime_iff_coprime]
    exact ⟨x, y, by linarith⟩

theorem linear_congruence_solvable_iff (a b n : ℤ) : (∃ x : ℤ, a * x ≡ b [ZMOD n]) ↔ (Int.gcd a n : ℤ) ∣ b := by
  constructor
  · rintro ⟨x, hx⟩
    have h1 : n ∣ b - a * x := Int.modEq_iff_dvd.mp hx
    have h2 : (Int.gcd a n : ℤ) ∣ n := Int.gcd_dvd_right ..
    have h3 : (Int.gcd a n : ℤ) ∣ a := Int.gcd_dvd_left ..
    have h4 : b = (b - a * x) + a * x := by ring
    rw [h4]
    exact dvd_add (h2.trans h1) (h3.mul_right x)
  · rintro ⟨k, hk⟩
    refine ⟨Int.gcdA a n * k, ?_⟩
    apply Int.modEq_iff_dvd.mpr
    have hg := Int.gcd_eq_gcd_ab a n
    refine ⟨Int.gcdB a n * k, ?_⟩
    linear_combination hk + k * hg

theorem int_pow_prime_sub_one_modEq_one (p : ℕ) (hp : Nat.Prime p) (a : ℤ) (h : ¬ (p : ℤ) ∣ a) : a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ)] := by
  apply Int.ModEq.pow_card_sub_one_eq_one hp
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  first
    | exact ((Irreducible.coprime_iff_not_dvd hp'.irreducible).mpr h).symm
    | (rw [Int.isCoprime_iff_gcd_eq_one]
       have h1 : ((Int.gcd a p : ℕ) : ℤ) ∣ (p : ℤ) := Int.gcd_dvd_right ..
       have h2 : Int.gcd a p ∣ p := Int.natCast_dvd_natCast.mp h1
       rcases (Nat.dvd_prime hp).mp h2 with h3 | h3
       · exact h3
       · exfalso
         apply h
         have h4 : ((Int.gcd a p : ℕ) : ℤ) ∣ a := Int.gcd_dvd_left ..
         rw [h3] at h4
         exact h4)

theorem sixtyfour_dvd_nine_pow_sub_eight_mul_sub_one (n : ℕ) : (64 : ℤ) ∣ 9 ^ n - 8 * (n : ℤ) - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨9*c + k, ?_⟩
    push_cast
    have : (9:ℤ)^k = 64*c + 8*k + 1 := by linarith
    rw [pow_succ, this]; ring

theorem prime_iff_wilson_zmod (n : ℕ) (h : n ≠ 1) : Nat.Prime n ↔ (((n - 1).factorial : ℕ) : ZMod n) = -1 := by
  constructor
  · intro hp
    have := Fact.mk hp
    exact ZMod.wilsons_lemma (p := n)
  · intro hf
    exact Nat.prime_of_fac_equiv_neg_one hf h

theorem totient_two_pow (n : ℕ) (h : 0 < n) : Nat.totient (2 ^ n) = 2 ^ (n - 1) := by
  rw [Nat.totient_prime_pow Nat.prime_two h]
  norm_num

theorem zmod_isUnit_iff_coprime (a n : ℕ) : IsUnit (a : ZMod n) ↔ Nat.Coprime a n := by
  first
  | exact ZMod.isUnit_iff_coprime a n
  | exact (ZMod.isUnit_iff_coprime a n)
  | (rw [← ZMod.natCast_zmod_val (a : ZMod n)]; simp [ZMod.isUnit_iff_coprime])

theorem two_pow_hundred_mod_seven : 2 ^ 100 % 7 = 2 := by
  norm_num

theorem prime_cube_sub_one_eq_two (n : ℕ) (h : Nat.Prime (n ^ 3 - 1)) : n = 2 := by
  have hcases : n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
  have hn : 2 ≤ n := by
    rcases hcases with rfl | rfl | h2
    · exfalso
      have h0 : (0:ℕ)^3 - 1 = 0 := by norm_num
      rw [h0] at h
      exact Nat.not_prime_zero h
    · exfalso
      have h0 : (1:ℕ)^3 - 1 = 0 := by norm_num
      rw [h0] at h
      exact Nat.not_prime_zero h
    · exact h2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have key : (m+2)^3 - 1 = (m+1)*((m+2)^2+(m+2)+1) := by
    have : (m+2)^3 = (m+1)*((m+2)^2+(m+2)+1) + 1 := by ring
    rw [this, Nat.add_sub_cancel]
  rw [key] at h
  rcases Nat.prime_mul_iff.mp h with h1 | h1
  · exfalso
    have := h1.2
    nlinarith [sq_nonneg (m+2)]
  · have := h1.2
    omega

theorem not_prime_pow_four_add_sq_add_one (n : ℕ) (h : 2 ≤ n) : ¬ Nat.Prime (n ^ 4 + n ^ 2 + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 : (m + 2) ^ 4 + (m + 2) ^ 2 + 1 = (m ^ 2 + 3 * m + 3) * (m ^ 2 + 5 * m + 7) := by
    ring
  rw [h1, Nat.prime_mul_iff]
  rintro (⟨_, h⟩ | ⟨_, h⟩)
  · omega
  · omega

theorem not_sum_two_squares_of_mod_four_eq_three (n : ℕ) (h : n % 4 = 3) : ¬ ∃ a b : ℕ, a ^ 2 + b ^ 2 = n := by
  rintro ⟨a, b, hab⟩
  subst hab
  have key : (a^2+b^2) % 4 = ((a%4)^2 % 4 + (b%4)^2 % 4) % 4 := by
    rw [Nat.add_mod, Nat.pow_mod a, Nat.pow_mod b]
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rw [key] at h
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
    rw [ha, hb] at h <;> norm_num at h

theorem int_fourth_pow_mod_three (n : ℤ) : n ^ 4 % 3 = 0 ∨ n ^ 4 % 3 = 1 := by
  have h := (Int.mod_modEq n 3).pow 4
  unfold Int.ModEq at h
  have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rw [← h]
  rcases h3 with h0 | h1 | h2
  · rw [h0]; norm_num
  · rw [h1]; norm_num
  · rw [h2]; norm_num

theorem prime_mod_four_of_ne_two (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : p % 4 = 1 ∨ p % 4 = 3 := by
  have h2 := hp.eq_two_or_odd
  rcases h2 with h2 | h2
  · exact absurd h2 h
  · omega

theorem gcd_three_mul_add_two_five_mul_add_three (n : ℕ) : Nat.gcd (3 * n + 2) (5 * n + 3) = 1 := by
  have h1 : Nat.gcd (3*n+2) (5*n+3) ∣ 3*n+2 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (3*n+2) (5*n+3) ∣ 5*n+3 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (3*n+2) (5*n+3) ∣ 5*(3*n+2) := Dvd.dvd.mul_left h1 5
  have h4 : Nat.gcd (3*n+2) (5*n+3) ∣ 3*(5*n+3) := Dvd.dvd.mul_left h2 3
  have h5 : 5*(3*n+2) = 3*(5*n+3) + 1 := by ring
  rw [h5] at h3
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h4).mp h3)

theorem sum_properDivisors_prime (p : ℕ) (hp : Nat.Prime p) : ∑ i ∈ Nat.properDivisors p, i = 1 := by
  rw [Nat.Prime.properDivisors hp]
  simp

theorem modEq_three_digit_sum (n : ℕ) : n ≡ (Nat.digits 10 n).sum [MOD 3] := by
  exact Nat.modEq_digits_sum 3 10 (by norm_num) n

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

theorem coprime_fib_succ (n : ℕ) : Nat.Coprime (Nat.fib n) (Nat.fib (n + 1)) := by
  first
  | exact Nat.fib_coprime_fib_succ n
  | (induction n with
     | zero => simp
     | succ n ih =>
       rw [Nat.fib_add_two]
       have h := ih.symm
       simpa [Nat.coprime_add_self_right] using h)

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

theorem not_prime_one_thousand_one : ¬ Nat.Prime 1001 := by
  norm_num

theorem prime_triple_p_add_four_add_eight (p : ℕ) (hp : Nat.Prime p) (h4 : Nat.Prime (p + 4)) (h8 : Nat.Prime (p + 8)) : p = 3 := by
  have h2 := hp.two_le
  have : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases this with h | h | h
  · have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases hp.eq_one_or_self_of_dvd 3 this with h' | h'
    · omega
    · omega
  · have : 3 ∣ p + 8 := by omega
    rcases h8.eq_one_or_self_of_dvd 3 this with h' | h'
    · omega
    · omega
  · have : 3 ∣ p + 4 := by omega
    rcases h4.eq_one_or_self_of_dvd 3 this with h' | h'
    · omega
    · omega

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

theorem nine_dvd_two_digit_reverse_sub (a b : ℤ) : (9 : ℤ) ∣ (10 * a + b) - (10 * b + a) := by
  exact ⟨a - b, by ring⟩

theorem prime_mod_eight_of_ne_two (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
  have h2 := hp.eq_two_or_odd
  rcases h2 with h2 | h2
  · exact absurd h2 h
  · omega

theorem sixteen_dvd_iff_sixteen_dvd_mod_ten_thousand (n : ℕ) : 16 ∣ n ↔ 16 ∣ n % 10000 := by
  omega

theorem eight_dvd_prime_sq_sub_one (p : ℕ) (hp : Nat.Prime p) (h : 3 ≤ p) : 8 ∣ p ^ 2 - 1 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h8 : p ^ 2 % 8 = 1 := by
    have : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    rcases this with h | h | h | h <;> simp [pow_two, Nat.mul_mod, h]
  have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
  omega

theorem int_sq_mod_thirteen (n : ℤ) : n ^ 2 % 13 = 0 ∨ n ^ 2 % 13 = 1 ∨ n ^ 2 % 13 = 3 ∨ n ^ 2 % 13 = 4 ∨ n ^ 2 % 13 = 9 ∨ n ^ 2 % 13 = 10 ∨ n ^ 2 % 13 = 12 := by
  have h : n % 13 = 0 ∨ n % 13 = 1 ∨ n % 13 = 2 ∨ n % 13 = 3 ∨ n % 13 = 4 ∨ n % 13 = 5 ∨ n % 13 = 6 ∨ n % 13 = 7 ∨ n % 13 = 8 ∨ n % 13 = 9 ∨ n % 13 = 10 ∨ n % 13 = 11 ∨ n % 13 = 12 := by omega
  rw [pow_two, Int.mul_emod]
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]

theorem int_fourth_pow_mod_eight (n : ℤ) : n ^ 4 % 8 = 0 ∨ n ^ 4 % 8 = 1 := by
  have h : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;>
    simp [pow_succ, Int.mul_emod, h]

theorem gcd_self_add_two_dvd_two (n : ℕ) : Nat.gcd n (n + 2) ∣ 2 := by
  have h1 := Nat.gcd_dvd_left n (n+2)
  have h2 := Nat.gcd_dvd_right n (n+2)
  first
    | exact (Nat.dvd_add_right h1).mp h2
    | simpa using Nat.dvd_sub' h2 h1
    | simpa using Nat.dvd_sub h2 h1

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

theorem lcm_eighty_four_ninety : Nat.lcm 84 90 = 1260 := by
  first
    | norm_num
    | decide
    | rfl
    | norm_num [Nat.lcm]

theorem zmod_mul_pow_sub_two_eq_one (p : ℕ) [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) : a * a ^ (p - 2) = 1 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h : p - 1 = (p - 2) + 1 := by omega
  rw [← pow_succ', ← h]
  exact ZMod.pow_card_sub_one_eq_one ha

theorem modEq_lcm_of_modEq_of_modEq (a b m n : ℕ) (hm : a ≡ b [MOD m]) (hn : a ≡ b [MOD n]) : a ≡ b [MOD Nat.lcm m n] := by
  rw [Nat.modEq_iff_dvd] at hm hn ⊢
  rw [Int.natCast_dvd] at hm hn ⊢
  exact Nat.lcm_dvd hm hn

theorem exists_dvd_among_consecutive (n a : ℕ) (hn : 0 < n) : ∃ k : ℕ, a ≤ k ∧ k < a + n ∧ n ∣ k := by
  refine ⟨n * ((a + n - 1) / n), ?_, ?_, ?_⟩
  · have h1 := Nat.div_add_mod (a + n - 1) n
    have h2 := Nat.mod_lt (a + n - 1) hn
    omega
  · have h1 := Nat.div_add_mod (a + n - 1) n
    have h2 := Nat.mod_lt (a + n - 1) hn
    omega
  · exact Dvd.intro _ rfl

end NumberTheory
