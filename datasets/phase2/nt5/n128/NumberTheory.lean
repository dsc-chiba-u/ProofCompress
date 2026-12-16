import Mathlib

namespace NumberTheory

theorem gcd_add_mul_self (a b k : ℕ) : Nat.gcd a (b + k * a) = Nat.gcd a b := by
  first
  | exact Nat.gcd_add_mul_self a b k
  | simp
  | (rw [Nat.gcd_comm, Nat.gcd_comm a b]; simp)

theorem int_cube_mod_nine (n : ℤ) : n ^ 3 % 9 = 0 ∨ n ^ 3 % 9 = 1 ∨ n ^ 3 % 9 = 8 := by
  obtain ⟨r, k, hr0, hr9, hn⟩ : ∃ r k : ℤ, 0 ≤ r ∧ r < 9 ∧ n = 9*k + r :=
    ⟨n % 9, n / 9, Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num), by omega⟩
  have h : n^3 = r^3 + 9*(81*k^3 + 27*k^2*r + 3*k*r^2) := by
    rw [hn]; ring
  have h2 : n^3 % 9 = r^3 % 9 := by
    rw [h]
    omega
  rw [h2]
  interval_cases r <;> norm_num

theorem six_dvd_three_consecutive_product (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  apply Nat.dvd_of_mod_eq_zero
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem five_dvd_fifth_pow_sub_self (n : ℤ) : (5 : ℤ) ∣ n ^ 5 - n := by
  rw [Int.dvd_iff_emod_eq_zero]
  have h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h with h | h | h | h | h <;>
    simp [h, pow_succ, Int.sub_emod, Int.mul_emod]

theorem gcd_two_mul_add_one_succ_eq_one (n : ℕ) : Nat.gcd (2 * n + 1) (n + 1) = 1 := by
  have h1 : Nat.gcd (2 * n + 1) (n + 1) ∣ 2 * n + 1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (2 * n + 1) (n + 1) ∣ n + 1 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (2 * n + 1) (n + 1) ∣ 2 * (n + 1) := Dvd.dvd.mul_left h2 2
  have h4 : 2 * (n + 1) = (2 * n + 1) + 1 := by ring
  rw [h4] at h3
  have h5 : Nat.gcd (2 * n + 1) (n + 1) ∣ 1 := (Nat.dvd_add_right h1).mp h3
  exact Nat.dvd_one.mp h5

theorem coprime_add_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a + b) (a * b) := by
  have h1 : Nat.Coprime (a + b) a := by
    first
    | (rw [add_comm]; exact (Nat.coprime_add_self_left).2 h.symm)
    | simpa [Nat.coprime_comm, add_comm] using h
    | (simp [Nat.Coprime, Nat.gcd_comm, add_comm] at *; exact h.symm)
  have h2 : Nat.Coprime (a + b) b := by
    first
    | exact (Nat.coprime_add_self_left).2 h
    | simpa using h
  exact Nat.Coprime.mul_right h1 h2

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

theorem prime_mod_six_of_gt_three (p : ℕ) (hp : Nat.Prime p) (h : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := by
    intro hd
    have := (Nat.Prime.eq_one_or_self_of_dvd hp 2 hd)
    omega
  have h3 : ¬ 3 ∣ p := by
    intro hd
    have := (Nat.Prime.eq_one_or_self_of_dvd hp 3 hd)
    omega
  omega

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

theorem exists_simultaneous_congruence (m n a b : ℕ) (h : Nat.Coprime m n) : ∃ x : ℕ, x ≡ a [MOD m] ∧ x ≡ b [MOD n] := by
  exact ⟨(Nat.chineseRemainder h a b).1, (Nat.chineseRemainder h a b).2⟩

theorem exists_modular_inverse_of_coprime (a n : ℕ) (h : Nat.Coprime a n) : ∃ x : ℕ, a * x ≡ 1 [MOD n] := by
  have h' : Nat.gcd a n = 1 := h
  by_cases hn0 : n = 0
  · subst hn0
    have h1 : a = 1 := by simpa using h'
    subst h1
    exact ⟨1, by simp [Nat.ModEq]⟩
  · have hg : (1:ℤ) = (a:ℤ) * Nat.gcdA a n + (n:ℤ) * Nat.gcdB a n := by
      have := Nat.gcd_eq_gcd_ab a n
      rw [h'] at this
      exact_mod_cast this
    have hx : (((Nat.gcdA a n % (n:ℤ)).toNat : ℕ) : ℤ) = Nat.gcdA a n % (n:ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hn0))
    refine ⟨(Nat.gcdA a n % (n:ℤ)).toNat, ?_⟩
    rw [Nat.modEq_iff_dvd]
    simp only [Nat.cast_mul, Nat.cast_one, hx]
    rw [Int.emod_def]
    exact ⟨Nat.gcdB a n + (a:ℤ) * (Nat.gcdA a n / (n:ℤ)), by linear_combination hg⟩

theorem totient_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Nat.totient (p * q) = (p - 1) * (q - 1) := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr h), Nat.totient_prime hp, Nat.totient_prime hq]

theorem gcd_add_sub_dvd_two (a b : ℤ) (h : Int.gcd a b = 1) : Int.gcd (a + b) (a - b) ∣ 2 := by
  have hl : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ a + b := Int.gcd_dvd_left ..
  have hr : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ a - b := Int.gcd_dvd_right ..
  have h1 : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ 2 * a := by
    have e : 2 * a = (a + b) + (a - b) := by ring
    rw [e]
    exact dvd_add hl hr
  have h2 : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ 2 * b := by
    have e : 2 * b = (a + b) - (a - b) := by ring
    rw [e]
    exact dvd_sub hl hr
  have h3 : Int.gcd (a+b) (a-b) ∣ Int.gcd (2*a) (2*b) :=
    Int.dvd_gcd h1 h2
  rw [Int.gcd_mul_left, h] at h3
  first | exact h3 | simpa using h3

theorem two_pow_add_three_modEq_seven (n : ℕ) : 2 ^ (n + 3) ≡ 2 ^ n [MOD 7] := by
  have h : 2 ^ (n+3) = 2^n * 8 := by rw [pow_add]; norm_num
  rw [h]
  have h2 : (8:ℕ) ≡ 1 [MOD 7] := by decide
  calc 2^n * 8 ≡ 2^n * 1 [MOD 7] := h2.mul_left _
    _ = 2^n := mul_one _

theorem pythagorean_three_dvd_product (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : (3 : ℤ) ∣ a * b := by
  have key : a % 3 = 0 ∨ b % 3 = 0 := by
    by_contra hne
    push_neg at hne
    have h1 : (a^2 + b^2) % 3 = c^2 % 3 := by rw [h]
    have ha : a % 3 = 1 ∨ a % 3 = 2 := by omega
    have hb : b % 3 = 1 ∨ b % 3 = 2 := by omega
    have hc : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc | hc <;>
      simp [pow_two, Int.add_emod, Int.mul_emod, ha, hb, hc] at h1
  apply Int.dvd_of_emod_eq_zero
  rcases key with k | k
  · rw [Int.mul_emod, k]; simp
  · rw [Int.mul_emod, k]; simp

theorem card_multiples_in_Icc (n d : ℕ) (hd : 0 < d) : ((Finset.Icc 1 n).filter (fun k => d ∣ k)).card = n / d := by
  have h : Finset.Icc 1 n = Finset.Ioc 0 n := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    constructor <;> intro h <;> omega
  rw [h]
  exact Nat.Ioc_filter_dvd_card_eq_div n d

theorem prime_not_perfect_square (p : ℕ) (hp : Nat.Prime p) : ¬ ∃ r : ℕ, r ^ 2 = p := by
  rintro ⟨r, h⟩
  subst h
  have hd : r ∣ r ^ 2 := ⟨r, by ring⟩
  rcases hp.eq_one_or_self_of_dvd r hd with h | h
  · subst h
    norm_num at hp
  · have h2 := hp.two_le
    have hr : 2 ≤ r := by
      rw [h] at *
      omega
    nlinarith [hr, h, h2]

theorem fifth_pow_mod_ten (n : ℕ) : n ^ 5 % 10 = n % 10 := by
  have h : n % 10 < 10 := Nat.mod_lt _ (by norm_num)
  rw [Nat.pow_mod]
  generalize n % 10 = k at *
  interval_cases k <;> first | rfl | norm_num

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

theorem sum_three_cubes_mod_nine_ne_four (x y z : ℤ) : (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 4 := by
  intro h
  have key : ∀ a b c : ZMod 9, a^3 + b^3 + c^3 - 4 ≠ 0 := by decide
  obtain ⟨k, hk⟩ : (9:ℤ) ∣ x^3+y^3+z^3-4 := by omega
  have h2 : ((x^3+y^3+z^3-4 : ℤ) : ZMod 9) = ((9*k : ℤ) : ZMod 9) := by rw [hk]
  push_cast at h2
  have h9 : (9 : ZMod 9) = 0 := by decide
  rw [h9, zero_mul] at h2
  exact key _ _ _ h2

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

theorem two_pow_mod_seven_mem (n : ℕ) : 2 ^ n % 7 = 1 ∨ 2 ^ n % 7 = 2 ∨ 2 ^ n % 7 = 4 := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
    rw [h2]
    generalize 2 ^ k = m at ih ⊢
    omega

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

theorem coprime_factorial_succ_of_le (n k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ n) : Nat.Coprime (Nat.factorial n + 1) k := by
  have hk' : k ∣ Nat.factorial n := Nat.dvd_factorial (by omega) hk
  have h1 : Nat.gcd (Nat.factorial n + 1) k ∣ Nat.factorial n + 1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (Nat.factorial n + 1) k ∣ k := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (Nat.factorial n + 1) k ∣ Nat.factorial n := dvd_trans h2 hk'
  have h4 : Nat.gcd (Nat.factorial n + 1) k ∣ 1 := (Nat.dvd_add_right h3).mp h1
  exact Nat.dvd_one.mp h4

theorem gcd_sq_succ_sq_eq_one (n : ℕ) : Nat.gcd (n ^ 2) ((n + 1) ^ 2) = 1 := by
  have h : Nat.Coprime n (n+1) := by
    first
      | exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
      | simp
      | (show Nat.gcd n (n+1) = 1
         rw [Nat.gcd_comm, Nat.gcd_succ]
         simp)
  exact Nat.Coprime.pow 2 2 h

theorem gcd_two_mul_add_one_nine_mul_add_four (n : ℕ) : Nat.gcd (2 * n + 1) (9 * n + 4) = 1 := by
  have h : 9 * (2 * n + 1) = 2 * (9 * n + 4) + 1 := by ring
  have h1 : Nat.gcd (2 * n + 1) (9 * n + 4) ∣ 2 * (9 * n + 4) :=
    Dvd.dvd.mul_left (Nat.gcd_dvd_right _ _) 2
  have h2 : Nat.gcd (2 * n + 1) (9 * n + 4) ∣ 9 * (2 * n + 1) :=
    Dvd.dvd.mul_left (Nat.gcd_dvd_left _ _) 9
  rw [h] at h2
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h1).mp h2)

theorem gcd_even_consecutive_eq_two (n : ℕ) : Nat.gcd (2 * n) (2 * n + 2) = 2 := by
  have h : Nat.gcd (2*n) (2*(n+1)) = 2 * Nat.gcd n (n+1) := Nat.gcd_mul_left 2 n (n+1)
  have h2 : Nat.gcd n (n+1) = 1 := by
    first
      | simp
      | exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n))
  rw [h2] at h
  simpa [mul_add] using h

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

theorem exists_inverse_iff_gcd_eq_one (a n : ℤ) : (∃ x : ℤ, a * x ≡ 1 [ZMOD n]) ↔ Int.gcd a n = 1 := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hx
    rw [← Int.isCoprime_iff_gcd_eq_one]
    exact ⟨x, k, by linarith⟩
  · intro h
    rw [← Int.isCoprime_iff_gcd_eq_one] at h
    obtain ⟨u, v, huv⟩ := h
    refine ⟨u, ?_⟩
    rw [Int.modEq_iff_dvd]
    exact ⟨v, by linarith⟩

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

theorem totient_two_mul_of_odd (n : ℕ) (h : Odd n) : Nat.totient (2 * n) = Nat.totient n := by
  have hc : Nat.Coprime 2 n := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    have := Nat.odd_iff.mp h
    omega
  rw [Nat.totient_mul hc, Nat.totient_two, one_mul]

theorem gcd_two_pow_sub_one_eq (a b : ℕ) : Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ Nat.gcd a b - 1 := by
  have hgcd : ∀ d e w : ℕ, Nat.gcd d (e + d * w) = Nat.gcd d e := by
    intro d e w
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      have h2 := Nat.gcd_dvd_right d (e + d * w)
      have h3 : Nat.gcd d (e + d * w) ∣ d * w :=
        Dvd.dvd.mul_right (Nat.gcd_dvd_left _ _) _
      first
        | exact (Nat.dvd_add_left h3).mp h2
        | exact (Nat.dvd_add_right h3).mp h2
        | exact (Nat.dvd_add_iff_left h3).mpr h2
        | exact (dvd_add_left h3).mp h2
        | exact (dvd_add_right h3).mp h2
    · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      exact dvd_add (Nat.gcd_dvd_right _ _) (Dvd.dvd.mul_right (Nat.gcd_dvd_left _ _) _)
  have key : ∀ X Y : ℕ, 1 ≤ X → 1 ≤ Y → X * Y - 1 = X * (Y - 1) + (X - 1) := by
    intro X Y hX hY
    have hXY : 1 ≤ X * Y := Nat.mul_pos hX hY
    zify [hX, hY, hXY]
    ring
  have hpow : ∀ Y : ℕ, 1 ≤ Y → ∀ k : ℕ, Y - 1 ∣ Y ^ k - 1 := by
    intro Y hY k
    induction k with
    | zero => simp
    | succ k ih =>
      have hYk : 1 ≤ Y ^ k := Nat.one_le_pow _ _ hY
      rw [pow_succ, key _ _ hYk hY]
      exact dvd_add (Dvd.intro_left _ rfl) ih
  refine Nat.gcd.induction (P := fun a b => Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ Nat.gcd a b - 1) a b ?_ ?_
  · intro n
    simp
  · intro m n hm ih
    have hmain : Nat.gcd (2 ^ m - 1) (2 ^ n - 1) = Nat.gcd (2 ^ m - 1) (2 ^ (n % m) - 1) := by
      have hn : 2 ^ n = 2 ^ (n % m) * (2 ^ m) ^ (n / m) := by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      have hdvd : 2 ^ m - 1 ∣ (2 ^ m) ^ (n / m) - 1 :=
        hpow (2 ^ m) Nat.one_le_two_pow (n / m)
      obtain ⟨c, hc⟩ := hdvd
      have hX : 1 ≤ 2 ^ (n % m) := Nat.one_le_two_pow
      have hY : 1 ≤ (2 ^ m) ^ (n / m) := Nat.one_le_pow _ _ (by positivity)
      have e1 : 2 ^ n - 1 = (2 ^ (n % m) - 1) + (2 ^ m - 1) * (2 ^ (n % m) * c) := by
        rw [hn, key _ _ hX hY, hc]
        ring
      rw [e1, hgcd]
    rw [Nat.gcd_rec m n, ← ih, hmain]
    exact Nat.gcd_comm _ _

theorem sixtyfour_dvd_nine_pow_sub_eight_mul_sub_one (n : ℕ) : (64 : ℤ) ∣ 9 ^ n - 8 * (n : ℤ) - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨9*c + k, ?_⟩
    push_cast
    have : (9:ℤ)^k = 64*c + 8*k + 1 := by linarith
    rw [pow_succ, this]; ring

theorem fourteen_dvd_three_pow_add_five_pow (n : ℕ) : (14 : ℤ) ∣ 3 ^ (4 * n + 2) + 5 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    have h : (3:ℤ)^(4*(k+1)+2) + 5^(2*(k+1)+1) = 25*(3^(4*k+2)+5^(2*k+1)) + 56*3^(4*k+2) := by ring
    rw [h, hc]
    exact ⟨25*c + 4*3^(4*k+2), by ring⟩

theorem no_int_solution_sq_eq_three_mul_sq_add_two : ¬ ∃ x y : ℤ, y ^ 2 = 3 * x ^ 2 + 2 := by
  rintro ⟨x, y, h⟩
  have h2 := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at h2
  generalize (y : ZMod 3) = a at h2
  generalize (x : ZMod 3) = b at h2
  revert a b
  decide

theorem no_int_solution_sq_sub_seven_sq_eq_three : ¬ ∃ x y : ℤ, x ^ 2 - 7 * y ^ 2 = 3 := by
  rintro ⟨x, y, h⟩
  have h0 : x^2 = 3 + 7*y^2 := by linarith
  have h1 : x^2 % 7 = 3 := by
    rw [h0]
    have := Int.add_mul_emod_self_left 3 7 (y^2)
    rw [this]
    norm_num
  have h2 : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
  rw [pow_two, Int.mul_emod] at h1
  rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1

theorem exists_prime_gt_modEq_one (n k : ℕ) (hk : k ≠ 0) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≡ 1 [MOD k] := by
  exact Nat.exists_prime_gt_modEq_one n hk

theorem prime_iff_wilson_zmod (n : ℕ) (h : n ≠ 1) : Nat.Prime n ↔ (((n - 1).factorial : ℕ) : ZMod n) = -1 := by
  constructor
  · intro hp
    have := Fact.mk hp
    exact ZMod.wilsons_lemma (p := n)
  · intro hf
    exact Nat.prime_of_fac_equiv_neg_one hf h

theorem nine_dvd_iff_nine_dvd_digit_sum (n : ℕ) : 9 ∣ n ↔ 9 ∣ (Nat.digits 10 n).sum := by
  first
  | exact Nat.nine_dvd_iff n
  | (have h := Nat.modEq_nine_digits_sum n
     unfold Nat.ModEq at h
     omega)

theorem totient_prime_sq (p : ℕ) (hp : Nat.Prime p) : Nat.totient (p ^ 2) = p * (p - 1) := by
  have h : Nat.totient (p ^ (1+1)) = p ^ 1 * (p - 1) := Nat.totient_prime_pow_succ hp 1
  simpa using h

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

theorem prime_two_mul_add_one_four_mul_add_one_eq_three (p : ℕ) (hp : Nat.Prime p) (h1 : Nat.Prime (2 * p + 1)) (h2 : Nat.Prime (4 * p + 1)) : p = 3 := by
  have h2le := hp.two_le
  have : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases this with h | h | h
  · have := hp.eq_one_or_self_of_dvd 3 (by omega)
    omega
  · have := h1.eq_one_or_self_of_dvd 3 (by omega)
    omega
  · have := h2.eq_one_or_self_of_dvd 3 (by omega)
    omega

theorem not_prime_pow_four_add_sq_add_one (n : ℕ) (h : 2 ≤ n) : ¬ Nat.Prime (n ^ 4 + n ^ 2 + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 : (m + 2) ^ 4 + (m + 2) ^ 2 + 1 = (m ^ 2 + 3 * m + 3) * (m ^ 2 + 5 * m + 7) := by
    ring
  rw [h1, Nat.prime_mul_iff]
  rintro (⟨_, h⟩ | ⟨_, h⟩)
  · omega
  · omega

theorem pow_twelve_modEq_one_mod_ninety_one (n : ℕ) (h : Nat.Coprime n 91) : n ^ 12 ≡ 1 [MOD 91] := by
  have key : ∀ r < 91, Nat.Coprime r 91 → r ^ 12 % 91 = 1 := by
    decide +kernel
  have hr : Nat.Coprime (n % 91) 91 := by
    unfold Nat.Coprime at *
    rw [← Nat.gcd_rec 91 n, Nat.gcd_comm]
    exact h
  have h1 : n ^ 12 % 91 = (n % 91) ^ 12 % 91 := Nat.pow_mod n 12 91
  have h2 : n ^ 12 % 91 = 1 := by
    rw [h1]
    exact key _ (Nat.mod_lt _ (by norm_num)) hr
  exact h2

theorem prime_dvd_both_of_dvd_sum_two_squares_mod_four_three (p a b : ℕ) (hp : Nat.Prime p) (h4 : p % 4 = 3) (h : p ∣ a ^ 2 + b ^ 2) : p ∣ a ∧ p ∣ b := by
  haveI := Fact.mk hp
  have key : ∀ x y : ℕ, p ∣ x^2 + y^2 → p ∣ x := by
    intro x y hxy
    by_contra hx
    have hx' : (x : ZMod p) ≠ 0 := fun h => hx ((CharP.cast_eq_zero_iff (ZMod p) p x).mp h)
    have h0 : (x : ZMod p)^2 + (y : ZMod p)^2 = 0 := by
      have := (CharP.cast_eq_zero_iff (ZMod p) p _).mpr hxy
      push_cast at this
      exact this
    have hsq : IsSquare (-1 : ZMod p) := by
      refine ⟨(y : ZMod p) / x, ?_⟩
      field_simp
      first
        | linear_combination (-1 : ZMod p) * h0
        | linear_combination h0
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) h4
  refine ⟨key a b h, key b a ?_⟩
  rw [add_comm]
  exact h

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

theorem exists_dvd_sq_add_one_of_prime_mod_four_one (p : ℕ) (hp : Nat.Prime p) (h : p % 4 = 1) : ∃ x : ℤ, (p : ℤ) ∣ x ^ 2 + 1 := by
  haveI := Fact.mk hp
  obtain ⟨y, hy⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p % 4 ≠ 3)
  refine ⟨(y.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val]
  rw [sq]
  linear_combination (-1 : ZMod p) * hy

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

theorem eq_two_of_prime_pow_sub_one (a n : ℕ) (hn : 2 ≤ n) (h : Nat.Prime (a ^ n - 1)) : a = 2 := by
  by_contra hne
  by_cases ha : a ≤ 1
  · interval_cases a
    · have h0 : (0:ℕ) ^ n = 0 := zero_pow (by omega)
      have h00 : (0:ℕ) ^ n - 1 = 0 := by rw [h0]
      rw [h00] at h
      exact Nat.not_prime_zero h
    · have h00 : (1:ℕ) ^ n - 1 = 0 := by simp
      rw [h00] at h
      exact Nat.not_prime_zero h
  · have ha3 : 3 ≤ a := by omega
    have h1 : a - 1 ∣ a ^ n - 1 := by
      have e : 1 ≡ a [MOD a - 1] := (Nat.modEq_iff_dvd' (by omega)).mpr dvd_rfl
      have e2 := e.pow n
      have hle : 1 ^ n ≤ a ^ n := Nat.pow_le_pow_left (by omega) n
      have := (Nat.modEq_iff_dvd' hle).mp e2
      rwa [one_pow] at this
    rcases (Nat.dvd_prime h).mp h1 with h2 | h2
    · omega
    · have h3 : a ^ 2 ≤ a ^ n := Nat.pow_le_pow_right (by omega) hn
      have h4 : a ^ 2 = a * a := sq a
      have h5 : a < a ^ n := by nlinarith
      omega

theorem coprime_iff_forall_prime_dvd_not_dvd (a b : ℕ) : Nat.Coprime a b ↔ ∀ p : ℕ, Nat.Prime p → p ∣ a → ¬ p ∣ b := by
  constructor
  · intro h p hp ha hb
    have h1 : p ∣ Nat.gcd a b := Nat.dvd_gcd ha hb
    have h2 : Nat.gcd a b = 1 := h
    rw [h2] at h1
    exact hp.not_dvd_one h1
  · intro h
    exact Nat.coprime_of_dvd (fun k hk h1 => h k hk h1)

theorem gcd_three_mul_add_two_five_mul_add_three (n : ℕ) : Nat.gcd (3 * n + 2) (5 * n + 3) = 1 := by
  have h1 : Nat.gcd (3*n+2) (5*n+3) ∣ 3*n+2 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (3*n+2) (5*n+3) ∣ 5*n+3 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (3*n+2) (5*n+3) ∣ 5*(3*n+2) := Dvd.dvd.mul_left h1 5
  have h4 : Nat.gcd (3*n+2) (5*n+3) ∣ 3*(5*n+3) := Dvd.dvd.mul_left h2 3
  have h5 : 5*(3*n+2) = 3*(5*n+3) + 1 := by ring
  rw [h5] at h3
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h4).mp h3)

theorem gcd_two_pow_add_one_two_pow_add_three (n : ℕ) (h : 1 ≤ n) : Nat.gcd (2 ^ n + 1) (2 ^ n + 3) = 1 := by
  have h1 : Nat.gcd (2 ^ n + 1) (2 ^ n + 3) ∣ 2 ^ n + 1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (2 ^ n + 1) (2 ^ n + 3) ∣ 2 ^ n + 3 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (2 ^ n + 1) (2 ^ n + 3) ∣ 2 := by
    have e : 2 ^ n + 3 = (2 ^ n + 1) + 2 := by ring
    rw [e] at h2
    first
      | exact (Nat.dvd_add_right h1).mp h2
      | exact (Nat.dvd_add_iff_right h1).mpr h2
      | simpa using Nat.dvd_sub h2 h1
  have h4 : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  rcases (Nat.dvd_prime Nat.prime_two).1 h3 with h | h
  · exact h
  · rw [h] at h1
    omega

theorem pow_modEq_pow_mod_totient (a n k : ℕ) (h : Nat.Coprime a n) : a ^ k ≡ a ^ (k % Nat.totient n) [MOD n] := by
  have h1 := Nat.ModEq.pow_totient h
  have e : a ^ k = (a ^ Nat.totient n) ^ (k / Nat.totient n) * a ^ (k % Nat.totient n) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have h2 : (a ^ Nat.totient n) ^ (k / Nat.totient n) ≡ 1 ^ (k / Nat.totient n) [MOD n] := h1.pow _
  rw [one_pow] at h2
  have h3 := h2.mul_right (a ^ (k % Nat.totient n))
  rw [one_mul] at h3
  rw [e]
  exact h3

theorem sum_divisors_prime_pow_eq_sum_range (p k : ℕ) (hp : Nat.Prime p) : ∑ d ∈ Nat.divisors (p ^ k), d = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  first
  | (rw [Nat.sum_divisors_prime_pow hp])
  | (rw [Nat.divisors_prime_pow hp k, Finset.sum_map]; rfl)

theorem card_divisors_mul_of_coprime (m n : ℕ) (h : Nat.Coprime m n) : (Nat.divisors (m * n)).card = (Nat.divisors m).card * (Nat.divisors n).card := by
  first
  | exact Nat.Coprime.card_divisors_mul h
  | (have := (ArithmeticFunction.isMultiplicative_sigma (k := 0)).map_mul_of_coprime h
     simpa [ArithmeticFunction.sigma_zero_apply] using this)

theorem sum_properDivisors_prime (p : ℕ) (hp : Nat.Prime p) : ∑ i ∈ Nat.properDivisors p, i = 1 := by
  rw [Nat.Prime.properDivisors hp]
  simp

theorem totient_two_mul_of_two_dvd (n : ℕ) (h : 2 ∣ n) : Nat.totient (2 * n) = 2 * Nat.totient n := by
  first
    | exact Nat.totient_mul_of_dvd h
    | exact Nat.totient_mul_of_prime_of_dvd h

theorem two_dvd_totient_of_two_lt (n : ℕ) (h : 2 < n) : 2 ∣ Nat.totient n := by
  exact even_iff_two_dvd.mp (Nat.totient_even h)

theorem two_dvd_iff_last_digit_even (n : ℕ) : 2 ∣ n ↔ (n % 10 = 0 ∨ n % 10 = 2 ∨ n % 10 = 4 ∨ n % 10 = 6 ∨ n % 10 = 8) := by
  rw [Nat.dvd_iff_mod_eq_zero]
  omega

theorem modEq_three_digit_sum (n : ℕ) : n ≡ (Nat.digits 10 n).sum [MOD 3] := by
  exact Nat.modEq_digits_sum 3 10 (by norm_num) n

theorem factorial_dvd_prod_consecutive (n k : ℕ) : Nat.factorial k ∣ ∏ i ∈ Finset.range k, (n + 1 + i) := by
  have h := Nat.factorial_dvd_ascFactorial (n+1) k
  rw [Nat.ascFactorial_eq_prod_range] at h
  exact h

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

theorem no_int_sq_add_sq_eq_twentyone : ¬ ∃ x y : ℤ, x ^ 2 + y ^ 2 = 21 := by
  rintro ⟨x, y, h⟩
  have hx1 : x ≤ 4 := by nlinarith [sq_nonneg y, sq_nonneg (x - 5)]
  have hx2 : -4 ≤ x := by nlinarith [sq_nonneg y, sq_nonneg (x + 5)]
  have hy1 : y ≤ 4 := by nlinarith [sq_nonneg x, sq_nonneg (y - 5)]
  have hy2 : -4 ≤ y := by nlinarith [sq_nonneg x, sq_nonneg (y + 5)]
  interval_cases x <;> interval_cases y <;> first | omega | (norm_num at h)

theorem zmod_sq_eq_one_iff (p : ℕ) [Fact p.Prime] (x : ZMod p) : x ^ 2 = 1 ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro h
    have h2 : (x - 1) * (x + 1) = 0 := by
      have : (x - 1) * (x + 1) = x ^ 2 - 1 := by ring
      rw [this, h]; ring
    rcases mul_eq_zero.mp h2 with h3 | h3
    · left
      exact sub_eq_zero.mp h3
    · right
      exact eq_neg_of_add_eq_zero_left h3
  · rintro (h | h)
    · rw [h]; norm_num
    · rw [h]; norm_num

theorem modEq_of_mul_modEq_mul_coprime (a b c n : ℕ) (h : Nat.Coprime c n) (hab : c * a ≡ c * b [MOD n]) : a ≡ b [MOD n] := by
  first
    | exact Nat.ModEq.cancel_left_of_coprime h.symm hab
    | exact Nat.ModEq.cancel_left_of_coprime (by simpa [Nat.Coprime, Nat.gcd_comm] using h) hab
    | (have h1 := (Nat.modEq_iff_dvd).1 hab
       rw [← mul_sub] at h1
       have h2 : IsCoprime (n:ℤ) (c:ℤ) := Nat.isCoprime_iff_coprime.2 h.symm
       exact (Nat.modEq_iff_dvd).2 (h2.dvd_of_dvd_mul_left h1))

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

theorem prime_dvd_factorial_iff_le (p n : ℕ) (hp : Nat.Prime p) : p ∣ Nat.factorial n ↔ p ≤ n := by
  exact hp.dvd_factorial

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

theorem five_dvd_two_pow_four_mul_add_two_add_one (n : ℕ) : 5 ∣ 2 ^ (4 * n + 2) + 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : 2^(4*(n+1)+2) = 16 * 2^(4*n+2) := by
      rw [show 4*(n+1)+2 = (4*n+2)+4 by ring, pow_add]
      ring
    rw [h]
    generalize 2^(4*n+2) = x at ih ⊢
    omega

theorem prime_dvd_pow_imp_pow_dvd_pow (p a n : ℕ) (hp : Nat.Prime p) (h : p ∣ a ^ n) : p ^ n ∣ a ^ n := by
  exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) n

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

theorem perfect_six : Nat.Perfect 6 := by
  refine ⟨?_, by norm_num⟩
  first
    | decide
    | rfl
    | (have h : Nat.properDivisors 6 = {1, 2, 3} := by decide
       rw [h]; simp)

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

theorem crt_mod_four_seven (x : ℕ) (h4 : x % 4 = 3) (h7 : x % 7 = 4) : x % 28 = 11 := by
  omega

theorem no_int_solution_sq_sub_five_sq_eq_two : ¬ ∃ x y : ℤ, x ^ 2 - 5 * y ^ 2 = 2 := by
  rintro ⟨x, y, h⟩
  have h2 := congrArg (Int.cast : ℤ → ZMod 5) h
  push_cast at h2
  have key : ∀ a b : ZMod 5, a^2 - 5*b^2 ≠ 2 := by decide
  exact key _ _ h2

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

theorem ninety_nine_dvd_three_digit_reverse_sub (a b c : ℤ) : (99 : ℤ) ∣ (100 * a + 10 * b + c) - (100 * c + 10 * b + a) := by
  exact ⟨a - c, by ring⟩

theorem gcd_sq_add_one_succ_dvd_two (n : ℕ) : Nat.gcd (n ^ 2 + 1) (n + 1) ∣ 2 := by
  have h1 : Nat.gcd (n ^ 2 + 1) (n + 1) ∣ n ^ 2 + 1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (n ^ 2 + 1) (n + 1) ∣ n + 1 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (n ^ 2 + 1) (n + 1) ∣ (n + 1) * (n + 1) := Dvd.dvd.mul_right h2 _
  have e : (n + 1) * (n + 1) = (n ^ 2 + 1) + 2 * n := by ring
  rw [e] at h3
  have h4 : Nat.gcd (n ^ 2 + 1) (n + 1) ∣ 2 * n := (Nat.dvd_add_right h1).mp h3
  have h5 : Nat.gcd (n ^ 2 + 1) (n + 1) ∣ 2 * (n + 1) := Dvd.dvd.mul_left h2 2
  have e2 : 2 * (n + 1) = 2 * n + 2 := by ring
  rw [e2] at h5
  exact (Nat.dvd_add_right h4).mp h5

theorem prime_mod_eight_of_ne_two (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
  have h2 := hp.eq_two_or_odd
  rcases h2 with h2 | h2
  · exact absurd h2 h
  · omega

theorem int_modEq_of_mul_modEq_mul_gcd_one (a b c n : ℤ) (h : Int.gcd c n = 1) (hab : a * c ≡ b * c [ZMOD n]) : a ≡ b [ZMOD n] := by
  have hc : IsCoprime n c := (Int.isCoprime_iff_gcd_eq_one.mpr h).symm
  have h1 : n ∣ b * c - a * c := Int.modEq_iff_dvd.mp hab
  have h2 : n ∣ (b - a) * c := by
    have : (b - a) * c = b * c - a * c := by ring
    rw [this]; exact h1
  exact Int.modEq_iff_dvd.mpr (hc.dvd_of_dvd_mul_right h2)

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

theorem sum_divisors_eq_succ_iff_prime (n : ℕ) (h : 2 ≤ n) : ∑ d ∈ Nat.divisors n, d = n + 1 ↔ Nat.Prime n := by
  constructor
  · intro hs
    by_contra hp
    obtain ⟨m, hm, hm1, hmn⟩ := Nat.exists_dvd_of_not_prime2 h hp
    have hsub : ({1, m, n} : Finset ℕ) ⊆ n.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Nat.mem_divisors]
      rcases hx with rfl | rfl | rfl
      · exact ⟨one_dvd _, by omega⟩
      · exact ⟨hm, by omega⟩
      · exact ⟨dvd_rfl, by omega⟩
    have hsum : ∑ x ∈ ({1, m, n} : Finset ℕ), x = 1 + m + n := by
      rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_singleton]
      ring
    have h2 : ∑ x ∈ ({1, m, n} : Finset ℕ), x ≤ ∑ d ∈ n.divisors, d :=
      Finset.sum_le_sum_of_subset hsub
    omega
  · intro hp
    rw [Nat.Prime.sum_divisors hp]

theorem pythagorean_parametrization_identity (m n : ℤ) : (m ^ 2 - n ^ 2) ^ 2 + (2 * m * n) ^ 2 = (m ^ 2 + n ^ 2) ^ 2 := by
  ring

theorem not_prime_sq_sub_sq (a b : ℕ) (h : b + 2 ≤ a) : ¬ Nat.Prime (a ^ 2 - b ^ 2) := by
  obtain ⟨c, hc, hc2⟩ : ∃ c, a = b + c ∧ 2 ≤ c := ⟨a - b, by omega, by omega⟩
  subst hc
  have e : (b + c) ^ 2 - b ^ 2 = c * (2 * b + c) := by
    apply Nat.sub_eq_of_eq_add
    ring
  rw [e, Nat.prime_mul_iff]
  omega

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

theorem prime_sq_add_eight_eq_three (p : ℕ) (hp : Nat.Prime p) (h : Nat.Prime (p ^ 2 + 8)) : p = 3 := by
  by_contra hne
  have h3 : ¬ 3 ∣ p := by
    intro hd
    exact hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
  have hc : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hmod : (p ^ 2 + 8) % 3 = 0 := by
    rcases hc with h1 | h1
    · simp [Nat.add_mod, Nat.pow_mod, h1]
    · simp [Nat.add_mod, Nat.pow_mod, h1]
  have hd : 3 ∣ p ^ 2 + 8 := Nat.dvd_of_mod_eq_zero hmod
  have h4 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h).mp hd
  have := Nat.zero_le (p ^ 2)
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

theorem two_pow_add_twelve_modEq_mod_thirteen (n : ℕ) : 2 ^ (n + 12) ≡ 2 ^ n [MOD 13] := by
  have h : 2 ^ 12 ≡ 1 [MOD 13] := by
    unfold Nat.ModEq
    norm_num
  have h2 := Nat.ModEq.mul_left (2 ^ n) h
  rw [mul_one] at h2
  rw [pow_add]
  exact h2

theorem ten_pow_add_six_modEq_mod_seven (n : ℕ) : 10 ^ (n + 6) ≡ 10 ^ n [MOD 7] := by
  have h : 10 ^ 6 ≡ 1 [MOD 7] := by
    unfold Nat.ModEq
    norm_num
  calc 10 ^ (n+6) = 10^n * 10^6 := pow_add _ _ _
    _ ≡ 10^n * 1 [MOD 7] := Nat.ModEq.mul_left _ h
    _ = 10^n := mul_one _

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

theorem orderOf_unit_zmod_dvd_totient (n : ℕ) [NeZero n] (u : (ZMod n)ˣ) : orderOf u ∣ Nat.totient n := by
  have h : orderOf u ∣ Fintype.card (ZMod n)ˣ := orderOf_dvd_card
  rwa [ZMod.card_units_eq_totient] at h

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

theorem coprime_self_mul_add_one (n k : ℕ) : Nat.Coprime n (n * k + 1) := by
  show Nat.gcd n (n*k+1) = 1
  have h1 : Nat.gcd n (n*k+1) ∣ n := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd n (n*k+1) ∣ n*k+1 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd n (n*k+1) ∣ n*k := Dvd.dvd.mul_right h1 k
  have h4 : Nat.gcd n (n*k+1) ∣ 1 := (Nat.dvd_add_right h3).mp h2
  exact Nat.dvd_one.mp h4

theorem five_pow_modEq_one_mod_four (n : ℕ) : 5 ^ n ≡ 1 [MOD 4] := by
  have h : 5 ≡ 1 [MOD 4] := by decide
  have h2 := h.pow n
  rw [one_pow] at h2
  exact h2

end NumberTheory
