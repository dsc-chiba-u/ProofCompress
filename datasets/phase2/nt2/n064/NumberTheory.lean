import Mathlib

namespace NumberTheory

theorem six_dvd_cube_sub_self (n : ℤ) : 6 ∣ n ^ 3 - n := by
  apply Int.dvd_of_emod_eq_zero
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;>
    simp [h, pow_succ, Int.sub_emod, Int.mul_emod]

theorem two_dvd_mul_succ (n : ℕ) : 2 ∣ n * (n + 1) := by
  exact even_iff_two_dvd.mp (Nat.even_mul_succ_self n)

theorem six_dvd_three_consecutive_product (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  apply Nat.dvd_of_mod_eq_zero
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;>
    simp [Nat.mul_mod, Nat.add_mod, h]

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

theorem dvd_133_eleven_twelve (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    have h1 : (11:ℕ)^(n+1+2) = 11 * 11^(n+2) := by ring
    have h2 : (12:ℕ)^(2*(n+1)+1) = 144 * 12^(2*n+1) := by ring
    rw [h1, h2]
    exact ⟨11*k + 12^(2*n+1), by linarith⟩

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

theorem int_eq_pm_sq_of_coprime_mul_eq_sq (a b c : ℤ) (h : IsCoprime a b) (heq : a * b = c ^ 2) : ∃ a0 : ℤ, a = a0 ^ 2 ∨ a = -a0 ^ 2 := by
  first
    | exact Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp h) heq
    | exact Int.sq_of_coprime h heq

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

theorem coprime_add_mul_self_of_coprime (a b k : ℕ) (h : Nat.Coprime a b) : Nat.Coprime a (b + k * a) := by
  first
    | exact (Nat.coprime_add_mul_right_right a b k).mpr h
    | exact Nat.Coprime.add_mul_right_right h k
    | simpa using h
    | (unfold Nat.Coprime at *; rw [Nat.gcd_add_mul_right_right]; exact h)

theorem prime_one_thousand_nine : Nat.Prime 1009 := by norm_num

theorem int_cube_emod_seven_cases (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  have h : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rcases h with h | h | h | h | h | h | h <;> simp [pow_succ, Int.mul_emod, h]

theorem int_sum_two_cubes_emod_nine_ne_four (x y : ℤ) : (x ^ 3 + y ^ 3) % 9 ≠ 4 := by
  intro h
  have key : ∀ a b : ZMod 9, a^3 + b^3 ≠ 4 := by decide
  have h2 := ZMod.intCast_mod (x^3+y^3) 9
  rw [show ((9:ℕ):ℤ) = 9 from rfl, h] at h2
  push_cast at h2
  exact key (x : ZMod 9) (y : ZMod 9) h2.symm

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

theorem prime_dvd_prime_pow_eq (p q k : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ∣ q ^ k) : p = q := by
  exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)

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

theorem factorial_ten_mod_eleven : Nat.factorial 10 % 11 = 10 := by
  norm_num [Nat.factorial]

theorem prime_sq_mod_eight (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : p ^ 2 % 8 = 1 := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | h2
    · exact absurd h2 h
    · exact h2
  have h8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rw [Nat.pow_mod]
  rcases h8 with h | h | h | h <;> simp [h]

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

theorem gcd_three_mul_add_two_five_mul_add_three (n : ℕ) : Nat.gcd (3 * n + 2) (5 * n + 3) = 1 := by
  have h1 : Nat.gcd (3 * n + 2) (5 * n + 3) ∣ 3 * n + 2 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (3 * n + 2) (5 * n + 3) ∣ 5 * n + 3 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (3 * n + 2) (5 * n + 3) ∣ 5 * (3 * n + 2) := Dvd.dvd.mul_left h1 5
  have h4 : Nat.gcd (3 * n + 2) (5 * n + 3) ∣ 3 * (5 * n + 3) := Dvd.dvd.mul_left h2 3
  have h5 : 5 * (3 * n + 2) = 3 * (5 * n + 3) + 1 := by ring
  rw [h5] at h3
  have h6 : Nat.gcd (3 * n + 2) (5 * n + 3) ∣ 1 := (Nat.dvd_add_right h4).mp h3
  exact Nat.dvd_one.mp h6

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

theorem not_prime_euler_polynomial_forty : ¬ Nat.Prime (40 ^ 2 + 40 + 41) := by
  first
    | norm_num
    | (intro h
       have h2 : (41:ℕ) ∣ 40 ^ 2 + 40 + 41 := by norm_num
       have := (Nat.prime_dvd_prime_iff_eq (by norm_num) h).mp h2
       norm_num at this)

theorem not_prime_two_pow_twentythree_sub_one : ¬ Nat.Prime (2 ^ 23 - 1) := by
  intro h
  have h47 : 47 ∣ 2 ^ 23 - 1 := by norm_num
  have := h.eq_one_or_self_of_dvd 47 h47
  norm_num at this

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

end NumberTheory
