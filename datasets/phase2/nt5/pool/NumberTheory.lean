import Mathlib

namespace NumberTheory

theorem gcd_add_mul_self (a b k : ℕ) : Nat.gcd a (b + k * a) = Nat.gcd a b := by
  first
  | exact Nat.gcd_add_mul_self a b k
  | simp
  | (rw [Nat.gcd_comm, Nat.gcd_comm a b]; simp)

theorem int_sq_mod_four (n : ℤ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' n
  · left
    have h : n ^ 2 = 4 * (k ^ 2) := by rw [hk]; ring
    rw [h]
    generalize k ^ 2 = m
    omega
  · right
    have h : n ^ 2 = 4 * (k ^ 2 + k) + 1 := by rw [hk]; ring
    rw [h]
    generalize k ^ 2 + k = m
    omega

theorem int_sq_mod_three (n : ℤ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rw [pow_two, Int.mul_emod]
  rcases h with h | h | h <;> rw [h] <;> norm_num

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

theorem six_dvd_cube_sub_self (n : ℤ) : (6 : ℤ) ∣ n ^ 3 - n := by
  rw [Int.dvd_iff_emod_eq_zero]
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;>
    simp [pow_succ, Int.sub_emod, Int.mul_emod, h]

theorem six_dvd_three_consecutive_product (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  apply Nat.dvd_of_mod_eq_zero
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem five_dvd_fifth_pow_sub_self (n : ℤ) : (5 : ℤ) ∣ n ^ 5 - n := by
  rw [Int.dvd_iff_emod_eq_zero]
  have h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h with h | h | h | h | h <;>
    simp [h, pow_succ, Int.sub_emod, Int.mul_emod]

theorem gcd_self_succ_eq_one (n : ℕ) : Nat.gcd n (n + 1) = 1 := by
  have h1 : Nat.gcd n (n + 1) ∣ n := Nat.gcd_dvd_left n (n + 1)
  have h2 : Nat.gcd n (n + 1) ∣ n + 1 := Nat.gcd_dvd_right n (n + 1)
  have h3 : Nat.gcd n (n + 1) ∣ 1 := (Nat.dvd_add_right h1).mp h2
  exact Nat.dvd_one.mp h3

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

theorem three_dvd_four_pow_sub_one (n : ℕ) : (3 : ℤ) ∣ 4 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨4 * k + 1, ?_⟩
    rw [pow_succ]
    linarith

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

theorem int_pow_prime_modEq_self (p : ℕ) (hp : Nat.Prime p) (a : ℤ) : a ^ p ≡ a [ZMOD (p : ℤ)] := by
  haveI := Fact.mk hp
  apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
  push_cast
  exact ZMod.pow_card _

theorem prime_dvd_two_pow_sub_two (p : ℕ) (hp : Nat.Prime p) : p ∣ 2 ^ p - 2 := by
  haveI := Fact.mk hp
  have h : ((2:ℕ) : ZMod p) ^ p = ((2:ℕ) : ZMod p) := ZMod.pow_card _
  have h' : (2 : ZMod p) ^ p = 2 := by simpa using h
  have h2 : 2 ≤ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp.one_le
  first
    | rw [← ZMod.natCast_eq_zero_iff]
    | rw [← ZMod.natCast_zmod_eq_zero_iff_dvd]
  rw [Nat.cast_sub h2]
  push_cast
  rw [h', sub_self]

theorem linear_diophantine_solvable_iff_gcd_dvd (a b c : ℤ) : (∃ x y : ℤ, a * x + b * y = c) ↔ (Int.gcd a b : ℤ) ∣ c := by
  constructor
  · rintro ⟨x, y, hxy⟩
    have h1 : (Int.gcd a b : ℤ) ∣ a := Int.gcd_dvd_left ..
    have h2 : (Int.gcd a b : ℤ) ∣ b := Int.gcd_dvd_right ..
    rw [← hxy]
    exact dvd_add (dvd_mul_of_dvd_left h1 x) (dvd_mul_of_dvd_left h2 y)
  · rintro ⟨k, hk⟩
    refine ⟨Int.gcdA a b * k, Int.gcdB a b * k, ?_⟩
    have h := Int.gcd_eq_gcd_ab a b
    rw [hk]
    linear_combination (-k) * h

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

theorem card_divisors_prime_pow (p k : ℕ) (hp : Nat.Prime p) : (Nat.divisors (p ^ k)).card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

theorem totient_two_mul_odd_prime (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : Nat.totient (2 * p) = p - 1 := by
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr h.symm
  rw [Nat.totient_mul hcop, Nat.totient_two, Nat.totient_prime hp, one_mul]

theorem totient_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Nat.totient (p * q) = (p - 1) * (q - 1) := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr h), Nat.totient_prime hp, Nat.totient_prime hq]

theorem sum_divisors_prime (p : ℕ) (hp : Nat.Prime p) : ∑ d ∈ Nat.divisors p, d = p + 1 := by
  rw [Nat.Prime.divisors hp, Finset.sum_pair (hp.one_lt.ne)]
  omega

theorem not_four_dvd_sq_add_two (n : ℤ) : ¬ (4 : ℤ) ∣ n ^ 2 + 2 := by
  intro h
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' n
  · subst hk
    obtain ⟨m, hm⟩ := h
    have h2 : 4 * (k ^ 2) + 2 = 4 * m := by rw [← hm]; ring
    generalize k ^ 2 = t at h2
    omega
  · subst hk
    obtain ⟨m, hm⟩ := h
    have h2 : 4 * (k ^ 2 + k) + 3 = 4 * m := by rw [← hm]; ring
    generalize k ^ 2 + k = t at h2
    omega

theorem sum_two_squares_mod_four_ne_three (x y : ℤ) : (x ^ 2 + y ^ 2) % 4 ≠ 3 := by
  have h1 : ∀ z : ℤ, z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := by
    intro z
    have hz : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
    rcases hz with h | h | h | h <;>
      simp [pow_two, Int.mul_emod, h]
  rcases h1 x with h | h <;> rcases h1 y with h' | h' <;> omega

theorem not_three_dvd_sq_add_one (n : ℤ) : ¬ (3 : ℤ) ∣ n ^ 2 + 1 := by
  intro h
  have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 2 + 1) 3).mpr h
  push_cast at h1
  generalize (n : ZMod 3) = x at h1
  revert x
  decide

theorem prime_dvd_factorial_add_one_gt (p n : ℕ) (hp : Nat.Prime p) (h : p ∣ Nat.factorial n + 1) : n < p := by
  by_contra hn
  push_neg at hn
  have h1 : p ∣ Nat.factorial n := Nat.dvd_factorial hp.pos hn
  have h2 : p ∣ 1 := (Nat.dvd_add_right h1).mp h
  have := Nat.le_of_dvd one_pos h2
  have := hp.one_lt
  omega

theorem exists_three_five_representation (n : ℕ) (h : 8 ≤ n) : ∃ a b : ℕ, n = 3 * a + 5 * b := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 11
    · interval_cases n
      · exact ⟨1, 1, by norm_num⟩
      · exact ⟨3, 0, by norm_num⟩
      · exact ⟨0, 2, by norm_num⟩
    · have h1 : 8 ≤ n - 3 := by omega
      have h2 : n - 3 < n := by omega
      obtain ⟨a, b, hab⟩ := ih (n - 3) h2 h1
      exact ⟨a + 1, b, by omega⟩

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

theorem ten_pow_modEq_one_mod_nine (n : ℕ) : 10 ^ n ≡ 1 [MOD 9] := by
  have h : 10 ≡ 1 [MOD 9] := by
    unfold Nat.ModEq
    norm_num
  have h2 := h.pow n
  rw [one_pow] at h2
  exact h2

theorem not_squarefree_prime_sq (p : ℕ) (hp : Nat.Prime p) : ¬ Squarefree (p ^ 2) := by
  intro h
  have h1 := h p ⟨1, by ring⟩
  have h2 := Nat.isUnit_iff.mp h1
  exact hp.ne_one h2

theorem sq_modEq_sq_prime (p : ℕ) (hp : Nat.Prime p) (a b : ℤ) (h : a ^ 2 ≡ b ^ 2 [ZMOD (p : ℤ)]) : a ≡ b [ZMOD (p : ℤ)] ∨ a ≡ -b [ZMOD (p : ℤ)] := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h1 : (p : ℤ) ∣ b ^ 2 - a ^ 2 := (Int.modEq_iff_dvd.mp h)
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

theorem four_dvd_iff_four_dvd_mod_hundred (n : ℕ) : 4 ∣ n ↔ 4 ∣ n % 100 := by
  omega

theorem eight_dvd_iff_eight_dvd_mod_thousand (n : ℕ) : 8 ∣ n ↔ 8 ∣ n % 1000 := by
  omega

theorem card_multiples_in_Icc (n d : ℕ) (hd : 0 < d) : ((Finset.Icc 1 n).filter (fun k => d ∣ k)).card = n / d := by
  have h : Finset.Icc 1 n = Finset.Ioc 0 n := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    constructor <;> intro h <;> omega
  rw [h]
  exact Nat.Ioc_filter_dvd_card_eq_div n d

theorem coprime_mul_eq_sq_left_sq (a b c : ℕ) (h : Nat.Coprime a b) (hc : a * b = c ^ 2) : ∃ k : ℕ, a = k ^ 2 := by
  have hg : IsUnit (gcd a b) := Nat.isUnit_iff.mpr h
  obtain ⟨d, hd⟩ := exists_associated_pow_of_mul_eq_pow hg hc
  exact ⟨d, (associated_iff_eq.mp hd).symm⟩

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

theorem prime_sq_sub_one_eq_two (n : ℕ) (h : Nat.Prime (n ^ 2 - 1)) : n = 2 := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> exact absurd h (by norm_num)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have h1 : (m+2)^2 - 1 = (m+1)*(m+3) := by
      have : (m+2)^2 = (m+1)*(m+3)+1 := by ring
      exact Nat.sub_eq_of_eq_add this
    rw [h1] at h
    rcases Nat.prime_mul_iff.mp h with ⟨_, h3⟩ | ⟨_, h3⟩
    · omega
    · omega

theorem nine_dvd_sum_three_consecutive_cubes (n : ℤ) : (9 : ℤ) ∣ n ^ 3 + (n + 1) ^ 3 + (n + 2) ^ 3 := by
  apply Int.dvd_of_emod_eq_zero
  have h : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 6 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
  rcases h with h|h|h|h|h|h|h|h|h <;>
    simp [pow_succ, Int.add_emod, Int.mul_emod, h]

theorem int_sq_mod_five (n : ℤ) : n ^ 2 % 5 = 0 ∨ n ^ 2 % 5 = 1 ∨ n ^ 2 % 5 = 4 := by
  have h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  have this : n^2 % 5 = ((n%5)*(n%5)) % 5 := by rw [pow_two, Int.mul_emod]
  rcases h with h | h | h | h | h <;> rw [this, h] <;> norm_num

theorem twenty_eight_is_perfect : ∑ i ∈ Nat.properDivisors 28, i = 28 := by
  first
    | decide
    | rfl
    | (simp [Nat.properDivisors, Finset.sum_filter, Finset.sum_range_succ])

theorem twentyfour_dvd_prime_sq_sub_one (p : ℕ) (hp : Nat.Prime p) (h : 5 ≤ p) : 24 ∣ p ^ 2 - 1 := by
  have h2 : p % 2 ≠ 0 := by
    intro h0
    have h' : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h'
    omega
  have h3 : p % 3 ≠ 0 := by
    intro h0
    have h' : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h'
    omega
  have helper : ∀ r : ℕ, r < 24 → r % 2 ≠ 0 → r % 3 ≠ 0 → r ^ 2 % 24 = 1 := by
    intro r hr a b
    interval_cases r <;> omega
  have key := helper (p % 24) (Nat.mod_lt _ (by norm_num)) (by omega) (by omega)
  have hpm : p ^ 2 % 24 = (p % 24) ^ 2 % 24 := Nat.pow_mod p 2 24
  have hp1 : p ^ 2 % 24 = 1 := by rw [hpm]; exact key
  generalize p ^ 2 = n at *
  omega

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

theorem thirty_dvd_pow_five_sub_self (n : ℤ) : (30 : ℤ) ∣ n ^ 5 - n := by
  have h2 : (2 : ℤ) ∣ n ^ 5 - n := by
    rw [Int.dvd_iff_emod_eq_zero]
    have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases h with h | h <;> simp [h, pow_succ, Int.sub_emod, Int.mul_emod]
  have h3 : (3 : ℤ) ∣ n ^ 5 - n := by
    rw [Int.dvd_iff_emod_eq_zero]
    have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases h with h | h | h <;> simp [h, pow_succ, Int.sub_emod, Int.mul_emod]
  have h5 : (5 : ℤ) ∣ n ^ 5 - n := by
    rw [Int.dvd_iff_emod_eq_zero]
    have h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases h with h | h | h | h | h <;> simp [h, pow_succ, Int.sub_emod, Int.mul_emod]
  generalize n ^ 5 - n = m at *
  omega

theorem forty_two_dvd_pow_seven_sub_self (n : ℤ) : (42 : ℤ) ∣ n ^ 7 - n := by
  have key : ∀ x : ZMod 42, x^7 - x = 0 := by decide
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (n^7 - n) 42).mp (by
    push_cast
    exact key _)
  exact_mod_cast h

theorem twenty_four_dvd_four_consecutive_product (n : ℕ) : 24 ∣ n * (n + 1) * (n + 2) * (n + 3) := by
  have h : ∀ r : Fin 24, ((r:ℕ)*((r:ℕ)+1)*((r:ℕ)+2)*((r:ℕ)+3)) % 24 = 0 := by decide
  have e : n % 24 ≡ n [MOD 24] := Nat.mod_modEq n 24
  have key := ((e.mul (e.add_right 1)).mul (e.add_right 2)).mul (e.add_right 3)
  have h' : (n%24)*(n%24+1)*(n%24+2)*(n%24+3) % 24 = 0 :=
    h ⟨n%24, Nat.mod_lt _ (by norm_num)⟩
  apply Nat.dvd_of_mod_eq_zero
  have h2 : n * (n + 1) * (n + 2) * (n + 3) % 24 = (n%24)*(n%24+1)*(n%24+2)*(n%24+3) % 24 := key.symm
  rw [h2]
  exact h'

theorem six_dvd_sum_squares_product (n : ℕ) : 6 ∣ n * (n + 1) * (2 * n + 1) := by
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  apply Nat.dvd_of_mod_eq_zero
  rcases h with h | h | h | h | h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem eight_dvd_product_consecutive_evens (n : ℕ) : 8 ∣ (2 * n) * (2 * n + 2) := by
  obtain ⟨k, hk⟩ := (Nat.even_mul_succ_self n).two_dvd
  refine ⟨k, ?_⟩
  have h : (2 * n) * (2 * n + 2) = 4 * (n * (n + 1)) := by ring
  rw [h, hk]
  ring

theorem three_dvd_cube_add_two_mul (n : ℤ) : (3 : ℤ) ∣ n ^ 3 + 2 * n := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, n = 3*k ∨ n = 3*k+1 ∨ n = 3*k+2 := ⟨n/3, by omega⟩
  rcases hk with h | h | h
  · subst h
    exact ⟨9*k^3 + 2*k, by ring⟩
  · subst h
    exact ⟨9*k^3 + 9*k^2 + 5*k + 1, by ring⟩
  · subst h
    exact ⟨9*k^3 + 18*k^2 + 14*k + 4, by ring⟩

theorem eight_dvd_odd_sq_sub_one (n : ℤ) (h : Odd n) : (8 : ℤ) ∣ n ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self k
  exact ⟨m, by nlinarith [hm]⟩

theorem int_sq_mod_eight (n : ℤ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  have h : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
  rw [sq, Int.mul_emod]
  rcases h with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num

theorem int_fourth_pow_mod_sixteen (n : ℤ) : n ^ 4 % 16 = 0 ∨ n ^ 4 % 16 = 1 := by
  have h : n ^ 4 % 16 = (n % 16) ^ 4 % 16 := by
    have := ((Int.mod_modEq n 16).symm).pow 4
    exact this
  rw [h]
  have h0 : 0 ≤ n % 16 := Int.emod_nonneg n (by norm_num)
  have h1 : n % 16 < 16 := Int.emod_lt_of_pos n (by norm_num)
  generalize n % 16 = r at h0 h1 ⊢
  interval_cases r <;> norm_num

theorem int_cube_mod_seven (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  have h : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rcases h with h | h | h | h | h | h | h <;>
  simp [pow_succ, Int.mul_emod, h]

theorem int_fourth_pow_mod_five (n : ℤ) : n ^ 4 % 5 = 0 ∨ n ^ 4 % 5 = 1 := by
  have h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h with h | h | h | h | h <;>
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

theorem seven_dvd_both_of_dvd_sum_two_squares (a b : ℤ) (h : (7 : ℤ) ∣ a ^ 2 + b ^ 2) : (7 : ℤ) ∣ a ∧ (7 : ℤ) ∣ b := by
  have h1 : (a^2+b^2) % 7 = 0 := Int.emod_eq_zero_of_dvd h
  have key : a % 7 = 0 ∧ b % 7 = 0 := by
    rw [Int.add_emod, pow_two, pow_two, Int.mul_emod a a, Int.mul_emod b b] at h1
    have ha : a % 7 = 0 ∨ a % 7 = 1 ∨ a % 7 = 2 ∨ a % 7 = 3 ∨ a % 7 = 4 ∨ a % 7 = 5 ∨ a % 7 = 6 := by omega
    have hb : b % 7 = 0 ∨ b % 7 = 1 ∨ b % 7 = 2 ∨ b % 7 = 3 ∨ b % 7 = 4 ∨ b % 7 = 5 ∨ b % 7 = 6 := by omega
    rcases ha with ha | ha | ha | ha | ha | ha | ha <;>
    rcases hb with hb | hb | hb | hb | hb | hb | hb <;>
    rw [ha, hb] at h1 <;>
    first
      | exact ⟨ha, hb⟩
      | (exfalso; omega)
  exact ⟨Int.dvd_of_emod_eq_zero key.1, Int.dvd_of_emod_eq_zero key.2⟩

theorem five_dvd_pythagorean_product (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : (5 : ℤ) ∣ a * b * c := by
  have h5 : (a^2+b^2) % 5 = c^2 % 5 := by rw [h]
  apply Int.dvd_of_emod_eq_zero
  have ha : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
  have hb : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
  have hc : c % 5 = 0 ∨ c % 5 = 1 ∨ c % 5 = 2 ∨ c % 5 = 3 ∨ c % 5 = 4 := by omega
  rcases ha with ha|ha|ha|ha|ha <;> rcases hb with hb|hb|hb|hb|hb <;> rcases hc with hc|hc|hc|hc|hc <;>
    (try simp [pow_two, Int.add_emod, Int.mul_emod, ha, hb, hc] at h5 ⊢) <;> (try omega)

theorem seven_dvd_three_pow_add_two_pow (n : ℕ) : 7 ∣ 3 ^ (2 * n + 1) + 2 ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : 3^(2*(n+1)+1) = 9 * 3^(2*n+1) := by
      rw [show 2*(n+1)+1 = (2*n+1)+2 by ring, pow_add]; ring
    have h2 : 2^(n+1+2) = 2 * 2^(n+2) := by
      rw [show n+1+2 = (n+2)+1 by ring, pow_succ]; ring
    rw [h1, h2]
    obtain ⟨k, hk⟩ := ih
    exact ⟨2*k + 3^(2*n+1), by omega⟩

theorem eleven_dvd_ten_pow_odd_add_one (n : ℕ) : (11 : ℤ) ∣ 10 ^ (2 * n + 1) + 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    have h : (10:ℤ)^(2*(n+1)+1) + 1 = 10^(2*n+1) * 100 + 1 := by
      rw [show 2*(n+1)+1 = (2*n+1)+2 by ring, pow_add]
      norm_num
    refine ⟨100*k - 9, ?_⟩
    rw [h]
    have h2 : (10:ℤ)^(2*n+1) = 11*k - 1 := by linarith
    rw [h2]
    ring

theorem thirteen_dvd_pow_twenty_seven_sub_one (n : ℕ) : (13 : ℤ) ∣ 27 ^ n - 1 := by
  have h : (27 : ℤ) - 1 ∣ 27 ^ n - 1 ^ n := sub_dvd_pow_sub_pow _ _ _
  rw [one_pow] at h
  refine dvd_trans ?_ h
  norm_num

theorem three_dvd_two_pow_odd_add_one (n : ℕ) : (3 : ℤ) ∣ 2 ^ (2 * n + 1) + 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    have h : (2:ℤ)^(2*(n+1)+1) = 4 * 2^(2*n+1) := by ring
    refine ⟨4*k-1, ?_⟩
    rw [h]
    linarith

theorem ten_pow_modEq_neg_one_pow_mod_eleven (n : ℕ) : (10 : ℤ) ^ n ≡ (-1) ^ n [ZMOD 11] := by
  have h : (10 : ℤ) ≡ -1 [ZMOD 11] := by
    unfold Int.ModEq
    norm_num
  exact h.pow n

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

theorem chinese_remainder_unique_mod_105 (x : ℕ) (h3 : x % 3 = 2) (h5 : x % 5 = 3) (h7 : x % 7 = 2) : x % 105 = 23 := by
  obtain ⟨r, hr⟩ : ∃ r, r = x % 105 := ⟨_, rfl⟩
  have hlt : r < 105 := by omega
  have e3 : r % 3 = 2 := by omega
  have e5 : r % 5 = 3 := by omega
  have e7 : r % 7 = 2 := by omega
  rw [← hr]
  clear hr h3 h5 h7
  interval_cases r <;> omega

theorem no_solution_six_nine_ten : ¬ ∃ x y : ℤ, 6 * x + 9 * y = 10 := by
  rintro ⟨x, y, h⟩
  omega

theorem no_four_seven_representation_of_seventeen : ¬ ∃ a b : ℕ, 4 * a + 7 * b = 17 := by
  rintro ⟨a, b, h⟩
  omega

theorem sq_eq_two_mul_sq_imp_zero (a b : ℕ) (h : a ^ 2 = 2 * b ^ 2) : b = 0 := by
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
    have h1 : 2 ∣ a^2 := ⟨b^2, h⟩
    have ha : 2 ∣ a := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h1
    obtain ⟨c, rfl⟩ := ha
    have h2 : b^2 = 2*c^2 := by nlinarith [h]
    by_contra hb
    have hc : c < b := by
      by_contra hcb
      push_neg at hcb
      have h3 : b^2 ≤ c^2 := Nat.pow_le_pow_left hcb 2
      have hbpos : 0 < b := Nat.pos_of_ne_zero hb
      have h4 : 0 < b^2 := by positivity
      nlinarith
    have h5 := ih c hc b h2
    subst h5
    apply hb
    simpa using h2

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

theorem prime_add_ten_add_fourteen_eq_three (p : ℕ) (hp : Nat.Prime p) (h1 : Nat.Prime (p + 10)) (h2 : Nat.Prime (p + 14)) : p = 3 := by
  have hc : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hc with h | h | h
  · have := hp.eq_one_or_self_of_dvd 3 (by omega)
    omega
  · have := h2.eq_one_or_self_of_dvd 3 (by omega)
    omega
  · have := h1.eq_one_or_self_of_dvd 3 (by omega)
    omega

theorem prime_eight_sq_add_one_eq_three (p : ℕ) (hp : Nat.Prime p) (h : Nat.Prime (8 * p ^ 2 + 1)) : p = 3 := by
  by_contra hne
  have h3 : ¬ 3 ∣ p := fun hd => hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
  have hdiv : 3 ∣ 8 * p ^ 2 + 1 := by
    have h12 : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases h12 with h1 | h1
    · obtain ⟨k, hk⟩ : ∃ k, p = 3 * k + 1 := ⟨p / 3, by omega⟩
      rw [hk]
      exact ⟨24 * k ^ 2 + 16 * k + 3, by ring⟩
    · obtain ⟨k, hk⟩ : ∃ k, p = 3 * k + 2 := ⟨p / 3, by omega⟩
      rw [hk]
      exact ⟨24 * k ^ 2 + 32 * k + 11, by ring⟩
  have h4 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h).mp hdiv
  have h2 := hp.two_le
  nlinarith

theorem six_dvd_succ_of_twin_primes (p : ℕ) (hp : Nat.Prime p) (h2 : Nat.Prime (p + 2)) (h5 : 5 ≤ p) : 6 ∣ p + 1 := by
  have a : p % 2 = 1 := by
    by_contra h
    have hd : 2 ∣ p := by omega
    rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
  have b : p % 3 ≠ 0 := by
    intro h
    have hd : 3 ∣ p := by omega
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  have c : p % 3 ≠ 1 := by
    intro h
    have hd : 3 ∣ p + 2 := by omega
    rcases h2.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  omega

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

theorem gcd_self_sq_add_one_eq_one (n : ℕ) : Nat.gcd n (n ^ 2 + 1) = 1 := by
  have h1 : Nat.gcd n (n ^ 2 + 1) ∣ n := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd n (n ^ 2 + 1) ∣ n ^ 2 + 1 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd n (n ^ 2 + 1) ∣ n ^ 2 := dvd_pow h1 (by norm_num)
  have h4 : Nat.gcd n (n ^ 2 + 1) ∣ 1 := (Nat.dvd_add_right h3).mp h2
  exact Nat.dvd_one.mp h4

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

theorem gcd_add_sq_add_sq_dvd_two (a b : ℕ) (h : Nat.Coprime a b) : Nat.gcd (a + b) (a ^ 2 + b ^ 2) ∣ 2 := by
  have h1 : Nat.gcd (a + b) (a ^ 2 + b ^ 2) ∣ a + b := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (a + b) (a ^ 2 + b ^ 2) ∣ a ^ 2 + b ^ 2 := Nat.gcd_dvd_right _ _
  generalize Nat.gcd (a + b) (a ^ 2 + b ^ 2) = d at h1 h2
  have h3 : d ∣ 2 * (a * b) := by
    have e : (a ^ 2 + b ^ 2) + 2 * (a * b) = (a + b) ^ 2 := by ring
    have : d ∣ (a ^ 2 + b ^ 2) + 2 * (a * b) := by
      rw [e]
      exact dvd_pow h1 (by norm_num)
    exact (Nat.dvd_add_right h2).mp this
  have h1' : d ∣ b + a := by rw [add_comm]; exact h1
  have ca : Nat.Coprime d a := by
    have g : Nat.gcd d a ∣ b :=
      (Nat.dvd_add_right (Nat.gcd_dvd_right d a)).mp (dvd_trans (Nat.gcd_dvd_left d a) h1)
    have : Nat.gcd d a ∣ Nat.gcd a b := Nat.dvd_gcd (Nat.gcd_dvd_right d a) g
    rw [h.gcd_eq_one] at this
    exact Nat.dvd_one.mp this
  have cb : Nat.Coprime d b := by
    have g : Nat.gcd d b ∣ a :=
      (Nat.dvd_add_right (Nat.gcd_dvd_right d b)).mp (dvd_trans (Nat.gcd_dvd_left d b) h1')
    have : Nat.gcd d b ∣ Nat.gcd a b := Nat.dvd_gcd g (Nat.gcd_dvd_right d b)
    rw [h.gcd_eq_one] at this
    exact Nat.dvd_one.mp this
  exact (Nat.Coprime.mul_right ca cb).dvd_of_dvd_mul_right h3

theorem lcm_self_succ_eq_mul (n : ℕ) : Nat.lcm n (n + 1) = n * (n + 1) := by
  have h : Nat.Coprime n (n + 1) := by
    first
      | exact (Nat.coprime_succ_self n).symm
      | simp
  exact Nat.Coprime.lcm_eq_mul h

theorem int_gcd_eq_of_modEq (a b n : ℤ) (h : a ≡ b [ZMOD n]) : Int.gcd a n = Int.gcd b n := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h
  have hb : b = a + n * k := by linarith
  have ha : a = b - n * k := by linarith
  apply Nat.dvd_antisymm
  · have h1 : (Int.gcd a n : ℤ) ∣ b := by
      rw [hb]
      exact dvd_add (Int.gcd_dvd_left ..) (dvd_mul_of_dvd_left (Int.gcd_dvd_right ..) k)
    have h2 := Int.dvd_gcd h1 (Int.gcd_dvd_right ..)
    exact_mod_cast h2
  · have h1 : (Int.gcd b n : ℤ) ∣ a := by
      rw [ha]
      exact dvd_sub (Int.gcd_dvd_left ..) (dvd_mul_of_dvd_left (Int.gcd_dvd_right ..) k)
    have h2 := Int.dvd_gcd h1 (Int.gcd_dvd_right ..)
    exact_mod_cast h2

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

theorem card_divisors_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : (Nat.divisors (p * q)).card = 4 := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr h
  have key := (ArithmeticFunction.isMultiplicative_sigma (k := 0)).map_mul_of_coprime hcop
  rw [ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply,
    ArithmeticFunction.sigma_zero_apply] at key
  rw [key, hp.divisors, hq.divisors, Finset.card_pair hp.one_lt.ne, Finset.card_pair hq.one_lt.ne]
  <;> norm_num

theorem sum_divisors_prime_sq (p : ℕ) (hp : Nat.Prime p) : ∑ d ∈ Nat.divisors (p ^ 2), d = 1 + p + p ^ 2 := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp [Finset.sum_range_succ] <;> ring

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

theorem add_dvd_odd_pow_add_pow (a b : ℤ) (n : ℕ) : a + b ∣ a ^ (2 * n + 1) + b ^ (2 * n + 1) := by
  exact Odd.add_dvd_pow_add_pow a b (odd_two_mul_add_one n)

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

theorem coprime_two_pow_add_one_two_pow_sub_one (n : ℕ) (h : 1 ≤ n) : Nat.Coprime (2 ^ n + 1) (2 ^ n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  obtain ⟨s, hs⟩ : ∃ s, 2 ^ k = s + 1 := ⟨2 ^ k - 1, by omega⟩
  rw [h2, hs]
  have e1 : 2 * (s + 1) + 1 = 2 * s + 3 := by ring
  have e2 : 2 * (s + 1) - 1 = 2 * s + 1 := by omega
  rw [e1, e2]
  set d := Nat.gcd (2 * s + 3) (2 * s + 1) with hd
  have a : d ∣ 2 * s + 3 := Nat.gcd_dvd_left _ _
  have b : d ∣ 2 * s + 1 := Nat.gcd_dvd_right _ _
  have c : d ∣ 2 := by
    have e : 2 * s + 3 = (2 * s + 1) + 2 := by ring
    rw [e] at a
    exact (Nat.dvd_add_right b).mp a
  rcases (Nat.dvd_prime Nat.prime_two).mp c with h | h
  · exact h
  · rw [h] at b
    omega

theorem coprime_add_self_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a + b) a := by
  have h1 : Nat.gcd (a+b) a ∣ a := Nat.gcd_dvd_right _ _
  have h2 : Nat.gcd (a+b) a ∣ a + b := Nat.gcd_dvd_left _ _
  have h3 : Nat.gcd (a+b) a ∣ b := (Nat.dvd_add_right h1).mp h2
  have h4 : Nat.gcd (a+b) a ∣ Nat.gcd a b := Nat.dvd_gcd h1 h3
  have h5 : Nat.gcd a b = 1 := h
  rw [h5] at h4
  exact Nat.dvd_one.mp h4

theorem int_dvd_of_sq_dvd_sq (a b : ℤ) (h : a ^ 2 ∣ b ^ 2) : a ∣ b := by
  first
    | exact (Int.pow_dvd_pow_iff (by norm_num)).mp h
    | exact (pow_dvd_pow_iff (by norm_num)).mp h
    | exact (Int.pow_dvd_pow_iff_of_ne_zero (by norm_num)).mp h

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

theorem prime_of_prime_two_pow_sub_one (n : ℕ) (h : Nat.Prime (2 ^ n - 1)) : Nat.Prime n := by
  have hn : n ≠ 1 := by
    rintro rfl
    norm_num at h
  exact (Nat.prime_of_pow_sub_one_prime hn h).2

theorem exists_two_pow_of_prime_two_pow_add_one (n : ℕ) (hn : n ≠ 0) (h : Nat.Prime (2 ^ n + 1)) : ∃ m : ℕ, n = 2 ^ m := by
  first
  | exact Nat.pow_of_pow_add_prime (by norm_num) hn h
  | (obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
     refine ⟨k, ?_⟩
     have hd : 2^(2^k)+1 ∣ 2^(2^k*m)+1 := by
       have := Odd.nat_add_dvd_pow_add_pow (2^(2^k)) 1 hm
       simpa [pow_mul] using this
     rcases (Nat.dvd_prime h).1 hd with h1|h1
     · have : 0 < 2^(2^k) := by positivity
       omega
     · have h2 := Nat.pow_right_injective (le_refl 2) (by omega : 2^(2^k) = 2^(2^k*m))
       have hpos : 0 < 2^k := by positivity
       have h3 : m = 1 := Nat.eq_of_mul_eq_mul_left hpos (by simpa using h2.symm)
       subst h3
       simp)

theorem exists_prime_gt_modEq_one (n k : ℕ) (hk : k ≠ 0) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≡ 1 [MOD k] := by
  exact Nat.exists_prime_gt_modEq_one n hk

theorem prime_iff_wilson_zmod (n : ℕ) (h : n ≠ 1) : Nat.Prime n ↔ (((n - 1).factorial : ℕ) : ZMod n) = -1 := by
  constructor
  · intro hp
    have := Fact.mk hp
    exact ZMod.wilsons_lemma (p := n)
  · intro hf
    exact Nat.prime_of_fac_equiv_neg_one hf h

theorem exists_sum_two_squares_of_prime_mod_four_ne_three (p : ℕ) (hp : Nat.Prime p) (h : p % 4 ≠ 3) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := by
  haveI : Fact p.Prime := ⟨hp⟩
  exact Nat.Prime.sq_add_sq h

theorem exists_sum_four_squares (n : ℕ) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n := by
  exact Nat.sum_four_squares n

theorem nine_dvd_iff_nine_dvd_digit_sum (n : ℕ) : 9 ∣ n ↔ 9 ∣ (Nat.digits 10 n).sum := by
  first
  | exact Nat.nine_dvd_iff n
  | (have h := Nat.modEq_nine_digits_sum n
     unfold Nat.ModEq at h
     omega)

theorem five_dvd_iff_last_digit (n : ℕ) : 5 ∣ n ↔ n % 10 = 0 ∨ n % 10 = 5 := by
  omega

theorem padicValNat_factorial_legendre (p n b : ℕ) [hp : Fact p.Prime] (hnb : Nat.log p n < b) : padicValNat p (Nat.factorial n) = ∑ i ∈ Finset.Ico 1 b, n / p ^ i := by
  first
  | (have h := Nat.Prime.emultiplicity_factorial hp.out hnb
     have h2 := padicValNat_eq_emultiplicity (p := p) (n := n.factorial) (Nat.factorial_pos n)
     rw [h] at h2
     exact_mod_cast h2)
  | (simpa [padicValNat] using padicValNat_factorial hnb)
  | (rw [padicValNat_def' hp.out.ne_one (Nat.factorial_pos n)]
     exact padicValNat_factorial hnb)

theorem squarefree_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Squarefree (p * q) := by
  have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr h
  first
    | exact (Nat.squarefree_mul hc).mpr ⟨hp.squarefree, hq.squarefree⟩
    | exact (Nat.squarefree_mul_iff).mpr ⟨hc, hp.squarefree, hq.squarefree⟩
    | exact (Nat.squarefree_mul_iff.mpr ⟨hc, hp.squarefree, hq.squarefree⟩)

theorem sum_divisors_mul_of_coprime (m n : ℕ) (h : Nat.Coprime m n) : ∑ d ∈ Nat.divisors (m * n), d = (∑ d ∈ Nat.divisors m, d) * (∑ d ∈ Nat.divisors n, d) := by
  have h1 := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_one_apply] using h1

theorem sum_totient_divisors_eq (n : ℕ) : ∑ d ∈ Nat.divisors n, Nat.totient d = n := by
  first
    | exact Nat.sum_totient n
    | simpa using Nat.sum_totient n

theorem totient_lt_self_of_one_lt (n : ℕ) (h : 1 < n) : Nat.totient n < n := by
  first
    | exact Nat.totient_lt n h
    | exact Nat.totient_lt _ h

theorem totient_prime_sq (p : ℕ) (hp : Nat.Prime p) : Nat.totient (p ^ 2) = p * (p - 1) := by
  have h : Nat.totient (p ^ (1+1)) = p ^ 1 * (p - 1) := Nat.totient_prime_pow_succ hp 1
  simpa using h

theorem totient_two_pow (n : ℕ) (h : 0 < n) : Nat.totient (2 ^ n) = 2 ^ (n - 1) := by
  rw [Nat.totient_prime_pow Nat.prime_two h]
  norm_num

theorem modEq_and_modEq_iff_modEq_mul_of_coprime (a b m n : ℕ) (h : Nat.Coprime m n) : (a ≡ b [MOD m] ∧ a ≡ b [MOD n]) ↔ a ≡ b [MOD m * n] := by
  first
  | exact Nat.modEq_and_modEq_iff_modEq_mul h
  | (rw [Nat.modEq_iff_dvd, Nat.modEq_iff_dvd, Nat.modEq_iff_dvd]
     constructor
     · rintro ⟨h1, h2⟩
       have hc : IsCoprime (m:ℤ) (n:ℤ) := Nat.isCoprime_iff_coprime.mpr h
       have := hc.mul_dvd h1 h2
       simpa using this
     · intro h3
       push_cast at h3
       exact ⟨dvd_trans (Dvd.intro _ rfl) h3, dvd_trans (Dvd.intro_left _ rfl) h3⟩)

theorem zmod_isUnit_iff_coprime (a n : ℕ) : IsUnit (a : ZMod n) ↔ Nat.Coprime a n := by
  first
  | exact ZMod.isUnit_iff_coprime a n
  | exact (ZMod.isUnit_iff_coprime a n)
  | (rw [← ZMod.natCast_zmod_val (a : ZMod n)]; simp [ZMod.isUnit_iff_coprime])

theorem card_units_zmod_eq_totient (n : ℕ) [NeZero n] : Fintype.card (ZMod n)ˣ = Nat.totient n := by
  exact ZMod.card_units_eq_totient n

theorem two_pow_hundred_mod_seven : 2 ^ 100 % 7 = 2 := by
  norm_num

theorem seven_pow_2024_mod_ten : 7 ^ 2024 % 10 = 1 := by
  rw [show (2024:ℕ) = 4 * 506 by norm_num, pow_mul, Nat.pow_mod]
  norm_num

theorem gcd_1071_462 : Nat.gcd 1071 462 = 21 := by
  norm_num

theorem two_pow_sub_one_dvd_of_dvd (a b : ℕ) (h : a ∣ b) : 2 ^ a - 1 ∣ 2 ^ b - 1 := by
  obtain ⟨k, rfl⟩ := h
  first
    | (have h := Nat.sub_dvd_pow_sub_pow (2^a) 1 k
       rw [one_pow, ← pow_mul] at h
       exact h)
    | (have h := nat_sub_dvd_pow_sub_pow (2^a) 1 k
       rw [one_pow, ← pow_mul] at h
       exact h)
    | (have h := sub_dvd_pow_sub_pow ((2:ℤ)^a) 1 k
       rw [one_pow, ← pow_mul] at h
       have h1 : 1 ≤ 2^a := Nat.one_le_two_pow
       have h2 : 1 ≤ 2^(a*k) := Nat.one_le_two_pow
       apply Int.natCast_dvd_natCast.mp
       push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
       exact h)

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

theorem prime_sq_mod_twelve (p : ℕ) (hp : Nat.Prime p) (h : 5 ≤ p) : p ^ 2 % 12 = 1 := by
  have h2 : ¬ 2 ∣ p := fun hd => by
    have := (Nat.Prime.eq_one_or_self_of_dvd hp 2 hd)
    omega
  have h3 : ¬ 3 ∣ p := fun hd => by
    have := (Nat.Prime.eq_one_or_self_of_dvd hp 3 hd)
    omega
  have h12 : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  rw [Nat.pow_mod]
  rcases h12 with h | h | h | h <;> simp [h]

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

theorem exists_five_seven_representation (n : ℕ) (h : 24 ≤ n) : ∃ a b : ℕ, n = 5 * a + 7 * b := by
  have h5 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h5 with h0 | h0 | h0 | h0 | h0
  · exact ⟨n / 5, 0, by omega⟩
  · exact ⟨(n - 21) / 5, 3, by omega⟩
  · exact ⟨(n - 7) / 5, 1, by omega⟩
  · exact ⟨(n - 28) / 5, 4, by omega⟩
  · exact ⟨(n - 14) / 5, 2, by omega⟩

theorem no_five_seven_representation_of_twentythree : ¬ ∃ a b : ℕ, 5 * a + 7 * b = 23 := by
  rintro ⟨a, b, h⟩
  omega

theorem eight_dvd_odd_sq_add_odd_sq_sub_two (a b : ℤ) (ha : Odd a) (hb : Odd b) : (8 : ℤ) ∣ a ^ 2 + b ^ 2 - 2 := by
  obtain ⟨m, rfl⟩ := ha
  obtain ⟨n, rfl⟩ := hb
  obtain ⟨r, hr⟩ := Int.even_mul_succ_self m
  obtain ⟨s, hs⟩ := Int.even_mul_succ_self n
  exact ⟨r + s, by nlinarith⟩

theorem twentyfour_dvd_odd_cube_sub_self (n : ℤ) (h : Odd n) : (24 : ℤ) ∣ n ^ 3 - n := by
  obtain ⟨k, rfl⟩ := h
  have e : (2*k+1)^3 - (2*k+1) = 8*k^3+12*k^2+4*k := by ring
  rw [e]
  apply Int.dvd_of_emod_eq_zero
  have h1 : k % 24 = 0 ∨ k % 24 = 1 ∨ k % 24 = 2 ∨ k % 24 = 3 ∨ k % 24 = 4 ∨ k % 24 = 5 ∨ k % 24 = 6 ∨ k % 24 = 7 ∨ k % 24 = 8 ∨ k % 24 = 9 ∨ k % 24 = 10 ∨ k % 24 = 11 ∨ k % 24 = 12 ∨ k % 24 = 13 ∨ k % 24 = 14 ∨ k % 24 = 15 ∨ k % 24 = 16 ∨ k % 24 = 17 ∨ k % 24 = 18 ∨ k % 24 = 19 ∨ k % 24 = 20 ∨ k % 24 = 21 ∨ k % 24 = 22 ∨ k % 24 = 23 := by omega
  rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
    simp [pow_succ, Int.add_emod, Int.mul_emod, h1]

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

theorem gcd_pow_pow_same_base (a m n : ℕ) : Nat.gcd (a ^ m) (a ^ n) = a ^ (min m n) := by
  rcases le_total m n with h | h
  · rw [min_eq_left h]
    exact Nat.gcd_eq_left (pow_dvd_pow a h)
  · rw [min_eq_right h]
    exact Nat.gcd_eq_right (pow_dvd_pow a h)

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

theorem isSquare_two_zmod_iff (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : IsSquare (2 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 7 := by
  exact ZMod.exists_sq_eq_two_iff hp

theorem euler_criterion_zmod (p : ℕ) [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) : IsSquare a ↔ a ^ (p / 2) = 1 := by
  exact ZMod.euler_criterion p ha

theorem exists_prime_between_n_and_two_mul (n : ℕ) (h : 0 < n) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ 2 * n := by
  exact Nat.exists_prime_lt_and_le_two_mul n h.ne'

theorem six_hundred_forty_one_dvd_fermat_five : 641 ∣ 2 ^ 32 + 1 := by
  norm_num

theorem int_cube_mod_four (n : ℤ) : n ^ 3 % 4 = 0 ∨ n ^ 3 % 4 = 1 ∨ n ^ 3 % 4 = 3 := by
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [pow_succ, Int.mul_emod, h]

theorem int_sq_mod_seven (n : ℤ) : n ^ 2 % 7 = 0 ∨ n ^ 2 % 7 = 1 ∨ n ^ 2 % 7 = 2 ∨ n ^ 2 % 7 = 4 := by
  have h : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  have e : n ^ 2 % 7 = ((n % 7) * (n % 7)) % 7 := by
    rw [pow_two, Int.mul_emod]
  rw [e]
  rcases h with h | h | h | h | h | h | h <;> simp [h]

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

theorem prime_mod_ten_of_ne_two_five (p : ℕ) (hp : Nat.Prime p) (h2 : p ≠ 2) (h5 : p ≠ 5) : p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9 := by
  have h2' : ¬ 2 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    exact h2 this.symm
  have h5' : ¬ 5 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 5) hp).mp h
    exact h5 this.symm
  omega

theorem prime_eq_two_of_odd_sum (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : Odd (p + q)) : p = 2 ∨ q = 2 := by
  rcases Nat.even_or_odd p with hp' | hp'
  · left
    exact hp.even_iff.mp hp'
  · rcases Nat.even_or_odd q with hq' | hq'
    · right
      exact hq.even_iff.mp hq'
    · exfalso
      have he : Even (p + q) := Odd.add_odd hp' hq'
      exact (Nat.not_even_iff_odd.mpr h) he

theorem prime_dvd_choose_self_of_pos_lt (p k : ℕ) (hp : Nat.Prime p) (hk : 0 < k) (hkp : k < p) : p ∣ Nat.choose p k := by
  first
    | exact hp.dvd_choose_self hk.ne' hkp
    | exact hp.dvd_choose_self hk hkp
    | exact (Nat.Prime.dvd_choose_self hp hk.ne' hkp)

theorem prime_dvd_add_of_dvd_pow_add_pow (p a b : ℕ) (hp : Nat.Prime p) (h : p ∣ a ^ p + b ^ p) : p ∣ a + b := by
  haveI := Fact.mk hp
  have h2 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at h2
  rw [ZMod.pow_card, ZMod.pow_card] at h2
  have h3 : ((a + b : ℕ) : ZMod p) = 0 := by
    push_cast
    exact h2
  exact (ZMod.natCast_eq_zero_iff _ _).mp h3

theorem sq_eq_sq_add_prime_imp (a b p : ℕ) (hp : Nat.Prime p) (h : a ^ 2 = b ^ 2 + p) : a = b + 1 ∧ p = 2 * b + 1 := by
  have hlt : b < a := by
    by_contra hc
    push_neg at hc
    have h1 : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hc 2
    have := hp.pos
    omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have hk : p = (d+1)*(2*b+d+1) := by nlinarith [h]
  rcases hp.eq_one_or_self_of_dvd (d+1) ⟨_, hk⟩ with h1 | h1
  · have hd : d = 0 := by omega
    subst hd
    constructor <;> nlinarith [hk]
  · have h2 : 2*b+d+1 = 1 := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d)
      rw [mul_one, ← hk]
      exact h1.symm
    have := hp.one_lt
    omega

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

theorem exists_prime_dvd_sq_le_of_not_prime (n : ℕ) (h2 : 2 ≤ n) (h : ¬ Nat.Prime n) : ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ p ^ 2 ≤ n := by
  refine ⟨n.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd n, ?_⟩
  exact Nat.minFac_sq_le_self (by omega) h

theorem coprime_iff_forall_prime_dvd_not_dvd (a b : ℕ) : Nat.Coprime a b ↔ ∀ p : ℕ, Nat.Prime p → p ∣ a → ¬ p ∣ b := by
  constructor
  · intro h p hp ha hb
    have h1 : p ∣ Nat.gcd a b := Nat.dvd_gcd ha hb
    have h2 : Nat.gcd a b = 1 := h
    rw [h2] at h1
    exact hp.not_dvd_one h1
  · intro h
    exact Nat.coprime_of_dvd (fun k hk h1 => h k hk h1)

theorem coprime_pow_succ_pow (n a b : ℕ) : Nat.Coprime (n ^ a) ((n + 1) ^ b) := by
  have h : Nat.Coprime n (n+1) := by
    have h1 : Nat.gcd n (n+1) ∣ n := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd n (n+1) ∣ n+1 := Nat.gcd_dvd_right _ _
    have h3 : Nat.gcd n (n+1) ∣ 1 := (Nat.dvd_add_right h1).mp h2
    exact Nat.dvd_one.mp h3
  exact Nat.Coprime.pow a b h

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

theorem int_gcd_add_mul_self (a b k : ℤ) : Int.gcd (a + k * b) b = Int.gcd a b := by
  apply Nat.dvd_antisymm
  · have h1 : ((Int.gcd (a + k * b) b : ℕ) : ℤ) ∣ a + k * b := Int.gcd_dvd_left ..
    have h2 : ((Int.gcd (a + k * b) b : ℕ) : ℤ) ∣ b := Int.gcd_dvd_right ..
    have h3 : ((Int.gcd (a + k * b) b : ℕ) : ℤ) ∣ a := by
      have := dvd_sub h1 (dvd_mul_of_dvd_right h2 k)
      simpa using this
    exact Int.dvd_gcd h3 h2
  · have h1 : ((Int.gcd a b : ℕ) : ℤ) ∣ a := Int.gcd_dvd_left ..
    have h2 : ((Int.gcd a b : ℕ) : ℤ) ∣ b := Int.gcd_dvd_right ..
    have h3 : ((Int.gcd a b : ℕ) : ℤ) ∣ a + k * b :=
      dvd_add h1 (dvd_mul_of_dvd_right h2 k)
    exact Int.dvd_gcd h3 h2

theorem exists_coprime_factor_gcd (a b : ℕ) (h : 0 < Nat.gcd a b) : ∃ a' b' : ℕ, Nat.Coprime a' b' ∧ a = a' * Nat.gcd a b ∧ b = b' * Nat.gcd a b := by
  refine ⟨a / Nat.gcd a b, b / Nat.gcd a b, Nat.coprime_div_gcd_div_gcd h, ?_, ?_⟩
  · exact (Nat.div_mul_cancel (Nat.gcd_dvd_left a b)).symm
  · exact (Nat.div_mul_cancel (Nat.gcd_dvd_right a b)).symm

theorem exists_unique_crt_lt_mul (m n a b : ℕ) (h : Nat.Coprime m n) (hm : 0 < m) (hn : 0 < n) : ∃! x : ℕ, x < m * n ∧ x ≡ a [MOD m] ∧ x ≡ b [MOD n] := by
  have hlt := Nat.chineseRemainder_lt_mul h a b hm.ne' hn.ne'
  have hp := (Nat.chineseRemainder h a b).2
  generalize ((Nat.chineseRemainder h a b : {k // k ≡ a [MOD m] ∧ k ≡ b [MOD n]}) : ℕ) = x at hlt hp
  refine ⟨x, ⟨hlt, hp.1, hp.2⟩, ?_⟩
  rintro y ⟨hy, hy1, hy2⟩
  have h1 : y ≡ x [MOD m] := hy1.trans hp.1.symm
  have h2 : y ≡ x [MOD n] := hy2.trans hp.2.symm
  have h3 := (Nat.modEq_and_modEq_iff_modEq_mul h).1 ⟨h1, h2⟩
  unfold Nat.ModEq at h3
  rw [Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hlt] at h3
  exact h3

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

theorem totient_eq_self_sub_one_iff_prime (n : ℕ) (h : 2 ≤ n) : Nat.totient n = n - 1 ↔ Nat.Prime n := by
  exact Nat.totient_eq_iff_prime (by omega)

theorem totient_eq_one_iff_eq_one_or_two (n : ℕ) : Nat.totient n = 1 ↔ n = 1 ∨ n = 2 := by
  first
  | exact Nat.totient_eq_one_iff
  | constructor
    · intro h
      by_contra hne
      push_neg at hne
      rcases Nat.lt_or_ge 2 n with h2 | h2
      · have he := Nat.totient_even h2
        rw [h] at he
        exact absurd he (by decide)
      · interval_cases n
        · simp at h
        · exact hne.1 rfl
        · exact hne.2 rfl
    · rintro (rfl | rfl)
      · simp
      · simp

theorem two_dvd_totient_of_two_lt (n : ℕ) (h : 2 < n) : 2 ∣ Nat.totient n := by
  exact even_iff_two_dvd.mp (Nat.totient_even h)

theorem three_dvd_iff_three_dvd_digit_sum (n : ℕ) : 3 ∣ n ↔ 3 ∣ (Nat.digits 10 n).sum := by
  exact Nat.three_dvd_iff n

theorem eleven_dvd_iff_alternating_digit_sum (n : ℕ) : 11 ∣ n ↔ (11 : ℤ) ∣ (((Nat.digits 10 n).map (fun d : ℕ => (d : ℤ))).alternatingSum) := by
  exact Nat.eleven_dvd_iff

theorem two_dvd_iff_last_digit_even (n : ℕ) : 2 ∣ n ↔ (n % 10 = 0 ∨ n % 10 = 2 ∨ n % 10 = 4 ∨ n % 10 = 6 ∨ n % 10 = 8) := by
  rw [Nat.dvd_iff_mod_eq_zero]
  omega

theorem modEq_three_digit_sum (n : ℕ) : n ≡ (Nat.digits 10 n).sum [MOD 3] := by
  exact Nat.modEq_digits_sum 3 10 (by norm_num) n

theorem factorial_dvd_prod_consecutive (n k : ℕ) : Nat.factorial k ∣ ∏ i ∈ Finset.range k, (n + 1 + i) := by
  have h := Nat.factorial_dvd_ascFactorial (n+1) k
  rw [Nat.ascFactorial_eq_prod_range] at h
  exact h

theorem exists_sq_mul_squarefree_decomposition (n : ℕ) : ∃ a b : ℕ, b ^ 2 * a = n ∧ Squarefree a := by
  first
  | exact Nat.sq_mul_squarefree n
  | induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases h : Squarefree n
      · exact ⟨n, 1, by simp, h⟩
      · by_cases h0 : n = 0
        · exact ⟨1, 0, by simp [h0], squarefree_one⟩
        · unfold Squarefree at h
          push_neg at h
          obtain ⟨x, ⟨k, hk⟩, hx⟩ := h
          have hx1 : x ≠ 1 := fun e => hx (by rw [e]; exact isUnit_one)
          have hx0 : x ≠ 0 := by
            intro e
            apply h0
            rw [hk, e]; simp
          have hk0 : k ≠ 0 := by
            intro e
            apply h0
            rw [hk, e]; simp
          have hx2 : 2 ≤ x := by omega
          have hlt : k < n := by
            rw [hk]
            have : 1 ≤ k := by omega
            nlinarith
          obtain ⟨a, b, hab, hs⟩ := ih k hlt
          refine ⟨a, x * b, ?_, hs⟩
          rw [hk, ← hab]
          ring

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

theorem no_int_sq_modEq_two_mod_five : ¬ ∃ x : ℤ, x ^ 2 ≡ 2 [ZMOD 5] := by
  rintro ⟨x, hx⟩
  unfold Int.ModEq at hx
  have h : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  rcases h with h | h | h | h | h <;>
  simp [pow_two, Int.mul_emod, h] at hx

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

theorem hundred_twenty_dvd_five_consecutive_product (n : ℕ) : 120 ∣ n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
  have h1 : n ≡ n % 120 [MOD 120] := (Nat.mod_modEq n 120).symm
  have h2 := ((((h1.mul (h1.add_right 1)).mul (h1.add_right 2)).mul (h1.add_right 3)).mul (h1.add_right 4))
  apply Nat.dvd_of_mod_eq_zero
  unfold Nat.ModEq at h2
  rw [h2]
  have hlt := Nat.mod_lt n (show 120 > 0 by norm_num)
  generalize n % 120 = r at hlt ⊢
  interval_cases r <;> first | rfl | norm_num

theorem six_dvd_cube_add_five_mul (n : ℤ) : (6 : ℤ) ∣ n ^ 3 + 5 * n := by
  have h : ∀ x : ZMod 6, x ^ 3 + 5 * x = 0 := by decide
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 3 + 5 * n) 6).mp
  apply h2
  push_cast
  exact h _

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

theorem fib_dvd_fib_mul (m n : ℕ) : Nat.fib m ∣ Nat.fib (m * n) := by
  first
    | exact Nat.fib_dvd m (m * n) (dvd_mul_right m n)
    | exact Nat.fib_dvd (dvd_mul_right m n)

theorem two_dvd_central_binom (n : ℕ) (h : 1 ≤ n) : 2 ∣ Nat.choose (2 * n) n := by
  have h2 := Nat.two_dvd_centralBinom_of_one_le h
  rwa [Nat.centralBinom_eq_two_mul_choose] at h2

theorem prime_dvd_factorial_iff_le (p n : ℕ) (hp : Nat.Prime p) : p ∣ Nat.factorial n ↔ p ≤ n := by
  exact hp.dvd_factorial

theorem exists_sq_add_sq_eq_mul_of_sq_add_sq (a b c d : ℕ) : ∃ x y : ℕ, (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = x ^ 2 + y ^ 2 := by
  refine ⟨(((a:ℤ)*c - b*d).natAbs), a*d + b*c, ?_⟩
  have h : (((a:ℤ)*c - b*d).natAbs : ℤ)^2 = ((a:ℤ)*c - b*d)^2 := Int.natAbs_sq _
  have h2 : (((a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) : ℕ) : ℤ) = ((((a:ℤ)*c - b*d).natAbs ^ 2 + (a*d+b*c : ℕ)^2 : ℕ) : ℤ) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    rw [h]
    ring
  exact_mod_cast h2

theorem four_dvd_sq_iff_two_dvd (n : ℤ) : (4 : ℤ) ∣ n ^ 2 ↔ (2 : ℤ) ∣ n := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := h
    rcases Int.emod_two_eq_zero_or_one n with h0 | h1
    · exact Int.dvd_of_emod_eq_zero h0
    · exfalso
      have hk : n = 2 * (n / 2) + 1 := by omega
      generalize n / 2 = k at hk
      subst hk
      have e : (2*k+1)^2 = 4*(k*k+k)+1 := by ring
      have e2 : 4*(k*k+k)+1 = 4*c := by rw [← e]; exact hc
      generalize k*k+k = m at e2
      omega
  · rintro ⟨k, hk⟩
    exact ⟨k^2, by rw [hk]; ring⟩

theorem int_sq_mod_three_of_not_dvd (n : ℤ) (h : ¬ (3 : ℤ) ∣ n) : n ^ 2 % 3 = 1 := by
  have h' : n % 3 ≠ 0 := fun h0 => h (Int.dvd_of_emod_eq_zero h0)
  have h2 : n % 3 = 1 ∨ n % 3 = 2 := by omega
  have e : n ^ 2 = n * n := by ring
  rw [e, Int.mul_emod]
  rcases h2 with h2 | h2 <;> rw [h2] <;> norm_num

theorem three_dvd_sq_iff_three_dvd (n : ℤ) : (3 : ℤ) ∣ n ^ 2 ↔ (3 : ℤ) ∣ n := by
  have hp : Prime (3 : ℤ) := by
    have := Nat.prime_iff_prime_int.mp Nat.prime_three
    exact_mod_cast this
  constructor
  · intro h
    exact hp.dvd_of_dvd_pow h
  · intro h
    exact dvd_pow h (by norm_num)

theorem three_dvd_sq_sub_one_of_not_dvd (n : ℤ) (h : ¬ (3 : ℤ) ∣ n) : (3 : ℤ) ∣ n ^ 2 - 1 := by
  have h3 : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h3 with h1 | h2
  · have hk : n = 3 * (n / 3) + 1 := by omega
    generalize n / 3 = k at hk
    rw [hk]
    exact ⟨3 * k ^ 2 + 2 * k, by ring⟩
  · have hk : n = 3 * (n / 3) + 2 := by omega
    generalize n / 3 = k at hk
    rw [hk]
    exact ⟨3 * k ^ 2 + 4 * k + 1, by ring⟩

theorem five_dvd_fourth_pow_sub_one_of_not_dvd (n : ℤ) (h : ¬ (5 : ℤ) ∣ n) : (5 : ℤ) ∣ n ^ 4 - 1 := by
  have h1 : ((n : ℤ) : ZMod 5) ≠ 0 := by
    intro hc
    apply h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd n 5).mp hc
  have key : ∀ x : ZMod 5, x ≠ 0 → x ^ 4 - 1 = 0 := by decide
  have h2 : (((n ^ 4 - 1 : ℤ)) : ZMod 5) = 0 := by
    push_cast
    exact key _ h1
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h2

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

theorem prime_dvd_int_sq_sub_sq (p : ℕ) (hp : Nat.Prime p) (a b : ℤ) (h : (p : ℤ) ∣ a ^ 2 - b ^ 2) : (p : ℤ) ∣ a - b ∨ (p : ℤ) ∣ a + b := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h2 : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
  rw [h2] at h
  exact hp'.dvd_or_dvd h

theorem divisors_twelve : Nat.divisors 12 = {1, 2, 3, 4, 6, 12} := by
  decide

theorem perfect_six : Nat.Perfect 6 := by
  refine ⟨?_, by norm_num⟩
  first
    | decide
    | rfl
    | (have h : Nat.properDivisors 6 = {1, 2, 3} := by decide
       rw [h]; simp)

theorem twelve_abundant : 12 < ∑ i ∈ Nat.properDivisors 12, i := by
  first
    | decide
    | (simp [Nat.properDivisors]; decide)
    | norm_num [Nat.properDivisors, Finset.sum_filter, Finset.sum_range_succ]

theorem amicable_220_284 : (∑ i ∈ Nat.properDivisors 220, i = 284) ∧ (∑ i ∈ Nat.properDivisors 284, i = 220) := by
  refine ⟨?_, ?_⟩
  · first
      | decide
      | rfl
      | simp [Nat.properDivisors]
  · first
      | decide
      | rfl
      | simp [Nat.properDivisors]

theorem card_divisors_sixty : (Nat.divisors 60).card = 12 := by
  first
    | decide
    | rfl
    | simp [Nat.divisors]
    | (rw [show (60:ℕ) = 2^2 * 3 * 5 by norm_num]; decide)

theorem totient_thirty_six : Nat.totient 36 = 12 := by
  have h4 : Nat.totient (2^2) = 2^(2-1)*(2-1) :=
    Nat.totient_prime_pow Nat.prime_two (by norm_num)
  have h9 : Nat.totient (3^2) = 3^(2-1)*(3-1) :=
    Nat.totient_prime_pow Nat.prime_three (by norm_num)
  norm_num at h4 h9
  have h : (36:ℕ) = 4 * 9 := by norm_num
  rw [h, Nat.totient_mul (by norm_num), h4, h9]

theorem prime_one_thousand_nine : Nat.Prime 1009 := by norm_num

theorem not_prime_one_thousand_one : ¬ Nat.Prime 1001 := by
  norm_num

theorem squarefree_thirty : Squarefree 30 := by
  intro x hx
  have h1 : x * x ≤ 30 := Nat.le_of_dvd (by norm_num) hx
  have h2 : x ≤ 5 := by nlinarith
  interval_cases x <;> first | exact isUnit_one | (exfalso; revert hx; decide)

theorem gcd_2024_1024 : Nat.gcd 2024 1024 = 8 := by
  norm_num

theorem lcm_twelve_eighteen : Nat.lcm 12 18 = 36 := by
  decide

theorem exists_bezout_240_46 : ∃ x y : ℤ, 240 * x + 46 * y = 2 := by
  exact ⟨-9, 47, by norm_num⟩

theorem exists_inverse_seven_mod_twenty_six : ∃ x : ℕ, x < 26 ∧ 7 * x % 26 = 1 := by
  exact ⟨15, by norm_num, by norm_num⟩

theorem int_modEq_three_mul_iff (x : ℤ) : 3 * x ≡ 4 [ZMOD 7] ↔ x ≡ 6 [ZMOD 7] := by
  unfold Int.ModEq
  omega

theorem five_mul_mod_eleven_iff (x : ℕ) : 5 * x % 11 = 3 ↔ x % 11 = 5 := by
  omega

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

theorem seven_dvd_two_pow_sub_one_iff (n : ℕ) : 7 ∣ 2 ^ n - 1 ↔ 3 ∣ n := by
  have h8 : (2^3)^(n/3) % 7 = 1 := by
    rw [Nat.pow_mod]; norm_num
  have h1 : 2^n % 7 = 2^(n%3) % 7 := by
    conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul]
    rw [Nat.mul_mod, h8]
    simp
  have hpos : 1 ≤ 2^n := Nat.one_le_two_pow
  have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  generalize hx : 2^n = x at *
  rcases hr with h | h | h
  · rw [h] at h1
    omega
  · rw [h] at h1
    omega
  · rw [h] at h1
    omega

theorem nine_dvd_two_digit_reverse_sub (a b : ℤ) : (9 : ℤ) ∣ (10 * a + b) - (10 * b + a) := by
  exact ⟨a - b, by ring⟩

theorem ninety_nine_dvd_three_digit_reverse_sub (a b c : ℤ) : (99 : ℤ) ∣ (100 * a + 10 * b + c) - (100 * c + 10 * b + a) := by
  exact ⟨a - c, by ring⟩

theorem exists_sq_eq_four_consecutive_product_add_one (n : ℕ) : ∃ k : ℕ, n * (n + 1) * (n + 2) * (n + 3) + 1 = k ^ 2 := by
  refine ⟨n ^ 2 + 3 * n + 1, ?_⟩
  ring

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

theorem prime_eq_of_dvd_prime_pow (p q k : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ∣ q ^ k) : p = q := by
  exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)

theorem prime_mod_three_of_ne_three (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 3) : p % 3 = 1 ∨ p % 3 = 2 := by
  have h0 : p % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hp).mp hd with h1 | h1
    · omega
    · exact h h1.symm
  omega

theorem prime_mod_eight_of_ne_two (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
  have h2 := hp.eq_two_or_odd
  rcases h2 with h2 | h2
  · exact absurd h2 h
  · omega

theorem prime_dvd_two_pow_pred_sub_one (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : p ∣ 2 ^ (p - 1) - 1 := by
  haveI := Fact.mk hp
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h3 : ((2:ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [CharP.cast_eq_zero_iff (ZMod p) p] at h3
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h3
    exact h this
  have hf := ZMod.pow_card_sub_one_eq_one h2
  rw [← CharP.cast_eq_zero_iff (ZMod p) p]
  have hle : 1 ≤ 2^(p-1) := Nat.one_le_two_pow
  rw [Nat.cast_sub hle]
  simp [hf]

theorem prime_dvd_factorial_pred_add_one (p : ℕ) (hp : Nat.Prime p) : p ∣ Nat.factorial (p - 1) + 1 := by
  haveI := Fact.mk hp
  have h := ZMod.wilsons_lemma (p := p)
  have h2 : (((Nat.factorial (p - 1) + 1 : ℕ)) : ZMod p) = 0 := by
    push_cast
    rw [h]
    ring
  first
    | exact (ZMod.natCast_eq_zero_iff _ _).mp h2
    | exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp h2
    | exact (ZMod.natCast_self_eq_zero).mp h2

theorem int_modEq_of_mul_modEq_mul_gcd_one (a b c n : ℤ) (h : Int.gcd c n = 1) (hab : a * c ≡ b * c [ZMOD n]) : a ≡ b [ZMOD n] := by
  have hc : IsCoprime n c := (Int.isCoprime_iff_gcd_eq_one.mpr h).symm
  have h1 : n ∣ b * c - a * c := Int.modEq_iff_dvd.mp hab
  have h2 : n ∣ (b - a) * c := by
    have : (b - a) * c = b * c - a * c := by ring
    rw [this]; exact h1
  exact Int.modEq_iff_dvd.mpr (hc.dvd_of_dvd_mul_right h2)

theorem sum_divisors_two_pow (n : ℕ) : ∑ d ∈ Nat.divisors (2 ^ n), d = 2 ^ (n + 1) - 1 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range (m + 1), 2 ^ i = 2 ^ (m + 1) - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      have h2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
      omega
  rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
  exact h n

theorem prime_cube_add_one_eq_one (n : ℕ) (h : Nat.Prime (n ^ 3 + 1)) : n = 1 := by
  rcases n with _ | _ | m
  · norm_num at h
  · rfl
  · have e : (m+1+1)^3+1 = (m+3)*(m^2+3*m+3) := by ring
    rw [e, Nat.prime_mul_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
    · nlinarith [sq_nonneg m]
    · omega

theorem twentyfive_dvd_iff_twentyfive_dvd_mod_hundred (n : ℕ) : 25 ∣ n ↔ 25 ∣ n % 100 := by
  omega

theorem sixteen_dvd_iff_sixteen_dvd_mod_ten_thousand (n : ℕ) : 16 ∣ n ↔ 16 ∣ n % 10000 := by
  omega

theorem int_sq_mod_twentyfour_of_coprime_six (n : ℤ) (h2 : ¬ (2 : ℤ) ∣ n) (h3 : ¬ (3 : ℤ) ∣ n) : n ^ 2 % 24 = 1 := by
  have h2' : n % 2 ≠ 0 := fun h => h2 (Int.dvd_of_emod_eq_zero h)
  have h3' : n % 3 ≠ 0 := fun h => h3 (Int.dvd_of_emod_eq_zero h)
  have h : n % 24 = 0 ∨ n % 24 = 1 ∨ n % 24 = 2 ∨ n % 24 = 3 ∨ n % 24 = 4 ∨ n % 24 = 5 ∨ n % 24 = 6 ∨ n % 24 = 7 ∨ n % 24 = 8 ∨ n % 24 = 9 ∨ n % 24 = 10 ∨ n % 24 = 11 ∨ n % 24 = 12 ∨ n % 24 = 13 ∨ n % 24 = 14 ∨ n % 24 = 15 ∨ n % 24 = 16 ∨ n % 24 = 17 ∨ n % 24 = 18 ∨ n % 24 = 19 ∨ n % 24 = 20 ∨ n % 24 = 21 ∨ n % 24 = 22 ∨ n % 24 = 23 := by omega
  rw [pow_two, Int.mul_emod]
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> first | omega | norm_num

theorem six_pow_mod_ten (n : ℕ) (h : 1 ≤ n) : 6 ^ n % 10 = 6 := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    omega

theorem two_pow_add_four_modEq_mod_ten (n : ℕ) (h : 1 ≤ n) : 2 ^ (n + 4) ≡ 2 ^ n [MOD 10] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : 2^(m+1+4) = 32 * 2^m := by ring
  have h2 : 2^(m+1) = 2 * 2^m := by ring
  rw [h1, h2]
  exact Nat.ModEq.mul_right _ (by unfold Nat.ModEq; norm_num)

theorem odd_sq_add_self_add_one (n : ℕ) : Odd (n ^ 2 + n + 1) := by
  have h : Even (n * (n+1)) := Nat.even_mul_succ_self n
  have h2 : n^2 + n + 1 = n * (n+1) + 1 := by ring
  rw [h2]
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by rw [hk]; ring⟩

theorem eight_dvd_prime_sq_sub_one (p : ℕ) (hp : Nat.Prime p) (h : 3 ≤ p) : 8 ∣ p ^ 2 - 1 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h8 : p ^ 2 % 8 = 1 := by
    have : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    rcases this with h | h | h | h <;> simp [pow_two, Nat.mul_mod, h]
  have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
  omega

theorem int_sq_mod_nine (n : ℤ) : n ^ 2 % 9 = 0 ∨ n ^ 2 % 9 = 1 ∨ n ^ 2 % 9 = 4 ∨ n ^ 2 % 9 = 7 := by
  have h : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 6 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
  have this : n ^ 2 % 9 = ((n % 9) * (n % 9)) % 9 := by
    rw [pow_two, Int.mul_emod]
  rw [this]
  rcases h with h | h | h | h | h | h | h | h | h <;> simp [h]

theorem int_sq_mod_eleven (n : ℤ) : n ^ 2 % 11 = 0 ∨ n ^ 2 % 11 = 1 ∨ n ^ 2 % 11 = 3 ∨ n ^ 2 % 11 = 4 ∨ n ^ 2 % 11 = 5 ∨ n ^ 2 % 11 = 9 := by
  have h : n ^ 2 % 11 = ((n % 11) * (n % 11)) % 11 := by
    rw [pow_two, Int.mul_emod]
  have h1 : 0 ≤ n % 11 := by omega
  have h2 : n % 11 < 11 := by omega
  rw [h]
  generalize n % 11 = r at h1 h2 ⊢
  interval_cases r <;> simp

theorem int_sq_mod_thirteen (n : ℤ) : n ^ 2 % 13 = 0 ∨ n ^ 2 % 13 = 1 ∨ n ^ 2 % 13 = 3 ∨ n ^ 2 % 13 = 4 ∨ n ^ 2 % 13 = 9 ∨ n ^ 2 % 13 = 10 ∨ n ^ 2 % 13 = 12 := by
  have h : n % 13 = 0 ∨ n % 13 = 1 ∨ n % 13 = 2 ∨ n % 13 = 3 ∨ n % 13 = 4 ∨ n % 13 = 5 ∨ n % 13 = 6 ∨ n % 13 = 7 ∨ n % 13 = 8 ∨ n % 13 = 9 ∨ n % 13 = 10 ∨ n % 13 = 11 ∨ n % 13 = 12 := by omega
  rw [pow_two, Int.mul_emod]
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]

theorem int_cube_mod_thirteen (n : ℤ) : n ^ 3 % 13 = 0 ∨ n ^ 3 % 13 = 1 ∨ n ^ 3 % 13 = 5 ∨ n ^ 3 % 13 = 8 ∨ n ^ 3 % 13 = 12 := by
  have h : n ^ 3 % 13 = ((n % 13) ^ 3) % 13 := by
    simp [pow_succ, Int.mul_emod]
  have h0 : 0 ≤ n % 13 := Int.emod_nonneg _ (by norm_num)
  have h1 : n % 13 < 13 := Int.emod_lt_of_pos _ (by norm_num)
  rw [h]
  generalize n % 13 = m at h0 h1
  interval_cases m <;> simp

theorem int_fourth_pow_mod_eight (n : ℤ) : n ^ 4 % 8 = 0 ∨ n ^ 4 % 8 = 1 := by
  have h : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;>
    simp [pow_succ, Int.mul_emod, h]

theorem int_sixth_pow_mod_nine (n : ℤ) : n ^ 6 % 9 = 0 ∨ n ^ 6 % 9 = 1 := by
  have h : n ^ 6 % 9 = (n % 9) ^ 6 % 9 := (((Int.mod_modEq n 9).symm).pow 6)
  rw [h]
  have : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 6 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
  rcases this with h' | h' | h' | h' | h' | h' | h' | h' | h' <;> rw [h'] <;> norm_num

theorem int_sq_mod_sixteen (n : ℤ) : n ^ 2 % 16 = 0 ∨ n ^ 2 % 16 = 1 ∨ n ^ 2 % 16 = 4 ∨ n ^ 2 % 16 = 9 := by
  have h : n % 16 = 0 ∨ n % 16 = 1 ∨ n % 16 = 2 ∨ n % 16 = 3 ∨ n % 16 = 4 ∨ n % 16 = 5 ∨ n % 16 = 6 ∨ n % 16 = 7 ∨ n % 16 = 8 ∨ n % 16 = 9 ∨ n % 16 = 10 ∨ n % 16 = 11 ∨ n % 16 = 12 ∨ n % 16 = 13 ∨ n % 16 = 14 ∨ n % 16 = 15 := by omega
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> simp [pow_two, Int.mul_emod, h]

theorem gcd_self_add_two_dvd_two (n : ℕ) : Nat.gcd n (n + 2) ∣ 2 := by
  have h1 := Nat.gcd_dvd_left n (n+2)
  have h2 := Nat.gcd_dvd_right n (n+2)
  first
    | exact (Nat.dvd_add_right h1).mp h2
    | simpa using Nat.dvd_sub' h2 h1
    | simpa using Nat.dvd_sub h2 h1

theorem gcd_mul_succ_add_two_dvd_two (n : ℕ) : Nat.gcd (n * (n + 1)) (n + 2) ∣ 2 := by
  have h1 : ((Nat.gcd (n * (n + 1)) (n + 2) : ℕ) : ℤ) ∣ ((n:ℤ) * ((n:ℤ) + 1)) := by
    exact_mod_cast Nat.gcd_dvd_left (n * (n + 1)) (n + 2)
  have h2 : ((Nat.gcd (n * (n + 1)) (n + 2) : ℕ) : ℤ) ∣ ((n:ℤ) + 2) := by
    exact_mod_cast Nat.gcd_dvd_right (n * (n + 1)) (n + 2)
  have h3 : ((Nat.gcd (n * (n + 1)) (n + 2) : ℕ) : ℤ) ∣ 2 := by
    have := dvd_sub h1 (dvd_mul_of_dvd_left h2 ((n:ℤ) - 1))
    have e : (n:ℤ) * ((n:ℤ) + 1) - ((n:ℤ) + 2) * ((n:ℤ) - 1) = 2 := by ring
    rw [e] at this
    exact this
  exact_mod_cast h3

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

theorem two_dvd_both_of_four_dvd_sum_two_squares (a b : ℤ) (h : (4 : ℤ) ∣ a ^ 2 + b ^ 2) : (2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b := by
  rcases Int.even_or_odd' a with ⟨k, hk | hk⟩ <;>
  rcases Int.even_or_odd' b with ⟨m, hm | hm⟩ <;>
  subst hk <;> subst hm
  · constructor
    · exact ⟨k, rfl⟩
    · exact ⟨m, rfl⟩
  · exfalso
    have e : (2*k)^2 + (2*m+1)^2 = 4*(k^2+m^2+m) + 1 := by ring
    rw [e] at h
    generalize k^2+m^2+m = x at h
    omega
  · exfalso
    have e : (2*k+1)^2 + (2*m)^2 = 4*(k^2+k+m^2) + 1 := by ring
    rw [e] at h
    generalize k^2+k+m^2 = x at h
    omega
  · exfalso
    have e : (2*k+1)^2 + (2*m+1)^2 = 4*(k^2+k+m^2+m) + 2 := by ring
    rw [e] at h
    generalize k^2+k+m^2+m = x at h
    omega

theorem no_int_cube_add_cube_eq_four : ¬ ∃ x y : ℤ, x ^ 3 + y ^ 3 = 4 := by
  rintro ⟨x, y, h⟩
  have cube : ∀ z : ℤ, z^3 % 9 = 0 ∨ z^3 % 9 = 1 ∨ z^3 % 9 = 8 := by
    intro z
    have : z % 9 = 0 ∨ z % 9 = 1 ∨ z % 9 = 2 ∨ z % 9 = 3 ∨ z % 9 = 4 ∨ z % 9 = 5 ∨ z % 9 = 6 ∨ z % 9 = 7 ∨ z % 9 = 8 := by omega
    rcases this with h|h|h|h|h|h|h|h|h <;> simp [pow_succ, Int.mul_emod, h]
  have hx := cube x
  have hy := cube y
  generalize x^3 = a at *
  generalize y^3 = b at *
  omega

theorem no_int_sq_eq_seven_mul_add_three : ¬ ∃ x y : ℤ, x ^ 2 = 7 * y + 3 := by
  rintro ⟨x, y, h⟩
  have h1 : x ^ 2 % 7 = 3 := by omega
  rw [pow_two, Int.mul_emod] at h1
  have h2 : 0 ≤ x % 7 := by omega
  have h3 : x % 7 < 7 := by omega
  generalize x % 7 = r at h1 h2 h3
  interval_cases r <;> omega

theorem no_sq_sub_sq_eq_four_mul_add_two (k : ℤ) : ¬ ∃ x y : ℤ, x ^ 2 - y ^ 2 = 4 * k + 2 := by
  rintro ⟨x, y, h⟩
  rcases Int.even_or_odd' x with ⟨a, rfl | rfl⟩ <;>
  rcases Int.even_or_odd' y with ⟨b, rfl | rfl⟩
  · obtain ⟨M, hM⟩ : ∃ M : ℤ, (2*a)^2 - (2*b)^2 = 4*M + 0 := ⟨a^2-b^2, by ring⟩
    rw [hM] at h
    omega
  · obtain ⟨M, hM⟩ : ∃ M : ℤ, (2*a)^2 - (2*b+1)^2 = 4*M + (-1) := ⟨a^2-b^2-b, by ring⟩
    rw [hM] at h
    omega
  · obtain ⟨M, hM⟩ : ∃ M : ℤ, (2*a+1)^2 - (2*b)^2 = 4*M + 1 := ⟨a^2+a-b^2, by ring⟩
    rw [hM] at h
    omega
  · obtain ⟨M, hM⟩ : ∃ M : ℤ, (2*a+1)^2 - (2*b+1)^2 = 4*M + 0 := ⟨a^2+a-b^2-b, by ring⟩
    rw [hM] at h
    omega

theorem pythagorean_parametrization_identity (m n : ℤ) : (m ^ 2 - n ^ 2) ^ 2 + (2 * m * n) ^ 2 = (m ^ 2 + n ^ 2) ^ 2 := by
  ring

theorem prime_dvd_lcm_iff (p a b : ℕ) (hp : Nat.Prime p) : p ∣ Nat.lcm a b ↔ p ∣ a ∨ p ∣ b := by
  constructor
  · intro h
    have h2 : Nat.lcm a b ∣ a * b := Dvd.intro_left _ (Nat.gcd_mul_lcm a b)
    exact (Nat.Prime.dvd_mul hp).mp (h.trans h2)
  · rintro (h | h)
    · exact h.trans (Nat.dvd_lcm_left a b)
    · exact h.trans (Nat.dvd_lcm_right a b)

theorem coprime_lcm_of_coprime (a b c : ℕ) (ha : Nat.Coprime a c) (hb : Nat.Coprime b c) : Nat.Coprime (Nat.lcm a b) c := by
  have h1 : Nat.lcm a b ∣ a * b := Nat.lcm_dvd (Dvd.intro b rfl) (Dvd.intro_left a rfl)
  have h2 : Nat.Coprime (a * b) c := by
    first
      | exact Nat.coprime_mul_iff_left.mpr ⟨ha, hb⟩
      | exact Nat.Coprime.mul_left ha hb
      | exact (Nat.Coprime.mul_right ha.symm hb.symm).symm
  exact Nat.Coprime.coprime_dvd_left h1 h2

theorem gcd_five_mul_add_two_seven_mul_add_three (n : ℕ) : Nat.gcd (5 * n + 2) (7 * n + 3) = 1 := by
  have h1 : Nat.gcd (5*n+2) (7*n+3) ∣ 5*n+2 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (5*n+2) (7*n+3) ∣ 7*n+3 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (5*n+2) (7*n+3) ∣ 5*(7*n+3) := Dvd.dvd.mul_left h2 5
  have h4 : Nat.gcd (5*n+2) (7*n+3) ∣ 7*(5*n+2) := Dvd.dvd.mul_left h1 7
  have h6 : 5*(7*n+3) = 7*(5*n+2) + 1 := by omega
  rw [h6] at h3
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h4).mp h3)

theorem prime_pow_eq_prime_pow_imp (p q a b : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (ha : 0 < a) (hb : 0 < b) (h : p ^ a = q ^ b) : p = q ∧ a = b := by
  have h1 : p ∣ q ^ b := by
    rw [← h]
    exact dvd_pow_self p ha.ne'
  have h2 : p ∣ q := hp.dvd_of_dvd_pow h1
  have h3 : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp h2
  subst h3
  refine ⟨rfl, ?_⟩
  exact Nat.pow_right_injective hp.two_le (by simpa using h)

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

theorem sum_divisors_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : ∑ d ∈ Nat.divisors (p * q), d = (p + 1) * (q + 1) := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr h
  have h1 := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop
  simp only [ArithmeticFunction.sigma_one_apply] at h1
  have hp' : ∑ d ∈ p.divisors, d = p + 1 := by
    rw [hp.divisors, Finset.sum_pair hp.one_lt.ne]
    omega
  have hq' : ∑ d ∈ q.divisors, d = q + 1 := by
    rw [hq.divisors, Finset.sum_pair hq.one_lt.ne]
    omega
  rw [h1, hp', hq']

theorem fourth_pow_mod_ten_mem (n : ℕ) : n ^ 4 % 10 = 0 ∨ n ^ 4 % 10 = 1 ∨ n ^ 4 % 10 = 5 ∨ n ^ 4 % 10 = 6 := by
  have h : n % 10 < 10 := Nat.mod_lt _ (by norm_num)
  rw [Nat.pow_mod]
  generalize n % 10 = r at h ⊢
  interval_cases r <;> first | decide | norm_num

theorem three_pow_add_two_modEq_mod_eight (n : ℕ) : 3 ^ (n + 2) ≡ 3 ^ n [MOD 8] := by
  have h : (9:ℕ) ≡ 1 [MOD 8] := by decide
  have h2 := h.mul_left (3^n)
  have e : 3 ^ (n + 2) = 3 ^ n * 9 := by
    rw [pow_add]; norm_num
  rw [e]
  calc 3 ^ n * 9 ≡ 3 ^ n * 1 [MOD 8] := h2
    _ = 3 ^ n := mul_one _

theorem two_pow_add_twelve_modEq_mod_thirteen (n : ℕ) : 2 ^ (n + 12) ≡ 2 ^ n [MOD 13] := by
  have h : 2 ^ 12 ≡ 1 [MOD 13] := by
    unfold Nat.ModEq
    norm_num
  have h2 := Nat.ModEq.mul_left (2 ^ n) h
  rw [mul_one] at h2
  rw [pow_add]
  exact h2

theorem three_pow_add_three_modEq_mod_thirteen (n : ℕ) : 3 ^ (n + 3) ≡ 3 ^ n [MOD 13] := by
  have h : (3:ℕ)^3 ≡ 1 [MOD 13] := by
    unfold Nat.ModEq
    norm_num
  have h2 := h.mul_left (3^n)
  calc 3 ^ (n + 3) = 3 ^ n * 3 ^ 3 := pow_add 3 n 3
    _ ≡ 3 ^ n * 1 [MOD 13] := h2
    _ = 3 ^ n := mul_one _

theorem ten_pow_add_six_modEq_mod_seven (n : ℕ) : 10 ^ (n + 6) ≡ 10 ^ n [MOD 7] := by
  have h : 10 ^ 6 ≡ 1 [MOD 7] := by
    unfold Nat.ModEq
    norm_num
  calc 10 ^ (n+6) = 10^n * 10^6 := pow_add _ _ _
    _ ≡ 10^n * 1 [MOD 7] := Nat.ModEq.mul_left _ h
    _ = 10^n := mul_one _

theorem seven_pow_modEq_neg_one_pow_mod_eight (n : ℕ) : (7 : ℤ) ^ n ≡ (-1) ^ n [ZMOD 8] := by
  have h : (7 : ℤ) ≡ -1 [ZMOD 8] := by
    unfold Int.ModEq
    norm_num
  exact h.pow n

theorem totient_thirty : Nat.totient 30 = 8 := by
  first
  | decide
  | rfl
  | (have h6 : Nat.totient 6 = 2 := by
       rw [show (6:ℕ) = 2*3 by norm_num, Nat.totient_mul (by norm_num),
         Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
     rw [show (30:ℕ) = 6*5 by norm_num, Nat.totient_mul (by norm_num), h6,
       Nat.totient_prime (by norm_num)])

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

theorem three_pow_hundred_mod_seven : 3 ^ 100 % 7 = 4 := by
  norm_num

theorem two_pow_fifty_mod_eleven : 2 ^ 50 % 11 = 1 := by
  norm_num

theorem crt_mod_three_five (x : ℕ) (h3 : x % 3 = 1) (h5 : x % 5 = 2) : x % 15 = 7 := by
  omega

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

theorem exists_pos_pow_modEq_one (a n : ℕ) (h : Nat.Coprime a n) (hn : 0 < n) : ∃ k : ℕ, 0 < k ∧ a ^ k ≡ 1 [MOD n] := by
  refine ⟨Nat.totient n, ?_, Nat.ModEq.pow_totient h⟩
  exact Nat.pos_of_ne_zero (by rw [Ne, Nat.totient_eq_zero]; omega)

theorem not_isSquare_neg_one_zmod_three : ¬ IsSquare (-1 : ZMod 3) := by
  rintro ⟨r, hr⟩
  revert r
  decide

theorem coprime_self_mul_add_one (n k : ℕ) : Nat.Coprime n (n * k + 1) := by
  show Nat.gcd n (n*k+1) = 1
  have h1 : Nat.gcd n (n*k+1) ∣ n := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd n (n*k+1) ∣ n*k+1 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd n (n*k+1) ∣ n*k := Dvd.dvd.mul_right h1 k
  have h4 : Nat.gcd n (n*k+1) ∣ 1 := (Nat.dvd_add_right h3).mp h2
  exact Nat.dvd_one.mp h4

theorem eight_dvd_odd_sq_sub_odd_sq (a b : ℤ) (ha : Odd a) (hb : Odd b) : (8 : ℤ) ∣ a ^ 2 - b ^ 2 := by
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨m, rfl⟩ := hb
  obtain ⟨p, hp⟩ := Int.even_mul_succ_self k
  obtain ⟨q, hq⟩ := Int.even_mul_succ_self m
  refine ⟨p - q, ?_⟩
  nlinarith [hp, hq]

theorem five_pow_modEq_one_mod_four (n : ℕ) : 5 ^ n ≡ 1 [MOD 4] := by
  have h : 5 ≡ 1 [MOD 4] := by decide
  have h2 := h.pow n
  rw [one_pow] at h2
  exact h2

end NumberTheory
