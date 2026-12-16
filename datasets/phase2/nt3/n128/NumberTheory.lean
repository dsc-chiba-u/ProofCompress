import Mathlib

namespace NumberTheory

theorem two_dvd_mul_succ (n : ℕ) : 2 ∣ n * (n + 1) := by
  exact even_iff_two_dvd.mp (Nat.even_mul_succ_self n)

theorem sq_mod_four_zero_or_one (n : ℤ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rw [pow_two, Int.mul_emod]
  rcases h4 with h | h | h | h <;> simp [h]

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

theorem sq_mod_three_zero_or_one (n : ℤ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;> rw [pow_two, Int.mul_emod, h] <;> norm_num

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

theorem even_sq_add_sq_iff (a b : ℤ) : Even (a ^ 2 + b ^ 2) ↔ Even (a + b) := by
  rw [Int.even_add, Int.even_add, Int.even_pow, Int.even_pow]
  simp

theorem sq_mod_five_cases (n : ℤ) : n ^ 2 % 5 = 0 ∨ n ^ 2 % 5 = 1 ∨ n ^ 2 % 5 = 4 := by
  have h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  have h2 : n ^ 2 % 5 = (n % 5) * (n % 5) % 5 := by
    rw [pow_two]
    exact Int.mul_emod n n 5
  rcases h with h | h | h | h | h <;> rw [h2, h] <;> norm_num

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

theorem not_three_dvd_sq_add_self_add_two (n : ℤ) : ¬ (3 : ℤ) ∣ n ^ 2 + n + 2 := by
  intro h
  have h3 : (n^2 + n + 2) % 3 = 0 := Int.emod_eq_zero_of_dvd h
  have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases this with h0 | h1 | h2
  · simp [pow_two, Int.add_emod, Int.mul_emod, h0] at h3
  · simp [pow_two, Int.add_emod, Int.mul_emod, h1] at h3
  · simp [pow_two, Int.add_emod, Int.mul_emod, h2] at h3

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

theorem thirteen_dvd_three_pow_three_mul_sub_one (n : ℕ) : (13 : ℤ) ∣ 3 ^ (3 * n) - 1 := by
  have h : (27:ℤ) - 1 ∣ 27 ^ n - 1 ^ n := sub_dvd_pow_sub_pow _ _ _
  rw [one_pow] at h
  have h2 : (3:ℤ) ^ (3 * n) = 27 ^ n := by
    rw [pow_mul]; norm_num
  rw [h2]
  have h3 : (13:ℤ) ∣ 27 - 1 := ⟨2, by norm_num⟩
  exact dvd_trans h3 h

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

theorem int_gcd_sq_add_one_dvd_two (n : ℤ) : (Int.gcd (n ^ 2 + 1) (n + 1) : ℤ) ∣ 2 := by
  have h1 : (Int.gcd (n^2+1) (n+1) : ℤ) ∣ n^2+1 := Int.gcd_dvd_left ..
  have h2 : (Int.gcd (n^2+1) (n+1) : ℤ) ∣ n+1 := Int.gcd_dvd_right ..
  have h3 : (Int.gcd (n^2+1) (n+1) : ℤ) ∣ (n^2+1) - (n+1)*(n-1) :=
    dvd_sub h1 (dvd_mul_of_dvd_left h2 _)
  have h4 : (n^2+1) - (n+1)*(n-1) = 2 := by ring
  rw [h4] at h3
  exact h3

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

theorem totient_mul_distinct_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : Nat.totient (p * q) = (p - 1) * (q - 1) := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hne), Nat.totient_prime hp, Nat.totient_prime hq]

theorem card_divisors_mul_distinct_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : (Nat.divisors (p * q)).card = 4 := by
  have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  rw [Nat.Coprime.card_divisors_mul hc, Nat.Prime.divisors hp, Nat.Prime.divisors hq,
    Finset.card_pair hp.one_lt.ne, Finset.card_pair hq.one_lt.ne]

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

theorem wilson_int_modeq (p : ℕ) (hp : p.Prime) : ((Nat.factorial (p - 1) : ℕ) : ℤ) ≡ -1 [ZMOD p] := by
  haveI := Fact.mk hp
  have h := ZMod.wilsons_lemma (p := p)
  apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
  push_cast
  exact h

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

theorem sum_proper_divisors_496 : ∑ i ∈ Nat.properDivisors 496, i = 496 := by
  first
    | decide +kernel
    | rfl
    | decide
    | simp [Nat.properDivisors, Finset.sum_filter, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]

theorem prime_two_pow_thirteen_sub_one : Nat.Prime (2 ^ 13 - 1) := by
  norm_num

theorem not_prime_forty_one_poly : ¬ Nat.Prime (41 ^ 2 + 41 + 41) := by
  norm_num

theorem coprime_two_pow_of_odd (k m : ℕ) (h : Odd m) : Nat.Coprime (2 ^ k) m := by
  obtain ⟨t, ht⟩ := h
  apply Nat.Coprime.pow_left
  apply (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
  intro hd
  omega

theorem gcd_1071_462 : Nat.gcd 1071 462 = 21 := by
  norm_num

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

theorem no_sq_eq_two_zmod_thirteen : ¬ ∃ x : ZMod 13, x ^ 2 = 2 := by
  decide

theorem sq_mod_sixteen_cases (n : ℤ) : n ^ 2 % 16 = 0 ∨ n ^ 2 % 16 = 1 ∨ n ^ 2 % 16 = 4 ∨ n ^ 2 % 16 = 9 := by
  have h : n^2 % 16 = ((n%16)*(n%16)) % 16 := by rw [pow_two, Int.mul_emod]
  have h0 : 0 ≤ n % 16 := Int.emod_nonneg _ (by norm_num)
  have h1 : n % 16 < 16 := Int.emod_lt_of_pos _ (by norm_num)
  rw [h]
  obtain ⟨r, hr⟩ : ∃ r, r = n % 16 := ⟨_, rfl⟩
  rw [← hr] at h0 h1 ⊢
  interval_cases r <;> omega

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

theorem pythagorean_parametrization (m n : ℤ) : (m ^ 2 - n ^ 2) ^ 2 + (2 * m * n) ^ 2 = (m ^ 2 + n ^ 2) ^ 2 := by
  ring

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

theorem totient_hundred : Nat.totient 100 = 40 := by
  have h : (100:ℕ) = 2^2 * 5^2 := by norm_num
  rw [h, Nat.totient_mul (by norm_num : Nat.Coprime (2^2) (5^2)),
    Nat.totient_prime_pow Nat.prime_two (by norm_num : 0 < 2),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 5) (by norm_num : 0 < 2)]
  norm_num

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

theorem int_mul_pow_prime_sub_two_modeq_one (p : ℕ) (hp : p.Prime) (a : ℤ) (h : ¬ (p : ℤ) ∣ a) : a * a ^ (p - 2) ≡ 1 [ZMOD p] := by
  have hirr : Irreducible (p : ℤ) := (Nat.prime_iff_prime_int.mp hp).irreducible
  have hcop : IsCoprime (p : ℤ) a := (Irreducible.coprime_iff_not_dvd hirr).mpr h
  have key := Int.ModEq.pow_card_sub_one_eq_one hp hcop.symm
  have h2 := hp.two_le
  have e : p - 1 = (p - 2) + 1 := by omega
  rw [e, pow_succ'] at key
  exact key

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

theorem perfect_six : Nat.Perfect 6 := by
  refine ⟨?_, by norm_num⟩
  first
    | decide
    | rfl
    | (simp [Nat.properDivisors]; decide)

theorem totient_two_mul_prime (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : Nat.totient (2 * p) = p - 1 := by
  have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm h)
  rw [Nat.totient_mul hc, Nat.totient_two, Nat.totient_prime hp, one_mul]

theorem primeFactors_threehundred_sixty : Nat.primeFactors 360 = {2, 3, 5} := by
  have h : (360:ℕ) = 2^3 * 3^2 * 5 := by norm_num
  rw [h, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three,
    Nat.Prime.primeFactors (by norm_num : Nat.Prime 5)]
  first | rfl | decide | simp

theorem six_dvd_cube_add_five_mul (n : ℤ) : 6 ∣ n ^ 3 + 5 * n := by
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rw [Int.dvd_iff_emod_eq_zero]
  rcases h with h | h | h | h | h | h <;> simp [h, pow_succ, Int.add_emod, Int.mul_emod]

theorem sq_ne_five_mul_add_two : ¬ ∃ x y : ℤ, x ^ 2 = 5 * y + 2 := by
  rintro ⟨x, y, h⟩
  have h1 : (x ^ 2) % 5 = 2 := by omega
  have h2 : (x ^ 2) % 5 = ((x % 5) * (x % 5)) % 5 := by
    rw [pow_two, Int.mul_emod]
  have h3 : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  rcases h3 with h3 | h3 | h3 | h3 | h3 <;> rw [h3] at h2 <;> omega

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

theorem two_mul_sum_range_succ (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem no_sq_eq_neg_one_zmod_eleven : ¬ ∃ x : ZMod 11, x ^ 2 = -1 := by
  rintro ⟨x, hx⟩
  revert x
  decide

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

theorem three_pow_twenty_mod_hundred : 3 ^ 20 % 100 = 1 := by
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

theorem prime_seven_thousand_nine_hundred_nineteen : Nat.Prime 7919 := by
  norm_num

theorem not_prime_thousand_and_one : ¬ Nat.Prime 1001 := by
  intro h
  have := h.eq_one_or_self_of_dvd 7 (by norm_num)
  omega

theorem dvd_succ_pow_sub_one (n k : ℕ) : (n : ℤ) ∣ ((n : ℤ) + 1) ^ k - 1 := by
  have h := sub_dvd_pow_sub_pow ((n:ℤ)+1) 1 k
  rw [add_sub_cancel_right, one_pow] at h
  exact h

theorem sum_divisors_thirty_six : ∑ d ∈ Nat.divisors 36, d = 91 := by
  first
    | decide
    | rfl
    | simp (config := {decide := true}) [Nat.divisors, Finset.sum_filter, Finset.sum_Ico_succ_top]

theorem zmod_seven_pow_seven (x : ZMod 7) : x ^ 7 = x := by
  revert x
  decide

end NumberTheory
