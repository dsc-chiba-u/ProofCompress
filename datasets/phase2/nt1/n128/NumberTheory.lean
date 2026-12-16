import Mathlib

namespace NumberTheory

theorem dvd_of_dvd_add_of_dvd_left (a b c : ℤ) (h : a ∣ b + c) (hb : a ∣ b) : a ∣ c := by
  exact (dvd_add_right hb).mp h

theorem int_sq_mod_four (n : ℤ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h <;> rw [pow_two, Int.mul_emod, h] <;> norm_num

theorem six_dvd_cube_sub_self (n : ℤ) : 6 ∣ n ^ 3 - n := by
  rw [Int.dvd_iff_emod_eq_zero]
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;>
    simp [h, pow_succ, Int.sub_emod, Int.mul_emod]

theorem six_dvd_three_consecutive_product (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  apply Nat.dvd_of_mod_eq_zero
  have h6 : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases h : n % 6 <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem fermat_little_int_modeq (p : ℕ) (hp : p.Prime) (a : ℤ) : a ^ p ≡ a [ZMOD p] := by
  haveI := Fact.mk hp
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  exact ZMod.pow_card _

theorem wilson_int_modeq (p : ℕ) (hp : p.Prime) : (((p - 1).factorial : ℕ) : ℤ) ≡ -1 [ZMOD p] := by
  haveI := Fact.mk hp
  have h := ZMod.wilsons_lemma (p := p)
  apply (ZMod.intCast_eq_intCast_iff _ _ p).1
  push_cast
  exact h

theorem prime_dvd_factorial_add_one_lt (n p : ℕ) (hp : p.Prime) (h : p ∣ n.factorial + 1) : n < p := by
  by_contra hlt
  have hle : p ≤ n := not_lt.mp hlt
  have h1 : p ∣ n.factorial := Nat.dvd_factorial hp.pos hle
  have h3 : p ∣ 1 := by
    first
      | exact (Nat.dvd_add_right h1).mp h
      | exact (Nat.dvd_add_iff_right h1).mpr h
      | exact (Nat.dvd_add_right_iff_of_dvd h1).mp h
      | simpa using Nat.dvd_sub h h1
      | simpa using (Nat.dvd_sub' h h1)
  have h4 := Nat.le_of_dvd one_pos h3
  have h5 := hp.one_lt
  omega

theorem prime_gt_three_mod_six (p : ℕ) (hp : p.Prime) (h : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd 2 hd with h1 | h1 <;> omega
  have h3 : ¬ 3 ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd 3 hd with h1 | h1 <;> omega
  omega

theorem int_gcd_add_sub_dvd_two (a b : ℤ) (h : Int.gcd a b = 1) : Int.gcd (a + b) (a - b) ∣ 2 := by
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
  have h3 : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ ((Int.gcd (2*a) (2*b) : ℕ) : ℤ) := by
    first
      | exact Int.dvd_gcd h1 h2
      | exact Int.dvd_coe_gcd h1 h2
  have h4 : Int.gcd (2*a) (2*b) = 2 := by
    rw [Int.gcd_mul_left, h]
    rfl
  rw [h4] at h3
  exact_mod_cast h3

theorem chinese_remainder_exists (m n a b : ℕ) (h : Nat.Coprime m n) : ∃ x : ℕ, x ≡ a [MOD m] ∧ x ≡ b [MOD n] := by
  exact ⟨(Nat.chineseRemainder h a b).1, (Nat.chineseRemainder h a b).2⟩

theorem sum_divisors_prime_pow (p k : ℕ) (hp : p.Prime) : ∑ d ∈ Nat.divisors (p ^ k), d = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

theorem nine_dvd_ten_pow_sub_one (n : ℕ) : (9 : ℤ) ∣ 10 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨10 * k + 1, by rw [pow_succ]; linarith⟩

theorem bezout_int_gcd_exists (a b : ℤ) : ∃ x y : ℤ, a * x + b * y = (Int.gcd a b : ℤ) := by
  exact ⟨Int.gcdA a b, Int.gcdB a b, (Int.gcd_eq_gcd_ab a b).symm⟩

theorem fermat_pow_sub_one_modeq (p : ℕ) (hp : p.Prime) (a : ℤ) (h : ¬ (p : ℤ) ∣ a) : a ^ (p - 1) ≡ 1 [ZMOD p] := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hc : IsCoprime a (p : ℤ) := by
    first
    | exact (hp'.irreducible.coprime_iff_not_dvd.mpr h).symm
    | exact ((Irreducible.coprime_iff_not_dvd hp'.irreducible).mpr h).symm
    | exact (Prime.coprime_iff_not_dvd hp' |>.mpr h).symm
  exact Int.ModEq.pow_card_sub_one_eq_one hp hc

theorem minFac_sq_le_of_not_prime (n : ℕ) (h1 : 1 < n) (h : ¬ n.Prime) : n.minFac ^ 2 ≤ n := by
  exact Nat.minFac_sq_le_self (by omega) h

theorem coprime_self_sq_add_one (n : ℕ) : Nat.Coprime n (n ^ 2 + 1) := by
  show Nat.gcd n (n^2+1) = 1
  have h1 : Nat.gcd n (n^2+1) ∣ n := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd n (n^2+1) ∣ n^2+1 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd n (n^2+1) ∣ n^2 := Dvd.dvd.pow h1 (by norm_num)
  have h4 : Nat.gcd n (n^2+1) ∣ 1 := (Nat.dvd_add_right h3).mp h2
  exact Nat.dvd_one.mp h4

theorem nat_modeq_nine_digit_sum (n : ℕ) : n ≡ (Nat.digits 10 n).sum [MOD 9] := by
  first
    | exact Nat.modEq_nine_digits_sum n
    | exact Nat.modEq_digits_sum 9 10 (by norm_num) n

theorem three_dvd_one_of_three_consecutive (n : ℕ) : 3 ∣ n ∨ 3 ∣ n + 1 ∨ 3 ∣ n + 2 := by
  omega

theorem prime_of_mersenne_prime (n : ℕ) (h : Nat.Prime (2 ^ n - 1)) : Nat.Prime n := by
  have hn : n ≠ 1 := by
    rintro rfl
    norm_num at h
  first
    | exact (Nat.prime_of_pow_sub_one_prime hn h).2
    | exact (Nat.prime_of_pow_sub_one_prime h hn).2

theorem sophie_germain_not_prime (n : ℕ) (h : 1 < n) : ¬ Nat.Prime (n ^ 4 + 4) := by
  intro hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h2 : (m + 1) ^ 4 + 4 = (m ^ 2 + 1) * (m ^ 2 + 4 * m + 5) := by ring
  rw [h2] at hp
  rw [Nat.prime_mul_iff] at hp
  have hm : 1 ≤ m := by omega
  rcases hp with ⟨_, h2⟩ | ⟨_, h1⟩
  · nlinarith
  · nlinarith

theorem pythagorean_triple_five_dvd_mul (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : 5 ∣ a * b * c := by
  apply Int.dvd_of_emod_eq_zero
  have h5 : (a^2+b^2) % 5 = c^2 % 5 := by rw [h]
  have ha : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
  have hb : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
  have hc : c % 5 = 0 ∨ c % 5 = 1 ∨ c % 5 = 2 ∨ c % 5 = 3 ∨ c % 5 = 4 := by omega
  rcases ha with ha|ha|ha|ha|ha <;> rcases hb with hb|hb|hb|hb|hb <;> rcases hc with hc|hc|hc|hc|hc <;> simp [pow_two, Int.add_emod, Int.mul_emod, ha, hb, hc] at h5 ⊢

theorem sum_divisors_twenty_eight : ∑ d ∈ Nat.divisors 28, d = 56 := by
  decide

theorem totient_two_mul_of_odd (n : ℕ) (h : Odd n) : Nat.totient (2 * n) = Nat.totient n := by
  have h2 : Nat.Coprime 2 n := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro hd
    have := Nat.odd_iff.mp h
    omega
  rw [Nat.totient_mul h2, Nat.totient_two, one_mul]

theorem two_pow_mod_three_cases (n : ℕ) : 2 ^ n % 3 = 1 ∨ 2 ^ n % 3 = 2 := by
  induction n with
  | zero => left; norm_num
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h
    · rw [h]; norm_num
    · rw [h]; norm_num

theorem three_dvd_four_pow_sub_one (n : ℕ) : 3 ∣ 4 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : 4 ^ (k + 1) = 4 ^ k * 4 := pow_succ _ _
    have hpos : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
    rw [h1]
    generalize 4 ^ k = m at *
    omega

theorem six_forty_one_dvd_fermat_five : 641 ∣ 2 ^ 32 + 1 := by
  norm_num

theorem odd_sq_add_self_add_one (n : ℕ) : Odd (n ^ 2 + n + 1) := by
  rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨m, hm⟩
  · exact ⟨2 * r ^ 2 + r, by subst hr; ring⟩
  · exact ⟨2 * m ^ 2 + 3 * m + 1, by subst hm; ring⟩

theorem bezout_nat_coprime (a b : ℕ) (h : Nat.Coprime a b) : ∃ x y : ℤ, (a : ℤ) * x + (b : ℤ) * y = 1 := by
  refine ⟨Nat.gcdA a b, Nat.gcdB a b, ?_⟩
  have h1 := Nat.gcd_eq_gcd_ab a b
  have h2 : Nat.gcd a b = 1 := h
  rw [h2] at h1
  simpa using h1.symm

theorem three_dvd_prime_sq_add_two (p : ℕ) (hp : p.Prime) (h : 3 < p) : 3 ∣ p ^ 2 + 2 := by
  have h1 : p % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.Prime.eq_one_or_self_of_dvd hp 3 hd) with h2 | h2 <;> omega
  have h0 : p % 3 = 1 ∨ p % 3 = 2 := by omega
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, Nat.pow_mod]
  rcases h0 with h0 | h0 <;> norm_num [h0]

theorem nat_pow_prime_modeq_self (p a : ℕ) (hp : p.Prime) : a ^ p ≡ a [MOD p] := by
  haveI := Fact.mk hp
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  exact ZMod.pow_card _

theorem crt_exists_lt_mul (m n a b : ℕ) (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) : ∃ x : ℕ, x < m * n ∧ x ≡ a [MOD m] ∧ x ≡ b [MOD n] := by
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder h a b
  refine ⟨k % (m * n), Nat.mod_lt _ (Nat.mul_pos hm hn), ?_, ?_⟩
  · have h1 : k % (m * n) ≡ k [MOD m * n] := Nat.mod_modEq k (m * n)
    exact (Nat.ModEq.of_mul_right n h1).trans hk1
  · have h1 : k % (m * n) ≡ k [MOD m * n] := Nat.mod_modEq k (m * n)
    exact (Nat.ModEq.of_mul_left m h1).trans hk2

theorem lcm_two_of_odd (n : ℕ) (h : Odd n) : Nat.lcm 2 n = 2 * n := by
  have h' : n % 2 = 1 := Nat.odd_iff.mp h
  have hc : Nat.Coprime 2 n := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    omega
  exact Nat.Coprime.lcm_eq_mul hc

theorem gcd_succ_sq_add_one_dvd_two (n : ℕ) : Nat.gcd (n + 1) (n ^ 2 + 1) ∣ 2 := by
  have h1 : Nat.gcd (n + 1) (n ^ 2 + 1) ∣ n + 1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (n + 1) (n ^ 2 + 1) ∣ n ^ 2 + 1 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (n + 1) (n ^ 2 + 1) ∣ (n + 1) * (n + 1) := Dvd.dvd.mul_right h1 _
  have e : (n + 1) * (n + 1) = (n ^ 2 + 1) + 2 * n := by ring
  rw [e] at h3
  have h4 : Nat.gcd (n + 1) (n ^ 2 + 1) ∣ 2 * n := (Nat.dvd_add_right h2).mp h3
  have h5 : Nat.gcd (n + 1) (n ^ 2 + 1) ∣ 2 * (n + 1) := Dvd.dvd.mul_left h1 _
  have e2 : 2 * (n + 1) = 2 * n + 2 := by ring
  rw [e2] at h5
  exact (Nat.dvd_add_right h4).mp h5

theorem card_divisors_twelve : (Nat.divisors 12).card = 6 := by
  first
  | decide
  | rfl
  | simp (config := {decide := true}) [Nat.divisors]

theorem prime_triple_p_add_two_add_four (p : ℕ) (hp : p.Prime) (h2 : (p + 2).Prime) (h4 : (p + 4).Prime) : p = 3 := by
  have h : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h with h | h | h
  · have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    omega
  · have hd : 3 ∣ p + 2 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h2).mp hd
    have hp1 : p = 1 := by omega
    subst hp1
    exact absurd hp (by norm_num)
  · have hd : 3 ∣ p + 4 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h4).mp hd
    omega

theorem prime_sq_add_two_prime_eq_three (p : ℕ) (hp : p.Prime) (h : (p ^ 2 + 2).Prime) : p = 3 := by
  by_contra hne
  have h3 : ¬ 3 ∣ p := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    exact hne this.symm
  have hmod : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hsq : p ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod]
    rcases hmod with h1 | h1 <;> simp [h1]
  have hdiv : 3 ∣ p ^ 2 + 2 := by omega
  have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h).mp hdiv
  have h2 := hp.two_le
  nlinarith

theorem sum_divisors_mul_of_coprime (m n : ℕ) (h : Nat.Coprime m n) : ∑ d ∈ (m * n).divisors, d = (∑ d ∈ m.divisors, d) * (∑ d ∈ n.divisors, d) := by
  have := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_one_apply] using this

theorem card_divisors_mul_of_coprime (m n : ℕ) (h : Nat.Coprime m n) : (m * n).divisors.card = m.divisors.card * n.divisors.card := by
  first
  | exact Nat.Coprime.card_divisors_mul h
  | have := (ArithmeticFunction.isMultiplicative_sigma (k := 0)).map_mul_of_coprime h
    simpa [ArithmeticFunction.sigma_zero_apply] using this

theorem odd_prime_mod_four_cases (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p % 4 = 1 ∨ p % 4 = 3 := by
  rcases hp.eq_two_or_odd with h2 | h2
  · exact absurd h2 h
  · omega

theorem eight_dvd_odd_sq_sub_one_nat (n : ℕ) (h : Odd n) : 8 ∣ n ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := h
  have h1 : (2*k+1)^2 = 4*(k*(k+1)) + 1 := by ring
  rw [h1, Nat.add_sub_cancel]
  obtain ⟨r, hr⟩ := Nat.even_mul_succ_self k
  rw [hr]
  exact ⟨r, by ring⟩

theorem nat_modeq_three_digit_sum (n : ℕ) : n ≡ (Nat.digits 10 n).sum [MOD 3] := by
  first
    | exact Nat.modEq_three_digits_sum n
    | exact Nat.modEq_digits_sum 3 10 (by norm_num) n

theorem gcd_two_pow_sub_one_eq (a b : ℕ) : Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ (Nat.gcd a b) - 1 := by
  have key : ∀ x k : ℕ, x ∣ (x+1)^k - 1 := by
    intro x k
    induction k with
    | zero => simp
    | succ k ih =>
      have hp : 1 ≤ (x+1)^k := Nat.one_le_pow _ _ (Nat.succ_pos _)
      obtain ⟨c, hc⟩ := ih
      have hk : (x+1)^k = x*c+1 := by omega
      refine ⟨c*(x+1)+1, ?_⟩
      rw [pow_succ, hk]
      apply Nat.sub_eq_of_eq_add
      ring
  induction a, b using Nat.gcd.induction with
  | H0 n => simp
  | H1 m n hm ih =>
    rw [Nat.gcd_rec m n, ← ih]
    have h1 : 2^m - 1 ∣ 2^(m*(n/m)) - 1 := by
      rw [pow_mul]
      have e : 2^m - 1 + 1 = 2^m := Nat.sub_add_cancel Nat.one_le_two_pow
      have := key (2^m - 1) (n/m)
      rw [e] at this
      exact this
    have hsplit : 2^n = 2^(n%m) * 2^(m*(n/m)) := by
      rw [← pow_add, add_comm, Nat.div_add_mod]
    have h2 : 2^n - 1 = 2^(n%m) * (2^(m*(n/m)) - 1) + (2^(n%m) - 1) := by
      rw [hsplit]
      have hx : 1 ≤ 2^(n%m) := Nat.one_le_two_pow
      have hy : 1 ≤ 2^(m*(n/m)) := Nat.one_le_two_pow
      generalize 2^(n%m) = x at hx ⊢
      generalize 2^(m*(n/m)) = y at hy ⊢
      obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
      obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      apply Nat.sub_eq_of_eq_add
      ring
    rw [h2]
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd
      · have hg1 : Nat.gcd (2^m - 1) (2^(n%m) * (2^(m*(n/m)) - 1) + (2^(n%m) - 1)) ∣ 2^(n%m) * (2^(m*(n/m)) - 1) :=
          dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_left _ _) h1) _
        exact (Nat.dvd_add_right hg1).mp (Nat.gcd_dvd_right _ _)
      · exact Nat.gcd_dvd_left _ _
    · apply Nat.dvd_gcd
      · exact Nat.gcd_dvd_right _ _
      · exact dvd_add (dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_right _ _) h1) _) (Nat.gcd_dvd_left _ _)

theorem fermat_numbers_coprime (m n : ℕ) (h : m ≠ n) : Nat.Coprime (2 ^ (2 ^ m) + 1) (2 ^ (2 ^ n) + 1) := by
  first
    | exact Nat.coprime_fermatNumber_fermatNumber h
    | exact Nat.coprime_fermatNumber_fermatNumber h.symm
    | exact (Nat.coprime_fermatNumber_fermatNumber h).symm
    | exact (Nat.coprime_fermatNumber_fermatNumber h.symm).symm

theorem pow_sub_one_dvd_pow_sub_one_of_dvd (a m n : ℕ) (h : m ∣ n) : a ^ m - 1 ∣ a ^ n - 1 := by
  obtain ⟨k, rfl⟩ := h
  have key : ∀ x k : ℕ, x - 1 ∣ x ^ k - 1 := by
    intro x k
    induction k with
    | zero => simp
    | succ k ih =>
      rcases Nat.eq_zero_or_pos x with h0 | hpos
      · subst h0
        simp
      · obtain ⟨z, hz⟩ : ∃ z, x ^ k = z + 1 :=
          ⟨x ^ k - 1, by have := Nat.one_le_pow k x hpos; omega⟩
        rw [hz] at ih
        have ih' : x - 1 ∣ z := by simpa using ih
        have e : x ^ (k + 1) - 1 = x * z + (x - 1) := by
          rw [pow_succ, hz]
          have h3 : (z + 1) * x = x * z + x := by ring
          rw [h3]
          generalize x * z = w
          omega
        rw [e]
        exact dvd_add (Dvd.dvd.mul_left ih' x) dvd_rfl
  rw [pow_mul]
  exact key (a ^ m) k

theorem prime_dvd_sum_range_of_ne_two (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p ∣ ∑ i ∈ Finset.range p, i := by
  have h1 : (∑ i ∈ Finset.range p, i) * 2 = p * (p - 1) := Finset.sum_range_id_mul_two p
  have h2 : p ∣ (∑ i ∈ Finset.range p, i) * 2 := by
    rw [h1]
    exact Dvd.intro _ rfl
  rcases (Nat.Prime.dvd_mul hp).mp h2 with h3 | h3
  · exact h3
  · exfalso
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h3
    have hge : 2 ≤ p := hp.two_le
    exact h (by omega)

theorem exists_prime_dvd_factorial_add_one_gt (n : ℕ) : ∃ p : ℕ, p.Prime ∧ p ∣ n.factorial + 1 ∧ n < p := by
  have hne : n.factorial + 1 ≠ 1 := by
    have := Nat.factorial_pos n
    omega
  have hp := Nat.minFac_prime hne
  refine ⟨(n.factorial + 1).minFac, hp, Nat.minFac_dvd _, ?_⟩
  by_contra hle
  push_neg at hle
  have h1 : (n.factorial + 1).minFac ∣ n.factorial :=
    Nat.dvd_factorial hp.pos hle
  have h2 : (n.factorial + 1).minFac ∣ n.factorial + 1 := Nat.minFac_dvd _
  have h3 : (n.factorial + 1).minFac ∣ 1 := (Nat.dvd_add_right h1).mp h2
  exact hp.ne_one (Nat.dvd_one.mp h3)

theorem totient_mul_distinct_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) : Nat.totient (p * q) = (p - 1) * (q - 1) := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr h), Nat.totient_prime hp, Nat.totient_prime hq]

theorem totient_prime_sq (p : ℕ) (hp : p.Prime) : Nat.totient (p ^ 2) = p * (p - 1) := by
  have h : Nat.totient (p ^ 2) = p ^ 1 * (p - 1) := Nat.totient_prime_pow_succ hp 1
  rw [h, pow_one]

theorem sum_divisors_thirty_six : ∑ d ∈ Nat.divisors 36, d = 91 := by
  first
    | rfl
    | decide
    | (simp [Nat.divisors]; decide)

theorem seven_dvd_sq_add_sq_imp (x y : ℤ) (h : 7 ∣ x ^ 2 + y ^ 2) : 7 ∣ x ∧ 7 ∣ y := by
  have h' : (x ^ 2 + y ^ 2) % 7 = 0 := Int.emod_eq_zero_of_dvd h
  have hx : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
  have hy : y % 7 = 0 ∨ y % 7 = 1 ∨ y % 7 = 2 ∨ y % 7 = 3 ∨ y % 7 = 4 ∨ y % 7 = 5 ∨ y % 7 = 6 := by omega
  rw [Int.add_emod, pow_two, pow_two, Int.mul_emod x x, Int.mul_emod y y] at h'
  rcases hx with hx | hx | hx | hx | hx | hx | hx <;>
  rcases hy with hy | hy | hy | hy | hy | hy | hy <;>
  simp [hx, hy] at h' <;> omega

theorem int_cube_sum_mod_nine_ne (x y z : ℤ) : (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 4 ∧ (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 5 := by
  have h : ∀ a : ℤ, a^3 % 9 = 0 ∨ a^3 % 9 = 1 ∨ a^3 % 9 = 8 := by
    intro a
    have h0 : 0 ≤ a % 9 := Int.emod_nonneg _ (by norm_num)
    have h1 : a % 9 < 9 := Int.emod_lt_of_pos _ (by norm_num)
    have e : a^3 % 9 = ((a % 9)^3) % 9 := by
      simp [pow_succ, Int.mul_emod]
    rw [e]
    generalize a % 9 = r at h0 h1
    interval_cases r <;> simp
  have hx := h x
  have hy := h y
  have hz := h z
  generalize x^3 = a at *
  generalize y^3 = b at *
  generalize z^3 = c at *
  omega

theorem int_cube_mod_seven (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  have h3 : (n % 7) ^ 3 % 7 = n ^ 3 % 7 := ((Int.mod_modEq n 7).pow 3)
  rw [← h3]
  have h : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rcases h with h | h | h | h | h | h | h <;> rw [h] <;> norm_num

theorem int_fourth_pow_mod_five_of_not_dvd (n : ℤ) (h : ¬ 5 ∣ n) : n ^ 4 % 5 = 1 := by
  have h0 : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h0 with hr | hr | hr | hr <;>
    simp [pow_succ, Int.mul_emod, hr]

theorem coprime_two_mul_add_one_self (n : ℕ) : Nat.Coprime (2 * n + 1) n := by
  show Nat.gcd (2*n+1) n = 1
  have h1 : Nat.gcd (2*n+1) n ∣ 2*n+1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (2*n+1) n ∣ 2*n := Dvd.dvd.mul_left (Nat.gcd_dvd_right _ _) 2
  have h3 : Nat.gcd (2*n+1) n ∣ 1 := (Nat.dvd_add_right h2).mp h1
  exact Nat.dvd_one.mp h3

theorem int_gcd_self_succ (n : ℤ) : Int.gcd n (n + 1) = 1 := by
  rw [← Int.isCoprime_iff_gcd_eq_one]
  exact ⟨-1, 1, by ring⟩

theorem lcm_self_add_two_of_odd (n : ℕ) (h : Odd n) : Nat.lcm n (n + 2) = n * (n + 2) := by
  have hg : Nat.gcd n (n+2) = 1 := by
    have a := Nat.gcd_dvd_left n (n+2)
    have b := Nat.gcd_dvd_right n (n+2)
    have h1 : Nat.gcd n (n+2) ∣ 2 := (Nat.dvd_add_right a).mp b
    rcases (Nat.dvd_prime Nat.prime_two).mp h1 with hg | hg
    · exact hg
    · rw [hg] at a
      obtain ⟨k, hk⟩ := h
      omega
  exact Nat.Coprime.lcm_eq_mul hg

theorem repunit_sum_modeq_nine (n : ℕ) : ∑ i ∈ Finset.range n, 10 ^ i ≡ n [MOD 9] := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h : 10 ^ k ≡ 1 [MOD 9] := by
      have := Nat.ModEq.pow k (show 10 ≡ 1 [MOD 9] from by decide)
      simpa using this
    exact Nat.ModEq.add ih h

theorem exists_inverse_modeq_iff_int_gcd_eq_one (a n : ℤ) : (∃ x : ℤ, a * x ≡ 1 [ZMOD n]) ↔ Int.gcd a n = 1 := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hx
    have h1 : (Int.gcd a n : ℤ) ∣ a := by
      first
        | exact Int.gcd_dvd_left
        | exact Int.gcd_dvd_left _ _
    have h2 : (Int.gcd a n : ℤ) ∣ n := by
      first
        | exact Int.gcd_dvd_right
        | exact Int.gcd_dvd_right _ _
    have h3 : (Int.gcd a n : ℤ) ∣ 1 := by
      have : (1:ℤ) = a * x + n * k := by linarith
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
    have h4 : (Int.gcd a n : ℤ) ∣ ((1:ℕ):ℤ) := by simpa using h3
    have h5 := Int.natCast_dvd_natCast.mp h4
    exact Nat.dvd_one.mp h5
  · intro h
    refine ⟨Int.gcdA a n, ?_⟩
    have hb := Int.gcd_eq_gcd_ab a n
    rw [h] at hb
    apply Int.modEq_iff_dvd.mpr
    exact ⟨Int.gcdB a n, by push_cast at hb; linarith⟩

theorem coprime_mul_eq_pow_left_pow (a b c k : ℕ) (h : Nat.Coprime a b) (hab : a * b = c ^ k) : ∃ d : ℕ, a = d ^ k := by
  have hu : IsUnit (gcd a b) := by
    rw [Nat.isUnit_iff]
    first
      | exact h
      | simpa using h
  exact exists_eq_pow_of_mul_eq_pow hu hab

theorem prime_pow_eq_prime_pow_imp (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (ha : 0 < a) (h : p ^ a = q ^ b) : p = q ∧ a = b := by
  have h1 : p ∣ q ^ b := by
    rw [← h]
    exact dvd_pow_self p ha.ne'
  have h2 : p ∣ q := hp.dvd_of_dvd_pow h1
  have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp h2
  subst hpq
  refine ⟨rfl, ?_⟩
  exact Nat.pow_right_injective hp.two_le h

theorem add_dvd_odd_pow_add_pow (a b : ℤ) (n : ℕ) : a + b ∣ a ^ (2 * n + 1) + b ^ (2 * n + 1) := by
  exact Odd.add_dvd_pow_add_pow a b (odd_two_mul_add_one n)

theorem wilson_converse_int_modeq (n : ℕ) (h : 2 ≤ n) (hw : (((n - 1).factorial : ℕ) : ℤ) ≡ -1 [ZMOD n]) : Nat.Prime n := by
  refine (Nat.prime_iff_fac_equiv_neg_one (by omega)).2 ?_
  have := (ZMod.intCast_eq_intCast_iff _ _ n).2 hw
  simpa using this

theorem int_gcd_add_mul_self_right (a b k : ℤ) : Int.gcd a (b + k * a) = Int.gcd a b := by
  first
    | exact Int.gcd_add_mul_right_right a b k
    | exact Int.gcd_add_mul_self a b k
    | simp

theorem sum_totient_divisors (n : ℕ) : ∑ d ∈ n.divisors, Nat.totient d = n := by
  simpa using Nat.sum_totient n

theorem totient_even_of_two_lt (n : ℕ) (h : 2 < n) : Even (Nat.totient n) := by
  exact Nat.totient_even h

theorem gcd_mul_dvd_mul_gcd_nat (a b c : ℕ) : Nat.gcd a (b * c) ∣ Nat.gcd a b * Nat.gcd a c := by
  first
  | exact Nat.gcd_mul_dvd_mul_gcd a b c
  | exact gcd_mul_dvd_mul_gcd a b c

theorem int_modeq_cancel_of_gcd_one (a b c m : ℤ) (hc : Int.gcd c m = 1) (h : c * a ≡ c * b [ZMOD m]) : a ≡ b [ZMOD m] := by
  have h1 : m ∣ c * b - c * a := (Int.modEq_iff_dvd.mp h)
  have hcop : IsCoprime m c := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact hc
  have h2 : m ∣ (b - a) * c := by
    have : (b - a) * c = c * b - c * a := by ring
    rw [this]; exact h1
  have h3 : m ∣ b - a := by
    first
      | exact hcop.dvd_of_dvd_mul_right h2
      | exact hcop.dvd_of_dvd_mul_left (by rw [mul_comm]; exact h2)
      | exact hcop.dvd_of_dvd_mul_left h2
  exact Int.modEq_iff_dvd.mpr h3

theorem prime_sq_mod_twelve (p : ℕ) (hp : p.Prime) (h : 3 < p) : p ^ 2 % 12 = 1 := by
  have h2 : p % 2 ≠ 0 := by
    intro h0
    have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
  have h3 : p % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  have : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  rw [Nat.pow_mod]
  rcases this with h | h | h | h <;> simp [h]

theorem two_pow_mod_seven_cases (n : ℕ) : 2 ^ n % 7 = 1 ∨ 2 ^ n % 7 = 2 ∨ 2 ^ n % 7 = 4 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    generalize 2 ^ n = x at *
    omega

theorem prime_one_mod_four_sum_two_squares (p : ℕ) (hp : p.Prime) (h : p % 4 = 1) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := by
  haveI : Fact p.Prime := ⟨hp⟩
  exact Nat.Prime.sq_add_sq (by omega)

theorem lagrange_four_squares_nat (n : ℕ) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n := by
  exact Nat.sum_four_squares n

theorem totient_lt_self_of_one_lt (n : ℕ) (h : 1 < n) : Nat.totient n < n := by
  exact Nat.totient_lt n h

theorem nine_dvd_iff_nine_dvd_digit_sum (n : ℕ) : 9 ∣ n ↔ 9 ∣ (Nat.digits 10 n).sum := by
  first
  | exact Nat.nine_dvd_iff n
  | exact (Nat.nine_dvd_iff n)
  | exact (by
      have h := Nat.modEq_nine_digits_sum n
      constructor
      · intro h1
        exact (Nat.modEq_zero_iff_dvd).1 (h.symm.trans ((Nat.modEq_zero_iff_dvd).2 h1))
      · intro h1
        exact (Nat.modEq_zero_iff_dvd).1 (h.trans ((Nat.modEq_zero_iff_dvd).2 h1)))

theorem totient_dvd_totient_of_dvd (m n : ℕ) (h : m ∣ n) : Nat.totient m ∣ Nat.totient n := by
  exact Nat.totient_dvd_of_dvd h

theorem modeq_gcd_eq_nat (a b m : ℕ) (h : a ≡ b [MOD m]) : Nat.gcd a m = Nat.gcd b m := by
  have h' : a % m = b % m := h
  rw [Nat.gcd_comm a m, Nat.gcd_comm b m, Nat.gcd_rec m a, Nat.gcd_rec m b, h']

theorem six_dvd_cube_add_five_mul (n : ℤ) : 6 ∣ n ^ 3 + 5 * n := by
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rw [Int.dvd_iff_emod_eq_zero]
  rcases h with h | h | h | h | h | h <;> simp [pow_succ, Int.add_emod, Int.mul_emod, h]

theorem int_sq_sub_sq_ne_four_mul_add_two (x y k : ℤ) : x ^ 2 - y ^ 2 ≠ 4 * k + 2 := by
  intro h
  have sq : ∀ z : ℤ, z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := by
    intro z
    have : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
    rcases this with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]
  have hx := sq x
  have hy := sq y
  omega

theorem three_dvd_two_pow_add_one_of_odd (n : ℕ) (h : Odd n) : 3 ∣ 2 ^ n + 1 := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h2 : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by ring
    rw [h2]
    generalize 2 ^ (2 * k + 1) = m at ih ⊢
    omega

theorem exists_two_pow_mul_odd (n : ℕ) (h : n ≠ 0) : ∃ k m : ℕ, Odd m ∧ n = 2 ^ k * m := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨j, hj⟩ := he
      have hj0 : j ≠ 0 := by omega
      have hlt : j < n := by omega
      obtain ⟨k, m, hm, hk⟩ := ih j hlt hj0
      refine ⟨k + 1, m, hm, ?_⟩
      rw [hj, hk, pow_succ]
      ring
    · exact ⟨0, n, ho, by simp⟩

theorem prime_of_no_divisor_le_sqrt (n : ℕ) (h2 : 2 ≤ n) (h : ∀ m : ℕ, 2 ≤ m → m * m ≤ n → ¬ m ∣ n) : n.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨h2, fun m hm hms => h m hm ?_⟩
  exact le_trans (Nat.mul_le_mul hms hms) (Nat.sqrt_le n)

theorem prime_dvd_choose_of_lt (p k : ℕ) (hp : p.Prime) (hk0 : k ≠ 0) (hkp : k < p) : p ∣ Nat.choose p k := by
  first
  | exact hp.dvd_choose_self hk0 hkp
  | exact Nat.Prime.dvd_choose_self hk0 hkp
  | (
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h := Nat.succ_mul_choose_eq q j
    have hd : (q + 1) ∣ Nat.choose (q + 1) (j + 1) * (j + 1) := by
      refine ⟨Nat.choose q j, ?_⟩
      simpa [Nat.succ_eq_add_one] using h.symm
    rcases (Nat.Prime.dvd_mul hp).mp hd with h1 | h1
    · exact h1
    · exfalso
      have := Nat.le_of_dvd (by omega) h1
      omega)

theorem perfect_iff_sum_divisors_eq_two_mul_nat (n : ℕ) (h : 0 < n) : Nat.Perfect n ↔ ∑ d ∈ Nat.divisors n, d = 2 * n := by
  exact Nat.perfect_iff_sum_divisors_eq_two_mul h

theorem three_dvd_of_three_dvd_sq (n : ℤ) (h : (3 : ℤ) ∣ n ^ 2) : (3 : ℤ) ∣ n := by
  have hp : Prime (3 : ℤ) := by
    exact_mod_cast Nat.prime_iff_prime_int.mp Nat.prime_three
  exact hp.dvd_of_dvd_pow h

theorem coprime_mul_iff_left_nat (a b c : ℕ) : Nat.Coprime (a * b) c ↔ Nat.Coprime a c ∧ Nat.Coprime b c := by
  exact Nat.coprime_mul_iff_left

theorem dvd_two_pow_iff_exists_pow (d k : ℕ) : d ∣ 2 ^ k ↔ ∃ i : ℕ, i ≤ k ∧ d = 2 ^ i := by
  exact Nat.dvd_prime_pow Nat.prime_two

theorem int_sq_ne_five_mul_sq_add_two (x y : ℤ) : x ^ 2 ≠ 5 * y ^ 2 + 2 := by
  intro h
  have h1 : x^2 % 5 = 2 := by omega
  have h2 : x^2 % 5 = (x%5)*(x%5) % 5 := by rw [pow_two, Int.mul_emod]
  have h3 : x%5=0 ∨ x%5=1 ∨ x%5=2 ∨ x%5=3 ∨ x%5=4 := by omega
  rcases h3 with h3|h3|h3|h3|h3 <;> rw [h3] at h2 <;> omega

theorem five_dvd_five_consecutive_product (n : ℤ) : 5 ∣ n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
  have h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h with h | h | h | h | h
  · have h0 : (5:ℤ) ∣ n := by omega
    exact (((h0.mul_right _).mul_right _).mul_right _).mul_right _
  · have h0 : (5:ℤ) ∣ n + 4 := by omega
    exact h0.mul_left _
  · have h0 : (5:ℤ) ∣ n + 3 := by omega
    exact (h0.mul_left _).mul_right _
  · have h0 : (5:ℤ) ∣ n + 2 := by omega
    exact ((h0.mul_left _).mul_right _).mul_right _
  · have h0 : (5:ℤ) ∣ n + 1 := by omega
    exact (((h0.mul_left _).mul_right _).mul_right _).mul_right _

theorem int_pow_six_mod_seven_of_not_dvd (n : ℤ) (h : ¬ (7 : ℤ) ∣ n) : n ^ 6 % 7 = 1 := by
  have h1 : n ^ 6 % 7 = (n % 7) ^ 6 % 7 := by
    have := ((Int.mod_modEq n 7).symm.pow 6)
    exact this
  have h0 : n % 7 ≠ 0 := by
    intro h'
    exact h (Int.dvd_of_emod_eq_zero h')
  have h2 : 0 ≤ n % 7 := Int.emod_nonneg n (by norm_num)
  have h3 : n % 7 < 7 := Int.emod_lt_of_pos n (by norm_num)
  rw [h1]
  generalize n % 7 = r at *
  interval_cases r <;> simp_all

theorem seven_dvd_ten_mul_add_iff (a b : ℤ) : (7 : ℤ) ∣ 10 * a + b ↔ (7 : ℤ) ∣ a - 2 * b := by
  omega

theorem eleven_dvd_ten_mul_add_iff (a b : ℤ) : (11 : ℤ) ∣ 10 * a + b ↔ (11 : ℤ) ∣ a - b := by
  constructor
  · intro h
    have h2 : (11:ℤ) ∣ 11 * a - (10 * a + b) := dvd_sub (dvd_mul_right 11 a) h
    have h3 : 11 * a - (10 * a + b) = a - b := by ring
    rw [h3] at h2
    exact h2
  · intro h
    have h2 : (11:ℤ) ∣ 11 * a - (a - b) := dvd_sub (dvd_mul_right 11 a) h
    have h3 : 11 * a - (a - b) = 10 * a + b := by ring
    rw [h3] at h2
    exact h2

theorem int_modeq_inverse_unique (m a x y : ℤ) (hx : a * x ≡ 1 [ZMOD m]) (hy : a * y ≡ 1 [ZMOD m]) : x ≡ y [ZMOD m] := by
  have h1 : x * 1 ≡ x * (a * y) [ZMOD m] := (hy.symm).mul_left x
  have h2 : (a * x) * y ≡ 1 * y [ZMOD m] := hx.mul_right y
  have e1 : x * 1 = x := by ring
  have e2 : x * (a * y) = (a * x) * y := by ring
  have e3 : 1 * y = y := by ring
  rw [e1, e2] at h1
  rw [e3] at h2
  exact h1.trans h2

theorem totient_two_pow (k : ℕ) (hk : 0 < k) : Nat.totient (2 ^ k) = 2 ^ (k - 1) := by
  rw [Nat.totient_prime_pow Nat.prime_two hk]
  simp

theorem not_squarefree_prime_sq (p : ℕ) (hp : p.Prime) : ¬ Squarefree (p ^ 2) := by
  intro h
  have h1 : IsUnit p := h p (by rw [pow_two])
  exact hp.ne_one (Nat.isUnit_iff.mp h1)

theorem totient_hundred : Nat.totient 100 = 40 := by
  have h4 : Nat.totient (2^2) = 2^(2-1)*(2-1) :=
    Nat.totient_prime_pow Nat.prime_two (by norm_num)
  have h25 : Nat.totient (5^2) = 5^(2-1)*(5-1) :=
    Nat.totient_prime_pow (by norm_num) (by norm_num)
  have hc : Nat.Coprime (2^2) (5^2) := by norm_num
  calc Nat.totient 100 = Nat.totient (2^2 * 5^2) := by norm_num
    _ = Nat.totient (2^2) * Nat.totient (5^2) := Nat.totient_mul hc
    _ = 40 := by
      first
        | (rw [h4, h25]; done)
        | (rw [h4, h25]; norm_num)

theorem lcm_twelve_eighteen : Nat.lcm 12 18 = 36 := by
  decide

theorem carmichael_561_fermat_two : ¬ Nat.Prime 561 ∧ 2 ^ 560 ≡ 1 [MOD 561] := by
  constructor
  · first | norm_num | decide
  · unfold Nat.ModEq
    first
      | (have h : (2:ℕ)^560 = (2^10)^56 := by rw [← pow_mul]
         rw [h, Nat.pow_mod]
         norm_num)
      | decide +kernel

theorem primeFactors_threehundred_sixty : Nat.primeFactors 360 = {2, 3, 5} := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hd, _⟩
    have h : p ∣ 2^3*3^2*5 := by
      norm_num
      exact hd
    rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
      · have := hp.dvd_of_dvd_pow h
        left
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this
      · have := hp.dvd_of_dvd_pow h
        right; left
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 this
    · right; right
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 h
  · rintro (rfl|rfl|rfl) <;> norm_num

theorem five_pow_modeq_one_four (n : ℕ) : 5 ^ n ≡ 1 [MOD 4] := by
  have h : 5 ≡ 1 [MOD 4] := by decide
  have := h.pow n
  rwa [one_pow] at this

theorem two_pow_succ_mod_ten_cases (n : ℕ) : 2 ^ (n + 1) % 10 = 2 ∨ 2 ^ (n + 1) % 10 = 4 ∨ 2 ^ (n + 1) % 10 = 6 ∨ 2 ^ (n + 1) % 10 = 8 := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) * 2 := pow_succ 2 (k + 1)
    rw [h]
    generalize 2 ^ (k + 1) = x at ih ⊢
    omega

theorem not_three_dvd_two_pow (n : ℕ) : ¬ 3 ∣ 2 ^ n := by
  intro h
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h
  omega

theorem forty_two_dvd_pow_seven_sub_self (n : ℤ) : 42 ∣ n ^ 7 - n := by
  have h : ∀ x : ZMod 42, x ^ 7 - x = 0 := by decide
  have h2 := h (n : ZMod 42)
  have h3 : ((n ^ 7 - n : ℤ) : ZMod 42) = 0 := by
    push_cast
    exact h2
  have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 7 - n) 42).mp h3
  exact_mod_cast h4

theorem sophie_germain_identity (a b : ℤ) : a ^ 4 + 4 * b ^ 4 = (a ^ 2 + 2 * a * b + 2 * b ^ 2) * (a ^ 2 - 2 * a * b + 2 * b ^ 2) := by
  ring

theorem perfect_twenty_eight : Nat.Perfect 28 := by
  refine ⟨?_, by norm_num⟩
  first
    | decide
    | rfl
    | (simp [Nat.properDivisors]; decide)
    | (rw [show Nat.properDivisors 28 = {1, 2, 4, 7, 14} from by decide]; rfl)

theorem mersenne_primality_examples : Nat.Prime (2 ^ 13 - 1) ∧ ¬ Nat.Prime (2 ^ 11 - 1) := by
  refine ⟨?_, ?_⟩
  · norm_num
  · norm_num

theorem int_sq_mod_nine (n : ℤ) : n ^ 2 % 9 = 0 ∨ n ^ 2 % 9 = 1 ∨ n ^ 2 % 9 = 4 ∨ n ^ 2 % 9 = 7 := by
  have key : n ^ 2 % 9 = ((n % 9) * (n % 9)) % 9 := by
    rw [pow_two, Int.mul_emod]
  have h : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 6 ∨ n % 9 = 7 ∨ n % 9 = 8 := by
    omega
  rw [key]
  rcases h with h | h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num

theorem prime_mod_three_cases (p : ℕ) (hp : p.Prime) (h : p ≠ 3) : p % 3 = 1 ∨ p % 3 = 2 := by
  by_contra hc
  push_neg at hc
  have h0 : p % 3 = 0 := by omega
  have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
  exact h this.symm

theorem two_dvd_fib_iff_three_dvd (n : ℕ) : 2 ∣ Nat.fib n ↔ 3 ∣ n := by
  have h := Nat.fib_gcd 3 n
  have e : Nat.fib 3 = 2 := by decide
  constructor
  · intro h2
    have hg : Nat.gcd (Nat.fib 3) (Nat.fib n) = 2 := by
      rw [e]; exact Nat.gcd_eq_left h2
    rw [← h] at hg
    have hd : Nat.gcd 3 n ∣ 3 := Nat.gcd_dvd_left 3 n
    have hc : Nat.gcd 3 n = 1 ∨ Nat.gcd 3 n = 3 := (Nat.dvd_prime Nat.prime_three).1 hd
    rcases hc with h1 | h3
    · rw [h1] at hg
      simp at hg
    · rw [← h3]; exact Nat.gcd_dvd_right 3 n
  · intro h3
    have hg : Nat.gcd 3 n = 3 := Nat.gcd_eq_left h3
    rw [hg] at h
    have hd : Nat.gcd (Nat.fib 3) (Nat.fib n) ∣ Nat.fib n := Nat.gcd_dvd_right _ _
    rw [← h, e] at hd
    exact hd

theorem twentyfour_dvd_odd_cube_sub_self (n : ℤ) (h : Odd n) : (24 : ℤ) ∣ n ^ 3 - n := by
  obtain ⟨k, hk⟩ := h
  have h2 : n % 2 = 1 := by omega
  have h24 : n % 24 = 0 ∨ n % 24 = 1 ∨ n % 24 = 2 ∨ n % 24 = 3 ∨ n % 24 = 4 ∨ n % 24 = 5 ∨ n % 24 = 6 ∨ n % 24 = 7 ∨ n % 24 = 8 ∨ n % 24 = 9 ∨ n % 24 = 10 ∨ n % 24 = 11 ∨ n % 24 = 12 ∨ n % 24 = 13 ∨ n % 24 = 14 ∨ n % 24 = 15 ∨ n % 24 = 16 ∨ n % 24 = 17 ∨ n % 24 = 18 ∨ n % 24 = 19 ∨ n % 24 = 20 ∨ n % 24 = 21 ∨ n % 24 = 22 ∨ n % 24 = 23 := by omega
  rw [Int.dvd_iff_emod_eq_zero]
  rcases h24 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals first
    | (exfalso; omega)
    | (simp [h, pow_succ, Int.sub_emod, Int.mul_emod])

theorem card_divisors_sixty : (Nat.divisors 60).card = 12 := by
  first
    | decide
    | rfl
    | simp [Nat.divisors]

theorem sum_divisors_twelve : ∑ d ∈ Nat.divisors 12, d = 28 := by
  first
    | decide
    | rfl
    | (simp [Nat.divisors]; decide)

theorem gcd_1071_462 : Nat.gcd 1071 462 = 21 := by
  norm_num

theorem primeCounting_twenty : Nat.primeCounting 20 = 8 := by
  first
    | decide
    | rfl
    | norm_num [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]

theorem exists_sq_modeq_neg_one_of_prime_one_mod_four (p : ℕ) (hp : p.Prime) (h : p % 4 = 1) : ∃ x : ℤ, x ^ 2 ≡ -1 [ZMOD p] := by
  haveI := Fact.mk hp
  have h1 : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  obtain ⟨y, hy⟩ := h1
  refine ⟨(y.val : ℤ), ?_⟩
  have this : ((y.val : ℤ) : ZMod p) = y := by simp
  apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
  rw [Int.cast_pow, this, Int.cast_neg, Int.cast_one, pow_two]
  exact hy.symm

theorem totient_two_mul_prime (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : Nat.totient (2 * p) = p - 1 := by
  have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm h)
  rw [Nat.totient_mul hc, Nat.totient_prime hp, Nat.totient_two, one_mul]

theorem not_prime_pow_four_add_sq_add_one (n : ℕ) (h : 1 < n) : ¬ Nat.Prime (n ^ 4 + n ^ 2 + 1) := by
  intro hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : 1 ≤ m := by omega
  have eq : (m+1)^4 + (m+1)^2 + 1 = (m^2 + 3*m + 3) * (m^2 + m + 1) := by ring
  rw [eq] at hp
  rcases Nat.prime_mul_iff.mp hp with ⟨_, h2⟩ | ⟨_, h2⟩
  · nlinarith
  · nlinarith

theorem not_prime_cube_add_one (n : ℕ) (h : 1 < n) : ¬ Nat.Prime (n ^ 3 + 1) := by
  intro hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hd : (m + 2 + 1) ∣ (m + 2) ^ 3 + 1 := ⟨m^2 + 3*m + 3, by ring⟩
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h2
  · omega
  · have h3 : 0 ≤ m ^ 3 := Nat.zero_le _
    have h4 : 0 ≤ m ^ 2 := Nat.zero_le _
    nlinarith [h3, h4]

theorem zmod_thirteen_cube_cases (x : ZMod 13) : x ^ 3 = 0 ∨ x ^ 3 = 1 ∨ x ^ 3 = 5 ∨ x ^ 3 = 8 ∨ x ^ 3 = 12 := by
  revert x
  first
    | decide
    | (intro x; fin_cases x <;> decide)
    | (intro x; fin_cases x <;> simp <;> decide)

theorem pow_totient_add_pow_totient_modeq_one (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (h : Nat.Coprime a b) : a ^ Nat.totient b + b ^ Nat.totient a ≡ 1 [MOD a * b] := by
  have hpa : 0 < Nat.totient a := by
    first | exact Nat.totient_pos.2 ha | exact Nat.totient_pos ha
  have hpb : 0 < Nat.totient b := by
    first | exact Nat.totient_pos.2 hb | exact Nat.totient_pos hb
  have h1 : a ^ Nat.totient b + b ^ Nat.totient a ≡ 1 [MOD a] := by
    have e : b ^ Nat.totient a ≡ 1 [MOD a] := Nat.ModEq.pow_totient h.symm
    have z : a ^ Nat.totient b ≡ 0 [MOD a] :=
      Nat.modEq_zero_iff_dvd.2 (dvd_pow_self a hpb.ne')
    simpa using z.add e
  have h2 : a ^ Nat.totient b + b ^ Nat.totient a ≡ 1 [MOD b] := by
    have e : a ^ Nat.totient b ≡ 1 [MOD b] := Nat.ModEq.pow_totient h
    have z : b ^ Nat.totient a ≡ 0 [MOD b] :=
      Nat.modEq_zero_iff_dvd.2 (dvd_pow_self b hpa.ne')
    simpa using e.add z
  exact (Nat.modEq_and_modEq_iff_modEq_mul h).1 ⟨h1, h2⟩

theorem int_gcd_add_sub_dvd_two_mul_gcd (a b : ℤ) : Int.gcd (a + b) (a - b) ∣ 2 * Int.gcd a b := by
  have ha : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ a + b := Int.gcd_dvd_left ..
  have hb : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ a - b := Int.gcd_dvd_right ..
  have h1 : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ 2 * a := by
    have := dvd_add ha hb
    have e : a + b + (a - b) = 2 * a := by ring
    rwa [e] at this
  have h2 : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ 2 * b := by
    have := dvd_sub ha hb
    have e : a + b - (a - b) = 2 * b := by ring
    rwa [e] at this
  have h3 : Int.gcd (a+b) (a-b) ∣ Int.gcd (2*a) (2*b) :=
    Int.dvd_gcd h1 h2
  rw [Int.gcd_mul_left] at h3
  simpa using h3

theorem four_dvd_sum_three_squares_imp (x y z : ℤ) (h : 4 ∣ x ^ 2 + y ^ 2 + z ^ 2) : 2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z := by
  have key : ∀ a : ℤ, (a % 2 = 0 ∧ a^2 % 4 = 0) ∨ (a % 2 = 1 ∧ a^2 % 4 = 1) := by
    intro a
    rcases Int.emod_two_eq_zero_or_one a with h0 | h1
    · left
      refine ⟨h0, ?_⟩
      obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h0
      have : a^2 = 4*(k*k) := by rw [hk]; ring
      rw [this]
      exact Int.mul_emod_right 4 (k*k)
    · right
      refine ⟨h1, ?_⟩
      have hk : a = 2*(a/2) + 1 := by omega
      have : a^2 = 4*((a/2)*(a/2) + a/2) + 1 := by
        conv_lhs => rw [hk]
        ring
      rw [this]
      generalize (a/2)*(a/2) + a/2 = m
      omega
  have hx := key x
  have hy := key y
  have hz := key z
  have h' : (x^2 + y^2 + z^2) % 4 = 0 := Int.emod_eq_zero_of_dvd h
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem wilson_factorial_sub_two_modeq_one (p : ℕ) (hp : p.Prime) : (((p - 2).factorial : ℕ) : ℤ) ≡ 1 [ZMOD p] := by
  haveI := Fact.mk hp
  have h := ZMod.wilsons_lemma (p := p)
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  have e : q + 2 - 1 = q + 1 := by omega
  have e2 : q + 2 - 2 = q := by omega
  rw [e, Nat.factorial_succ] at h
  push_cast at h
  have h2 : ((q : ZMod (q+2)) + 1) = -1 := by
    have := ZMod.natCast_self (q+2)
    push_cast at this
    linear_combination this
  rw [e2, ← ZMod.intCast_eq_intCast_iff]
  push_cast
  linear_combination (-1) * h + ((q.factorial : ℕ) : ZMod (q+2)) * h2

theorem primeFactors_mul_of_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) : (p * q).primeFactors = {p, q} := by
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
  all_goals (ext x; simp)

theorem three_pow_six_mul_modeq_one_seven (n : ℕ) : 3 ^ (6 * n) ≡ 1 [MOD 7] := by
  have h : 3 ^ 6 ≡ 1 [MOD 7] := by
    unfold Nat.ModEq
    norm_num
  rw [pow_mul]
  have h2 := h.pow n
  rw [one_pow] at h2
  exact h2

theorem seven_pow_four_mul_succ_mod_ten (n : ℕ) : 7 ^ (4 * n + 1) % 10 = 7 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : 4 * (n+1) + 1 = (4*n+1) + 4 := by ring
    rw [h, pow_add, Nat.mul_mod, ih]
    norm_num

theorem int_pow_six_mod_nine_of_not_dvd_three (n : ℤ) (h : ¬ (3 : ℤ) ∣ n) : n ^ 6 % 9 = 1 := by
  have h3 : n % 3 ≠ 0 := fun h0 => h (Int.dvd_of_emod_eq_zero h0)
  have h9 : n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
  have key : n ^ 6 % 9 = (n % 9) ^ 6 % 9 := by
    have := (Int.mod_modEq n 9).symm.pow 6
    exact this
  rw [key]
  rcases h9 with h | h | h | h | h | h <;> rw [h] <;> norm_num

theorem odd_prime_mod_eight_cases (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
  have h2 : ¬ 2 ∣ p := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 2 hd with h1 | h1 <;> omega
  omega

theorem totient_thirty_six : Nat.totient 36 = 12 := by
  first
  | decide
  | rfl
  | (have h : Nat.totient 36 = Nat.totient 4 * Nat.totient 9 := by
       have := Nat.totient_mul (m := 4) (n := 9) (by norm_num)
       simpa using this
     have h4 : Nat.totient 4 = 2 := by
       have := Nat.totient_prime_pow (p := 2) Nat.prime_two (n := 2) (by norm_num)
       simpa using this
     have h9 : Nat.totient 9 = 6 := by
       have := Nat.totient_prime_pow (p := 3) Nat.prime_three (n := 2) (by norm_num)
       simpa using this
     rw [h, h4, h9])

end NumberTheory
