import Mathlib

namespace NumberTheory

theorem dvd_of_dvd_add_of_dvd_left (a b c : ℤ) (h : a ∣ b + c) (hb : a ∣ b) : a ∣ c := by
  exact (dvd_add_right hb).mp h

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

theorem bezout_int_gcd_exists (a b : ℤ) : ∃ x y : ℤ, a * x + b * y = (Int.gcd a b : ℤ) := by
  exact ⟨Int.gcdA a b, Int.gcdB a b, (Int.gcd_eq_gcd_ab a b).symm⟩

theorem minFac_sq_le_of_not_prime (n : ℕ) (h1 : 1 < n) (h : ¬ n.Prime) : n.minFac ^ 2 ≤ n := by
  exact Nat.minFac_sq_le_self (by omega) h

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

theorem sum_divisors_mul_of_coprime (m n : ℕ) (h : Nat.Coprime m n) : ∑ d ∈ (m * n).divisors, d = (∑ d ∈ m.divisors, d) * (∑ d ∈ n.divisors, d) := by
  have := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_one_apply] using this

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

theorem fermat_numbers_coprime (m n : ℕ) (h : m ≠ n) : Nat.Coprime (2 ^ (2 ^ m) + 1) (2 ^ (2 ^ n) + 1) := by
  first
    | exact Nat.coprime_fermatNumber_fermatNumber h
    | exact Nat.coprime_fermatNumber_fermatNumber h.symm
    | exact (Nat.coprime_fermatNumber_fermatNumber h).symm
    | exact (Nat.coprime_fermatNumber_fermatNumber h.symm).symm

theorem totient_prime_sq (p : ℕ) (hp : p.Prime) : Nat.totient (p ^ 2) = p * (p - 1) := by
  have h : Nat.totient (p ^ 2) = p ^ 1 * (p - 1) := Nat.totient_prime_pow_succ hp 1
  rw [h, pow_one]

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

theorem add_dvd_odd_pow_add_pow (a b : ℤ) (n : ℕ) : a + b ∣ a ^ (2 * n + 1) + b ^ (2 * n + 1) := by
  exact Odd.add_dvd_pow_add_pow a b (odd_two_mul_add_one n)

theorem int_gcd_add_mul_self_right (a b k : ℤ) : Int.gcd a (b + k * a) = Int.gcd a b := by
  first
    | exact Int.gcd_add_mul_right_right a b k
    | exact Int.gcd_add_mul_self a b k
    | simp

theorem totient_even_of_two_lt (n : ℕ) (h : 2 < n) : Even (Nat.totient n) := by
  exact Nat.totient_even h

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

theorem int_sq_sub_sq_ne_four_mul_add_two (x y k : ℤ) : x ^ 2 - y ^ 2 ≠ 4 * k + 2 := by
  intro h
  have sq : ∀ z : ℤ, z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := by
    intro z
    have : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
    rcases this with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]
  have hx := sq x
  have hy := sq y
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

theorem three_dvd_of_three_dvd_sq (n : ℤ) (h : (3 : ℤ) ∣ n ^ 2) : (3 : ℤ) ∣ n := by
  have hp : Prime (3 : ℤ) := by
    exact_mod_cast Nat.prime_iff_prime_int.mp Nat.prime_three
  exact hp.dvd_of_dvd_pow h

theorem coprime_mul_iff_left_nat (a b c : ℕ) : Nat.Coprime (a * b) c ↔ Nat.Coprime a c ∧ Nat.Coprime b c := by
  exact Nat.coprime_mul_iff_left

theorem int_sq_ne_five_mul_sq_add_two (x y : ℤ) : x ^ 2 ≠ 5 * y ^ 2 + 2 := by
  intro h
  have h1 : x^2 % 5 = 2 := by omega
  have h2 : x^2 % 5 = (x%5)*(x%5) % 5 := by rw [pow_two, Int.mul_emod]
  have h3 : x%5=0 ∨ x%5=1 ∨ x%5=2 ∨ x%5=3 ∨ x%5=4 := by omega
  rcases h3 with h3|h3|h3|h3|h3 <;> rw [h3] at h2 <;> omega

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

theorem totient_two_pow (k : ℕ) (hk : 0 < k) : Nat.totient (2 ^ k) = 2 ^ (k - 1) := by
  rw [Nat.totient_prime_pow Nat.prime_two hk]
  simp

theorem not_squarefree_prime_sq (p : ℕ) (hp : p.Prime) : ¬ Squarefree (p ^ 2) := by
  intro h
  have h1 : IsUnit p := h p (by rw [pow_two])
  exact hp.ne_one (Nat.isUnit_iff.mp h1)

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

theorem forty_two_dvd_pow_seven_sub_self (n : ℤ) : 42 ∣ n ^ 7 - n := by
  have h : ∀ x : ZMod 42, x ^ 7 - x = 0 := by decide
  have h2 := h (n : ZMod 42)
  have h3 : ((n ^ 7 - n : ℤ) : ZMod 42) = 0 := by
    push_cast
    exact h2
  have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 7 - n) 42).mp h3
  exact_mod_cast h4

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

theorem gcd_1071_462 : Nat.gcd 1071 462 = 21 := by
  norm_num

theorem totient_two_mul_prime (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : Nat.totient (2 * p) = p - 1 := by
  have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm h)
  rw [Nat.totient_mul hc, Nat.totient_prime hp, Nat.totient_two, one_mul]

theorem not_prime_cube_add_one (n : ℕ) (h : 1 < n) : ¬ Nat.Prime (n ^ 3 + 1) := by
  intro hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hd : (m + 2 + 1) ∣ (m + 2) ^ 3 + 1 := ⟨m^2 + 3*m + 3, by ring⟩
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h2
  · omega
  · have h3 : 0 ≤ m ^ 3 := Nat.zero_le _
    have h4 : 0 ≤ m ^ 2 := Nat.zero_le _
    nlinarith [h3, h4]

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

theorem odd_prime_mod_eight_cases (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
  have h2 : ¬ 2 ∣ p := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 2 hd with h1 | h1 <;> omega
  omega

end NumberTheory
