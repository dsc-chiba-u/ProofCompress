import Mathlib

namespace NumberTheory

theorem coprime_succ_two_mul (n : ℕ) : Nat.gcd (2 * n + 1) (n + 1) = 1 := by
  have h1 : Nat.gcd (2 * n + 1) (n + 1) ∣ 2 * n + 1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (2 * n + 1) (n + 1) ∣ n + 1 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (2 * n + 1) (n + 1) ∣ 2 * (n + 1) := Dvd.dvd.mul_left h2 2
  have h5 : 2 * (n + 1) = (2 * n + 1) + 1 := by ring
  rw [h5] at h3
  have h6 : Nat.gcd (2 * n + 1) (n + 1) ∣ 1 := (Nat.dvd_add_right h1).mp h3
  exact Nat.dvd_one.mp h6

theorem six_dvd_cube_sub_self (n : ℤ) : 6 ∣ n ^ 3 - n := by
  have h : ((n^3 - n : ℤ) : ZMod 6) = 0 := by
    push_cast
    generalize (n : ZMod 6) = x
    revert x
    decide
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (n^3 - n) 6).mp h
  exact_mod_cast h2

theorem sq_mod_four_zero_or_one (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h4 with h | h | h | h <;>
  · have := Nat.pow_mod n 2 4
    rw [h] at this
    omega

theorem odd_pow_two_pow_dvd (n : ℤ) (h : Odd n) (k : ℕ) :
    (2:ℤ) ^ (k + 3) ∣ n ^ (2 ^ (k + 1)) - 1 := by
  induction k with
  | zero =>
    obtain ⟨m, rfl⟩ := h
    obtain ⟨t, ht⟩ := Int.even_mul_succ_self m
    exact ⟨t, by linear_combination 4 * ht⟩
  | succ k ih =>
    obtain ⟨b, hb⟩ := (h.pow : Odd (n ^ (2 ^ (k + 1))))
    have e : n ^ (2 ^ (k + 1 + 1)) - 1 = (n ^ (2 ^ (k + 1)) - 1) * (n ^ (2 ^ (k + 1)) + 1) := by
      rw [pow_succ (2:ℕ) (k + 1), pow_mul]; ring
    show (2:ℤ) ^ (k + 3 + 1) ∣ n ^ (2 ^ (k + 1 + 1)) - 1
    rw [e, pow_succ (2:ℤ) (k + 3)]
    exact mul_dvd_mul ih ⟨b + 1, by rw [hb]; ring⟩

theorem odd_sq_mod_eight (n : ℤ) (h : Odd n) : n ^ 2 % 8 = 1 := by
  have := odd_pow_two_pow_dvd n h 0
  norm_num at this
  omega

theorem prime_sq_dvd_sq_of_dvd_sq (p a : ℕ) (hp : p.Prime) (h : p ∣ a ^ 2) : p ^ 2 ∣ a ^ 2 := by
  have h1 : p ∣ a := hp.dvd_of_dvd_pow h
  exact pow_dvd_pow_of_dvd h1 2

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

theorem prime_triple_forces_three (p : ℕ) (h2 : p.Prime) (h4 : (p + 2).Prime) (h6 : (p + 4).Prime) : p = 3 := by
  have h3 : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h3 with h | h | h
  · have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h2).mp hd
    omega
  · have hd : 3 ∣ p + 2 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h4).mp hd
    have hp : p = 1 := by omega
    rw [hp] at h2
    exact absurd h2 Nat.not_prime_one
  · have hd : 3 ∣ p + 4 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h6).mp hd
    omega

theorem three_dvd_triple_product (n : ℕ) : 3 ∣ n * (n + 1) * (n + 2) := by
  apply Nat.dvd_of_mod_eq_zero
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem int_gcd_add_mul_self (a b k : ℤ) : Int.gcd a (b + k * a) = Int.gcd a b := by
  apply Nat.dvd_antisymm
  · have ha : ((Int.gcd a (b + k * a) : ℕ) : ℤ) ∣ a := Int.gcd_dvd_left ..
    have hb : ((Int.gcd a (b + k * a) : ℕ) : ℤ) ∣ b + k * a := Int.gcd_dvd_right ..
    have hb' : ((Int.gcd a (b + k * a) : ℕ) : ℤ) ∣ b := by
      have := dvd_sub hb (Dvd.dvd.mul_left ha k)
      simpa using this
    exact Int.dvd_gcd ha hb'
  · have ha : ((Int.gcd a b : ℕ) : ℤ) ∣ a := Int.gcd_dvd_left ..
    have hb : ((Int.gcd a b : ℕ) : ℤ) ∣ b := Int.gcd_dvd_right ..
    have hb' : ((Int.gcd a b : ℕ) : ℤ) ∣ b + k * a :=
      dvd_add hb (Dvd.dvd.mul_left ha k)
    exact Int.dvd_gcd ha hb'

theorem coprime_add_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a + b) (a * b) := by
  have h1 : Nat.Coprime (a + b) a := by
    have hd1 : Nat.gcd (a + b) a ∣ a + b := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (a + b) a ∣ a := Nat.gcd_dvd_right _ _
    have hb : Nat.gcd (a + b) a ∣ b := (Nat.dvd_add_right hd2).mp hd1
    have : Nat.gcd (a + b) a ∣ Nat.gcd a b := Nat.dvd_gcd hd2 hb
    rw [h.gcd_eq_one] at this
    exact Nat.dvd_one.mp this
  have h2 : Nat.Coprime (a + b) b := by
    have hd1 : Nat.gcd (a + b) b ∣ a + b := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (a + b) b ∣ b := Nat.gcd_dvd_right _ _
    have ha : Nat.gcd (a + b) b ∣ a := (Nat.dvd_add_left hd2).mp hd1
    have : Nat.gcd (a + b) b ∣ Nat.gcd a b := Nat.dvd_gcd ha hd2
    rw [h.gcd_eq_one] at this
    exact Nat.dvd_one.mp this
  exact Nat.Coprime.mul_right h1 h2

theorem gcd_two_pow_sub_one (m n : ℕ) : Nat.gcd (2 ^ m - 1) (2 ^ n - 1) = 2 ^ (Nat.gcd m n) - 1 := by
  have key : ∀ a c k b : ℕ, b = c + a * k → Nat.gcd a b = Nat.gcd a c := by
    intro a c k b hb
    subst hb
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      have h1 := Nat.gcd_dvd_left a (c + a * k)
      have h2 := Nat.gcd_dvd_right a (c + a * k)
      have h3 : Nat.gcd a (c + a * k) ∣ a * k + c := by
        rw [add_comm (a * k) c]; exact h2
      exact (Nat.dvd_add_right (Dvd.dvd.mul_right h1 k)).mp h3
    · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      exact dvd_add (Nat.gcd_dvd_right _ _) (Dvd.dvd.mul_right (Nat.gcd_dvd_left _ _) k)
  have geo : ∀ x : ℕ, 1 ≤ x → ∀ q, ∃ k, x ^ q - 1 = (x - 1) * k := by
    intro x hx q
    induction q with
    | zero => exact ⟨0, by simp⟩
    | succ q ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨x * k + 1, ?_⟩
      have hp : 1 ≤ x ^ q := Nat.one_le_pow _ _ hx
      obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hk ⊢
      rw [pow_succ]
      have h5 : (y + 1) ^ q = y * k + 1 := by omega
      rw [h5]
      have h6 : (y * k + 1) * (y + 1) = y * ((y + 1) * k + 1) + 1 := by ring
      rw [h6, Nat.add_sub_cancel]
  refine Nat.gcd.induction (P := fun m n => Nat.gcd (2 ^ m - 1) (2 ^ n - 1) = 2 ^ (Nat.gcd m n) - 1) m n ?_ ?_
  · intro n
    simp
  · intro m n hm ih
    rw [Nat.gcd_rec m n, ← ih, Nat.gcd_comm (2 ^ (n % m) - 1)]
    have hn : 2 ^ n = 2 ^ (n % m) * (2 ^ m) ^ (n / m) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    obtain ⟨k0, hk0⟩ := geo (2 ^ m) (Nat.one_le_two_pow) (n / m)
    apply key _ _ (2 ^ (n % m) * k0)
    have h1 : 0 < 2 ^ (n % m) := by positivity
    have h2 : 0 < (2 ^ m) ^ (n / m) := by positivity
    rw [hn]
    have e : (2 ^ m - 1) * (2 ^ (n % m) * k0) = 2 ^ (n % m) * ((2 ^ m - 1) * k0) := by ring
    rw [e, ← hk0]
    generalize 2 ^ (n % m) = s at h1 ⊢
    generalize (2 ^ m) ^ (n / m) = X at h2 ⊢
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    obtain ⟨X', rfl⟩ : ∃ X', X = X' + 1 := ⟨X - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have h7 : (s' + 1) * (X' + 1) = s' + (s' + 1) * X' + 1 := by ring
    rw [h7, Nat.add_sub_cancel]

theorem chinese_remainder_exists (m n a b : ℕ) (h : Nat.Coprime m n) : ∃ x : ℕ, Nat.ModEq m x a ∧ Nat.ModEq n x b := by
  obtain ⟨k, hk⟩ := Nat.chineseRemainder h a b
  exact ⟨k, hk.1, hk.2⟩

theorem coprime_iff_bezout (a b : ℕ) : Nat.Coprime a b ↔ ∃ x y : ℤ, (a : ℤ) * x + (b : ℤ) * y = 1 := by
  constructor
  · intro h
    rw [← Nat.isCoprime_iff_coprime] at h
    obtain ⟨u, v, huv⟩ := h
    exact ⟨u, v, by linarith⟩
  · rintro ⟨x, y, h⟩
    rw [← Nat.isCoprime_iff_coprime]
    exact ⟨x, y, by linarith⟩

theorem linear_congruence_solvable (a b : ℤ) (n : ℕ) (h : IsCoprime a (n : ℤ)) : ∃ x : ℤ, Int.ModEq n (a * x) b := by
  obtain ⟨u, v, huv⟩ := h
  refine ⟨u * b, ?_⟩
  apply Int.modEq_iff_dvd.mpr
  refine ⟨v * b, ?_⟩
  linear_combination (-b) * huv

theorem dvd_mul_pow_add_mul_pow_of_modEq (d a b p q n : ℕ) (h : d ∣ a + b) (hpq : p ≡ q [MOD d]) :
    d ∣ a * p ^ n + b * q ^ n := by
  apply Nat.modEq_zero_iff_dvd.1
  calc a * p ^ n + b * q ^ n ≡ a * q ^ n + b * q ^ n [MOD d] :=
        ((hpq.pow n).mul_left a).add_right _
    _ = (a + b) * q ^ n := by ring
    _ ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.2 (dvd_mul_of_dvd_left h _)

theorem seven_dvd_pow_expression (n : ℕ) : 7 ∣ 3 ^ (2 * n + 1) + 2 ^ (n + 2) := by
  have := dvd_mul_pow_add_mul_pow_of_modEq 7 3 4 (3 ^ 2) 2 n (by norm_num) (by decide)
  convert this using 1
  rw [← pow_mul]
  ring

theorem one_thirty_three_dvd_pow_expression (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  have := dvd_mul_pow_add_mul_pow_of_modEq 133 121 12 11 (12 ^ 2) n (by norm_num) (by decide)
  convert this using 1
  rw [← pow_mul]
  ring

theorem prime_iff_two_divisors (n : ℕ) : n.Prime ↔ (Nat.divisors n).card = 2 := by
  constructor
  · intro h
    rw [Nat.Prime.divisors h]
    exact Finset.card_pair (Nat.Prime.one_lt h).ne
  · intro h
    have h0 : n ≠ 0 := by
      rintro rfl
      simp at h
    have h1 : n ≠ 1 := by
      rintro rfl
      simp at h
    have h2 : 2 ≤ n := by omega
    have hsub : ({1, n} : Finset ℕ) ⊆ Nat.divisors n := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp [h0]
      · simp [h0]
    have hcard : ({1, n} : Finset ℕ).card = 2 := Finset.card_pair (Ne.symm h1)
    have heq : ({1, n} : Finset ℕ) = Nat.divisors n :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, h])
    rw [Nat.prime_def]
    refine ⟨h2, ?_⟩
    intro m hm
    have : m ∈ Nat.divisors n := by simp [h0, hm]
    rw [← heq] at this
    simpa using this

theorem sum_divisors_prime_pow (p k : ℕ) (hp : p.Prime) : ∑ d ∈ Nat.divisors (p ^ k), d = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  first | rfl | simp

theorem twenty_eight_is_perfect : ∑ d ∈ Nat.properDivisors 28, d = 28 := by
  first
  | decide
  | rfl
  | (simp [Nat.properDivisors, Finset.sum_filter, Finset.sum_Ico_succ_top]; done)
  | (simp (config := {decide := true}) [Nat.properDivisors])

theorem totient_two_mul_of_odd (n : ℕ) (h : Odd n) : Nat.totient (2 * n) = Nat.totient n := by
  have hc : Nat.Coprime 2 n := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    have := Nat.odd_iff.mp h
    omega
  rw [Nat.totient_mul hc, Nat.totient_two, one_mul]

theorem mul_dvd_of_coprime_of_dvd_of_dvd (a b c : ℕ) (h : Nat.Coprime a b) (ha : a ∣ c) (hb : b ∣ c) : a * b ∣ c := by
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd h ha hb

theorem gcd_eq_of_modeq (a b n : ℕ) (h : Nat.ModEq n a b) : Nat.gcd a n = Nat.gcd b n := by
  first
  | exact Nat.ModEq.gcd_eq h
  | (have h' : a % n = b % n := h
     rw [Nat.gcd_comm a n, Nat.gcd_comm b n, Nat.gcd_rec n a, Nat.gcd_rec n b, h'])

theorem sum_two_squares_mod_four_ne_three (x y : ℤ) : (x ^ 2 + y ^ 2) % 4 ≠ 3 := by
  have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  have hy : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
  rcases hx with h | h | h | h <;> rcases hy with h' | h' | h' | h' <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, h, h']

theorem no_solution_sq_sub_three_sq_eq_two (x y : ℤ) : x ^ 2 - 3 * y ^ 2 ≠ 2 := by
  intro h
  have hr0 : 0 ≤ x % 3 := Int.emod_nonneg _ (by norm_num)
  have hr1 : x % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
  have hx : x = 3 * (x / 3) + x % 3 := by omega
  obtain ⟨A, hA⟩ : ∃ A : ℤ, x ^ 2 = 3 * A + (x % 3) ^ 2 :=
    ⟨3 * (x/3)^2 + 2 * (x/3) * (x % 3), by
      conv_lhs => rw [hx]
      ring⟩
  obtain ⟨C, hC⟩ : ∃ C : ℤ, C = y ^ 2 := ⟨_, rfl⟩
  rw [← hC] at h
  generalize x % 3 = r at *
  interval_cases r <;> omega

theorem three_dvd_sum_squares_imp (a b : ℤ) (h : 3 ∣ a ^ 2 + b ^ 2) : 3 ∣ a ∧ 3 ∣ b := by
  have h' : (a ^ 2 + b ^ 2) % 3 = 0 := Int.emod_eq_zero_of_dvd h
  have key : a % 3 = 0 ∧ b % 3 = 0 := by
    have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
      simp [pow_two, Int.add_emod, Int.mul_emod, ha, hb] at h' ⊢ <;> omega
  constructor
  · omega
  · omega

theorem lcm_succ_eq_mul (n : ℕ) : Nat.lcm n (n + 1) = n * (n + 1) := by
  have h : Nat.Coprime n (n+1) := by
    have h1 : Nat.gcd n (n+1) ∣ n := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd n (n+1) ∣ n + 1 := Nat.gcd_dvd_right _ _
    have h3 : Nat.gcd n (n+1) ∣ 1 := (Nat.dvd_add_right h1).mp h2
    exact Nat.dvd_one.mp h3
  exact Nat.Coprime.lcm_eq_mul h

theorem prime_exponent_of_prime_two_pow_sub_one (n : ℕ) (h : Nat.Prime (2 ^ n - 1)) : Nat.Prime n := by
  have hn : n ≠ 1 := by
    rintro rfl
    norm_num at h
  exact (Nat.prime_of_pow_sub_one_prime hn h).2

theorem odd_pow_four_mod_sixteen (n : ℤ) (h : Odd n) : n ^ 4 % 16 = 1 := by
  have := odd_pow_two_pow_dvd n h 1
  norm_num at this
  omega

theorem two_pow_prime_modeq_two (p : ℕ) (hp : p.Prime) : Nat.ModEq p (2 ^ p) 2 := by
  haveI := Fact.mk hp
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  exact ZMod.pow_card 2

end NumberTheory
