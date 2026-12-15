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
  rw [Int.dvd_iff_emod_eq_zero]
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;>
    simp [h, pow_succ, Int.sub_emod, Int.mul_emod]

theorem sq_mod_four_zero_or_one (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  have h4 : n ^ 2 % 4 = (n % 4) ^ 2 % 4 := Nat.pow_mod n 2 4
  rw [h4]
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h <;> rw [h] <;> norm_num

theorem odd_sq_mod_eight (n : ℤ) (h : Odd n) : n ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self k
  have h2 : (2*k+1)^2 = 4*(k*(k+1)) + 1 := by ring
  rw [h2, hm]
  omega

theorem prime_sq_dvd_sq_of_dvd_sq (p a : ℕ) (hp : p.Prime) (h : p ∣ a ^ 2) : p ^ 2 ∣ a ^ 2 := by
  have h1 : p ∣ a := hp.dvd_of_dvd_pow h
  exact pow_dvd_pow_of_dvd h1 2

theorem prime_mod_six_one_or_five (p : ℕ) (hp : p.Prime) (h : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : p % 2 ≠ 0 := by
    intro h0
    have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.Prime.eq_one_or_self_of_dvd hp 2 hd) with h1 | h1
    · omega
    · omega
  have h3 : p % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.Prime.eq_one_or_self_of_dvd hp 3 hd) with h1 | h1
    · omega
    · omega
  omega

theorem prime_triple_forces_three (p : ℕ) (h2 : p.Prime) (h4 : (p + 2).Prime) (h6 : (p + 4).Prime) : p = 3 := by
  have hp := h2.two_le
  have : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases this with h | h | h
  · have hd : 3 ∣ p := by omega
    have := h2.eq_one_or_self_of_dvd 3 hd
    omega
  · have hd : 3 ∣ p + 2 := by omega
    have := h4.eq_one_or_self_of_dvd 3 hd
    omega
  · have hd : 3 ∣ p + 4 := by omega
    have := h6.eq_one_or_self_of_dvd 3 hd
    omega

theorem three_dvd_triple_product (n : ℕ) : 3 ∣ n * (n + 1) * (n + 2) := by
  apply Nat.dvd_of_mod_eq_zero
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem int_gcd_add_mul_self (a b k : ℤ) : Int.gcd a (b + k * a) = Int.gcd a b := by
  apply Nat.dvd_antisymm
  · have h1 : ((Int.gcd a (b + k * a) : ℕ) : ℤ) ∣ a := Int.gcd_dvd_left ..
    have h2 : ((Int.gcd a (b + k * a) : ℕ) : ℤ) ∣ b + k * a := Int.gcd_dvd_right ..
    have h3 : ((Int.gcd a (b + k * a) : ℕ) : ℤ) ∣ b := by
      have := dvd_sub h2 (dvd_mul_of_dvd_right h1 k)
      simpa using this
    first
      | exact Int.dvd_gcd h1 h3
      | exact Int.natCast_dvd_natCast.mp (Int.dvd_gcd h1 h3)
  · have h1 : ((Int.gcd a b : ℕ) : ℤ) ∣ a := Int.gcd_dvd_left ..
    have h2 : ((Int.gcd a b : ℕ) : ℤ) ∣ b := Int.gcd_dvd_right ..
    have h3 : ((Int.gcd a b : ℕ) : ℤ) ∣ b + k * a :=
      dvd_add h2 (dvd_mul_of_dvd_right h1 k)
    first
      | exact Int.dvd_gcd h1 h3
      | exact Int.natCast_dvd_natCast.mp (Int.dvd_gcd h1 h3)

theorem gcd_two_pow_sub_one (m n : ℕ) : Nat.gcd (2 ^ m - 1) (2 ^ n - 1) = 2 ^ (Nat.gcd m n) - 1 := by
  induction m, n using Nat.gcd.induction with
  | H0 n => simp
  | H1 m n hm ih =>
    rw [Nat.gcd_rec m n, ← ih]
    have hd : ∀ k : ℕ, ∃ t, (2^m)^k = (2^m-1)*t + 1 := by
      intro k
      induction k with
      | zero => exact ⟨0, by simp⟩
      | succ k ihk =>
        obtain ⟨t, ht⟩ := ihk
        refine ⟨t*2^m+1, ?_⟩
        rw [pow_succ, ht]
        have hP : 1 ≤ 2^m := Nat.one_le_two_pow
        clear ht
        generalize 2^m = P at *
        obtain ⟨b, rfl⟩ : ∃ b, P = b+1 := ⟨P-1, by omega⟩
        rw [Nat.add_sub_cancel]
        ring
    obtain ⟨t, ht⟩ := hd (n/m)
    have h2 : 2^n = 2^(n%m) * (2^m)^(n/m) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    have hR : 1 ≤ 2^(n%m) := Nat.one_le_two_pow
    have key : 2^n - 1 = (2^m-1)*(2^(n%m)*t) + (2^(n%m)-1) := by
      rw [h2]
      generalize (2^m)^(n/m) = X at *
      subst ht
      generalize 2^(n%m) = R at *
      generalize 2^m - 1 = a at *
      have h3 : R*(a*t+1) = a*(R*t) + R := by ring
      rw [h3]
      omega
    have gen : ∀ a u c : ℕ, Nat.gcd a (a*u+c) = Nat.gcd a c := by
      intro a u c
      calc Nat.gcd a (a*u+c) = Nat.gcd ((a*u+c)%a) a := Nat.gcd_rec _ _
        _ = Nat.gcd (c%a) a := by rw [Nat.mul_add_mod]
        _ = Nat.gcd a c := (Nat.gcd_rec _ _).symm
    rw [key, gen, Nat.gcd_comm (2^(n%m)-1)]

theorem chinese_remainder_exists (m n a b : ℕ) (h : Nat.Coprime m n) : ∃ x : ℕ, Nat.ModEq m x a ∧ Nat.ModEq n x b := by
  obtain ⟨k, hk⟩ := Nat.chineseRemainder h a b
  exact ⟨k, hk⟩

theorem coprime_iff_bezout (a b : ℕ) : Nat.Coprime a b ↔ ∃ x y : ℤ, (a : ℤ) * x + (b : ℤ) * y = 1 := by
  constructor
  · intro h
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr h
    exact ⟨u, v, by linarith⟩
  · rintro ⟨x, y, h⟩
    apply Nat.isCoprime_iff_coprime.mp
    exact ⟨x, y, by linarith⟩

theorem linear_congruence_solvable (a b : ℤ) (n : ℕ) (h : IsCoprime a (n : ℤ)) : ∃ x : ℤ, Int.ModEq n (a * x) b := by
  obtain ⟨u, v, huv⟩ := h
  refine ⟨u * b, ?_⟩
  rw [Int.modEq_iff_dvd]
  exact ⟨v * b, by linear_combination (-b) * huv⟩

theorem seven_dvd_pow_expression (n : ℕ) : 7 ∣ 3 ^ (2 * n + 1) + 2 ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have e1 : 3^(2*(n+1)+1) = 3^(2*n+1) * 9 := by
      rw [show 2*(n+1)+1 = (2*n+1)+2 by ring, pow_add]; norm_num
    have e2 : 2^(n+1+2) = 2^(n+2) * 2 := by
      rw [show n+1+2 = (n+2)+1 by ring, pow_succ]
    rw [e1, e2]
    generalize 3^(2*n+1) = a at *
    generalize 2^(n+2) = b at *
    omega

theorem one_thirty_three_dvd_pow_expression (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have e : 11^(n+1+2) + 12^(2*(n+1)+1) = 11*(11^(n+2) + 12^(2*n+1)) + 133*12^(2*n+1) := by
      ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right ih 11) (dvd_mul_right 133 _)

theorem prime_iff_two_divisors (n : ℕ) : n.Prime ↔ (Nat.divisors n).card = 2 := by
  constructor
  · intro hp
    rw [Nat.Prime.divisors hp]
    exact Finset.card_pair (Ne.symm hp.one_lt.ne')
  · intro h
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at h
    have hn1 : n ≠ 1 := by
      rintro rfl
      simp at h
    have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp [Nat.mem_divisors, hn0]
      · simp [Nat.mem_divisors, hn0]
    have hcard : ({1, n} : Finset ℕ).card = 2 := Finset.card_pair (Ne.symm hn1)
    have heq : ({1, n} : Finset ℕ) = n.divisors :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [Nat.prime_def]
    refine ⟨by omega, fun m hm => ?_⟩
    have hm' : m ∈ n.divisors := Nat.mem_divisors.mpr ⟨hm, hn0⟩
    rw [← heq] at hm'
    simpa using hm'

theorem sum_divisors_prime_pow (p k : ℕ) (hp : p.Prime) : ∑ d ∈ Nat.divisors (p ^ k), d = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  try rfl

theorem twenty_eight_is_perfect : ∑ d ∈ Nat.properDivisors 28, d = 28 := by
  first
    | decide
    | rfl
    | simp [Nat.properDivisors, Finset.sum_filter, Finset.sum_range_succ]

theorem totient_two_mul_of_odd (n : ℕ) (h : Odd n) : Nat.totient (2 * n) = Nat.totient n := by
  have hc : Nat.Coprime 2 n := by
    first
      | exact Nat.coprime_two_left.mpr h
      | (obtain ⟨k, hk⟩ := h
         exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))
  rw [Nat.totient_mul hc]
  have : Nat.totient 2 = 1 := by
    first
      | exact Nat.totient_two
      | decide
  rw [this, one_mul]

theorem mul_dvd_of_coprime_of_dvd_of_dvd (a b c : ℕ) (h : Nat.Coprime a b) (ha : a ∣ c) (hb : b ∣ c) : a * b ∣ c := by
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd h ha hb

theorem gcd_eq_of_modeq (a b n : ℕ) (h : Nat.ModEq n a b) : Nat.gcd a n = Nat.gcd b n := by
  first
  | exact Nat.ModEq.gcd_eq h
  | (rw [Nat.gcd_comm a n, Nat.gcd_comm b n, Nat.gcd_rec n a, Nat.gcd_rec n b]
     unfold Nat.ModEq at h
     rw [h])

theorem sum_two_squares_mod_four_ne_three (x y : ℤ) : (x ^ 2 + y ^ 2) % 4 ≠ 3 := by
  have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  have hy : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
  rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, hx, hy]

theorem no_solution_sq_sub_three_sq_eq_two (x y : ℤ) : x ^ 2 - 3 * y ^ 2 ≠ 2 := by
  intro h
  have h3 : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases h3 with h0 | h1 | h2
  · obtain ⟨k, hk⟩ : ∃ k, x = 3*k := ⟨x/3, by omega⟩
    subst hk
    have : 3*(3*k^2 - y^2) = 2 := by nlinarith
    generalize 3*k^2 - y^2 = m at this
    omega
  · obtain ⟨k, hk⟩ : ∃ k, x = 3*k+1 := ⟨x/3, by omega⟩
    subst hk
    have : 3*(3*k^2 + 2*k - y^2) = 1 := by nlinarith
    generalize 3*k^2 + 2*k - y^2 = m at this
    omega
  · obtain ⟨k, hk⟩ : ∃ k, x = 3*k+2 := ⟨x/3, by omega⟩
    subst hk
    have : 3*(3*k^2 + 4*k - y^2) = -2 := by nlinarith
    generalize 3*k^2 + 4*k - y^2 = m at this
    omega

theorem three_dvd_sum_squares_imp (a b : ℤ) (h : 3 ∣ a ^ 2 + b ^ 2) : 3 ∣ a ∧ 3 ∣ b := by
  have h1 : (a^2+b^2) % 3 = 0 := Int.emod_eq_zero_of_dvd h
  have h2 : (a^2+b^2) % 3 = ((a%3)*(a%3) + (b%3)*(b%3)) % 3 := by
    simp [pow_two, Int.add_emod, Int.mul_emod]
  rw [h2] at h1
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero]
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb] at h1 <;> omega

theorem lcm_succ_eq_mul (n : ℕ) : Nat.lcm n (n + 1) = n * (n + 1) := by
  have h : Nat.Coprime n (n + 1) := by
    first
      | exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
      | simp
      | (show Nat.gcd n (n+1) = 1
         rw [Nat.gcd_comm, Nat.gcd_succ]
         simp)
  exact Nat.Coprime.lcm_eq_mul h

theorem prime_exponent_of_prime_two_pow_sub_one (n : ℕ) (h : Nat.Prime (2 ^ n - 1)) : Nat.Prime n := by
  have hn : n ≠ 1 := by
    rintro rfl
    norm_num at h
  exact (Nat.prime_of_pow_sub_one_prime hn h).2

theorem odd_pow_four_mod_sixteen (n : ℤ) (h : Odd n) : n ^ 4 % 16 = 1 := by
  obtain ⟨k, hk⟩ := h
  have h1 : n % 16 = 1 ∨ n % 16 = 3 ∨ n % 16 = 5 ∨ n % 16 = 7 ∨ n % 16 = 9 ∨ n % 16 = 11 ∨ n % 16 = 13 ∨ n % 16 = 15 := by
    omega
  rcases h1 with h | h | h | h | h | h | h | h <;>
    simp [pow_succ, Int.mul_emod, h]

theorem two_pow_prime_modeq_two (p : ℕ) (hp : p.Prime) : Nat.ModEq p (2 ^ p) 2 := by
  haveI := Fact.mk hp
  first
  | (rw [← ZMod.natCast_eq_natCast_iff]
     push_cast
     exact ZMod.pow_card 2)
  | (rw [← ZMod.eq_iff_modEq_nat]
     push_cast
     exact ZMod.pow_card 2)

end NumberTheory
