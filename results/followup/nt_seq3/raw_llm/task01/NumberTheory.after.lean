import Mathlib

namespace NumberTheory

theorem coprime_succ_two_mul (n : ℕ) : Nat.gcd (2 * n + 1) (n + 1) = 1 := by
  have h1 : Nat.gcd (2*n+1) (n+1) ∣ 2*n+1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (2*n+1) (n+1) ∣ n+1 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (2*n+1) (n+1) ∣ 2*(n+1) := Dvd.dvd.mul_left h2 2
  have h4 : 2*(n+1) = (2*n+1) + 1 := by ring
  rw [h4] at h3
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h1).mp h3)

theorem six_dvd_cube_sub_self (n : ℤ) : 6 ∣ n ^ 3 - n := by
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rw [Int.dvd_iff_emod_eq_zero]
  rcases h with h | h | h | h | h | h <;>
    simp [pow_succ, Int.sub_emod, Int.mul_emod, h]

theorem sq_mod_four_zero_or_one (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h <;>
    simp [pow_succ, Nat.mul_mod, h]

theorem odd_sq_mod_eight (n : ℤ) (h : Odd n) : n ^ 2 % 8 = 1 := by
  obtain ⟨k, hk⟩ := h
  have h8 : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  have e : n ^ 2 = n * n := sq n
  rw [e, Int.mul_emod]
  rcases h8 with h | h | h | h <;> rw [h] <;> norm_num

theorem prime_sq_dvd_sq_of_dvd_sq (p a : ℕ) (hp : p.Prime) (h : p ∣ a ^ 2) : p ^ 2 ∣ a ^ 2 := by
  have ha : p ∣ a := hp.dvd_of_dvd_pow h
  exact pow_dvd_pow_of_dvd ha 2

theorem prime_mod_six_one_or_five (p : ℕ) (hp : p.Prime) (h : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := by
    intro hd
    have := hp.eq_one_or_self_of_dvd 2 hd
    omega
  have h3 : ¬ 3 ∣ p := by
    intro hd
    have := hp.eq_one_or_self_of_dvd 3 hd
    omega
  omega

theorem prime_triple_forces_three (p : ℕ) (h2 : p.Prime) (h4 : (p + 2).Prime) (h6 : (p + 4).Prime) : p = 3 := by
  have hp2 := h2.two_le
  have h : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h with h | h | h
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
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h
  · have hd : 3 ∣ n := by omega
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hd _) _
  · have hd : 3 ∣ n + 2 := by omega
    exact Dvd.dvd.mul_left hd _
  · have hd : 3 ∣ n + 1 := by omega
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left hd _) _

theorem int_gcd_add_mul_self (a b k : ℤ) : Int.gcd a (b + k * a) = Int.gcd a b := by
  first
    | exact Int.gcd_add_mul_right_right a b k
    | simp
    | (rw [Int.gcd_comm, Int.gcd_comm a b]; simp)

theorem coprime_add_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a + b) (a * b) := by
  have h1 : Nat.Coprime (a + b) a := by
    have hd1 : Nat.gcd (a + b) a ∣ a + b := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (a + b) a ∣ a := Nat.gcd_dvd_right _ _
    have hd3 : Nat.gcd (a + b) a ∣ b := (Nat.dvd_add_right hd2).mp hd1
    have := Nat.dvd_gcd hd2 hd3
    rw [h.gcd_eq_one] at this
    exact Nat.dvd_one.mp this
  have h2 : Nat.Coprime (a + b) b := by
    have hd1 : Nat.gcd (a + b) b ∣ a + b := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (a + b) b ∣ b := Nat.gcd_dvd_right _ _
    have hd1' : Nat.gcd (a + b) b ∣ b + a := by
      rw [Nat.add_comm b a]; exact hd1
    have hd3 : Nat.gcd (a + b) b ∣ a := (Nat.dvd_add_right hd2).mp hd1'
    have := Nat.dvd_gcd hd3 hd2
    rw [h.gcd_eq_one] at this
    exact Nat.dvd_one.mp this
  exact Nat.Coprime.mul_right h1 h2

theorem gcd_two_pow_sub_one (m n : ℕ) : Nat.gcd (2 ^ m - 1) (2 ^ n - 1) = 2 ^ (Nat.gcd m n) - 1 := by
  first
  | exact Nat.pow_sub_one_gcd_pow_sub_one 2 m n
  | (refine Nat.gcd.induction (P := fun m n => Nat.gcd (2 ^ m - 1) (2 ^ n - 1) = 2 ^ (Nat.gcd m n) - 1) m n ?_ ?_
     · intro n
       simp
     · intro m n hm ih
       have hr : n % m < m := Nat.mod_lt _ hm
       have hdvd : 2 ^ m - 1 ∣ 2 ^ (m * (n / m)) - 1 := by
         have := nat_sub_dvd_pow_sub_pow (2 ^ m) 1 (n / m)
         simpa [← pow_mul] using this
       obtain ⟨t, ht⟩ := hdvd
       have e1 : 2 ^ n - 1 = (2 ^ (n % m) - 1) + (2 ^ m - 1) * (2 ^ (n % m) * t) := by
         have hX : 1 ≤ 2 ^ (m * (n / m)) := Nat.one_le_two_pow
         have hY : 1 ≤ 2 ^ (n % m) := Nat.one_le_two_pow
         have h2n : 2 ^ n = 2 ^ (n % m) * 2 ^ (m * (n / m)) := by
           rw [← pow_add, Nat.mod_add_div]
         have hsub : 2 ^ (m * (n / m)) = (2 ^ m - 1) * t + 1 := by omega
         rw [h2n, hsub]
         generalize 2 ^ m - 1 = a
         generalize 2 ^ (n % m) = Y at hY ⊢
         obtain ⟨y, rfl⟩ : ∃ y, Y = y + 1 := ⟨Y - 1, by omega⟩
         have h5 : (y + 1) * (a * t + 1) = y + a * ((y + 1) * t) + 1 := by ring
         rw [h5]
         simp
       have hlt : 2 ^ (n % m) - 1 < 2 ^ m - 1 := by
         have h1 : 2 ^ (n % m) < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) hr
         have h2 : 1 ≤ 2 ^ (n % m) := Nat.one_le_two_pow
         omega
       have hmod : (2 ^ n - 1) % (2 ^ m - 1) = 2 ^ (n % m) - 1 := by
         rw [e1, Nat.add_mul_mod_self_left]
         exact Nat.mod_eq_of_lt hlt
       rw [Nat.gcd_rec (2 ^ m - 1) (2 ^ n - 1), hmod, Nat.gcd_rec m n]
       exact ih)

theorem chinese_remainder_exists (m n a b : ℕ) (h : Nat.Coprime m n) : ∃ x : ℕ, Nat.ModEq m x a ∧ Nat.ModEq n x b := by
  exact ⟨(Nat.chineseRemainder h a b).1, (Nat.chineseRemainder h a b).2⟩

theorem coprime_iff_bezout (a b : ℕ) : Nat.Coprime a b ↔ ∃ x y : ℤ, (a : ℤ) * x + (b : ℤ) * y = 1 := by
  constructor
  · intro h
    have h0 := Nat.gcd_eq_gcd_ab a b
    have h1 : ((Nat.gcd a b : ℕ) : ℤ) = 1 := by
      rw [h.gcd_eq_one]; simp
    exact ⟨Nat.gcdA a b, Nat.gcdB a b, by linarith⟩
  · rintro ⟨x, y, hxy⟩
    rw [← Nat.isCoprime_iff_coprime]
    exact ⟨x, y, by linarith⟩

theorem linear_congruence_solvable (a b : ℤ) (n : ℕ) (h : IsCoprime a (n : ℤ)) : ∃ x : ℤ, Int.ModEq n (a * x) b := by
  obtain ⟨u, v, huv⟩ := h
  refine ⟨u * b, ?_⟩
  rw [Int.modEq_iff_dvd]
  exact ⟨v * b, by linear_combination (-b) * huv⟩

theorem dvd_mul_pow_add_mul_pow_of_modEq (m x y a b n : ℕ) (h1 : m ∣ x + y) (h2 : a ≡ b [MOD m]) :
    m ∣ x * a ^ n + y * b ^ n := by
  have h := ((h2.pow n).mul_left x).add_right (y * b ^ n)
  unfold Nat.ModEq at h
  apply Nat.dvd_of_mod_eq_zero
  rw [h, ← add_mul]
  exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h1 _)

theorem seven_dvd_pow_expression (n : ℕ) : 7 ∣ 3 ^ (2 * n + 1) + 2 ^ (n + 2) := by
  have := dvd_mul_pow_add_mul_pow_of_modEq 7 3 (2 ^ 2) (3 ^ 2) 2 n (by norm_num) (by decide)
  rw [pow_succ 3 (2 * n), pow_mul 3 2 n]
  convert this using 1
  ring

theorem one_thirty_three_dvd_pow_expression (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  have := dvd_mul_pow_add_mul_pow_of_modEq 133 (11 ^ 2) 12 11 (12 ^ 2) n (by norm_num) (by decide)
  rw [pow_succ 12 (2 * n), pow_mul 12 2 n]
  convert this using 1
  ring

theorem prime_iff_two_divisors (n : ℕ) : n.Prime ↔ (Nat.divisors n).card = 2 := by
  constructor
  · intro hp
    rw [Nat.Prime.divisors hp]
    exact Finset.card_pair (by have := hp.two_le; omega)
  · intro hc
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at hc
    have hn1 : n ≠ 1 := by
      rintro rfl
      simp at hc
    have hn2 : 2 ≤ n := by omega
    have hne : (1 : ℕ) ≠ n := by omega
    have hsub : ({1, n} : Finset ℕ) ⊆ Nat.divisors n := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp [hn0]
      · simp [hn0]
    have hcard : ({1, n} : Finset ℕ).card = 2 := Finset.card_pair hne
    have heq : ({1, n} : Finset ℕ) = Nat.divisors n :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [Nat.prime_def]
    refine ⟨hn2, ?_⟩
    intro m hm
    have : m ∈ Nat.divisors n := by simp [hm, hn0]
    rw [← heq] at this
    simpa using this

theorem sum_divisors_prime_pow (p k : ℕ) (hp : p.Prime) : ∑ d ∈ Nat.divisors (p ^ k), d = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  first
  | rfl
  | simp

theorem twenty_eight_is_perfect : ∑ d ∈ Nat.properDivisors 28, d = 28 := by
  decide

theorem totient_two_mul_of_odd (n : ℕ) (h : Odd n) : Nat.totient (2 * n) = Nat.totient n := by
  obtain ⟨k, hk⟩ := h
  have hc : Nat.Coprime 2 n := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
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
  rw [Int.add_emod, pow_two, pow_two, Int.mul_emod x x, Int.mul_emod y y]
  rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
    simp [hx, hy]

theorem no_solution_sq_sub_three_sq_eq_two (x y : ℤ) : x ^ 2 - 3 * y ^ 2 ≠ 2 := by
  intro h
  have h1 : x ^ 2 % 3 = 2 := by
    have h2 : x ^ 2 = 2 + 3 * y ^ 2 := by linarith
    generalize y ^ 2 = t at h2
    generalize x ^ 2 = s at h2 ⊢
    omega
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rw [pow_two, Int.mul_emod] at h1
  rcases hx with hx | hx | hx <;> simp [hx] at h1

theorem three_dvd_sum_squares_imp (a b : ℤ) (h : 3 ∣ a ^ 2 + b ^ 2) : 3 ∣ a ∧ 3 ∣ b := by
  have h' : (a ^ 2 + b ^ 2) % 3 = 0 := Int.emod_eq_zero_of_dvd h
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rw [Int.add_emod, pow_two, pow_two, Int.mul_emod a a, Int.mul_emod b b] at h'
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    simp [ha, hb] at h' <;>
    first
    | omega
    | exact ⟨by omega, by omega⟩

theorem lcm_succ_eq_mul (n : ℕ) : Nat.lcm n (n + 1) = n * (n + 1) := by
  have hc : Nat.Coprime n (n + 1) := by
    first
    | exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
    | simp
    | (have h1 : Nat.gcd n (n+1) ∣ n := Nat.gcd_dvd_left _ _
       have h2 : Nat.gcd n (n+1) ∣ n + 1 := Nat.gcd_dvd_right _ _
       have h3 : Nat.gcd n (n+1) ∣ 1 := (Nat.dvd_add_right h1).mp h2
       exact Nat.dvd_one.mp h3)
  exact Nat.Coprime.lcm_eq_mul hc

theorem prime_exponent_of_prime_two_pow_sub_one (n : ℕ) (h : Nat.Prime (2 ^ n - 1)) : Nat.Prime n := by
  have hn1 : n ≠ 1 := by
    rintro rfl
    norm_num at h
  first
  | exact (Nat.prime_of_pow_sub_one_prime hn1 h).2
  | exact (Nat.prime_of_pow_sub_one_prime (a := 2) hn1 h).2

theorem odd_pow_four_mod_sixteen (n : ℤ) (h : Odd n) : n ^ 4 % 16 = 1 := by
  have h8 := odd_sq_mod_eight n h
  obtain ⟨m, hm⟩ : ∃ m : ℤ, n ^ 2 = 8 * m + 1 := ⟨n ^ 2 / 8, by omega⟩
  have e : n ^ 4 = 1 + 16 * (4 * m ^ 2 + m) := by
    rw [show n ^ 4 = (n ^ 2) ^ 2 by ring, hm]
    ring
  rw [e, Int.add_mul_emod_self_left]
  norm_num

theorem two_pow_prime_modeq_two (p : ℕ) (hp : p.Prime) : Nat.ModEq p (2 ^ p) 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h : ((2 ^ p : ℕ) : ZMod p) = ((2 : ℕ) : ZMod p) := by
    push_cast
    exact ZMod.pow_card (2 : ZMod p)
  first
  | exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h
  | exact (ZMod.eq_iff_modEq_nat p).mp h

end NumberTheory
