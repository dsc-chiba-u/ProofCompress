import Mathlib

namespace NumberTheory

theorem coprime_succ_two_mul (n : ℕ) : Nat.gcd (2 * n + 1) (n + 1) = 1 := by
  have h1 : Nat.gcd (2 * n + 1) (n + 1) ∣ 2 * n + 1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (2 * n + 1) (n + 1) ∣ n + 1 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (2 * n + 1) (n + 1) ∣ 2 * (n + 1) := Dvd.dvd.mul_left h2 2
  have h5 : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
  rw [h5] at h3
  have h4 : Nat.gcd (2 * n + 1) (n + 1) ∣ 1 := (Nat.dvd_add_right h1).mp h3
  exact Nat.dvd_one.mp h4

theorem six_dvd_cube_sub_self (n : ℤ) : 6 ∣ n ^ 3 - n := by
  rw [Int.dvd_iff_emod_eq_zero]
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;>
    simp [pow_succ, Int.sub_emod, Int.mul_emod, h]

theorem sq_mod_four_zero_or_one (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h <;>
    simp [pow_succ, Nat.mul_mod, h]

theorem odd_sq_mod_eight (n : ℤ) (h : Odd n) : n ^ 2 % 8 = 1 := by
  obtain ⟨k, hk⟩ := h
  have h8 : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rcases h8 with h | h | h | h <;>
    simp [pow_succ, Int.mul_emod, h]

theorem prime_sq_dvd_sq_of_dvd_sq (p a : ℕ) (hp : p.Prime) (h : p ∣ a ^ 2) : p ^ 2 ∣ a ^ 2 := by
  have h1 : p ∣ a := hp.dvd_of_dvd_pow h
  exact pow_dvd_pow_of_dvd h1 2

theorem prime_mod_six_one_or_five (p : ℕ) (hp : p.Prime) (h : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ (2 ∣ p) := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd 2 hd with h' | h' <;> omega
  have h3 : ¬ (3 ∣ p) := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd 3 hd with h' | h' <;> omega
  omega

theorem prime_triple_forces_three (p : ℕ) (h2 : p.Prime) (h4 : (p + 2).Prime) (h6 : (p + 4).Prime) : p = 3 := by
  have hp2 := h2.two_le
  have h : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h with h | h | h
  · have h3 : 3 ∣ p := by omega
    rcases h2.eq_one_or_self_of_dvd 3 h3 with h' | h' <;> omega
  · have h3 : 3 ∣ p + 2 := by omega
    rcases h4.eq_one_or_self_of_dvd 3 h3 with h' | h' <;> omega
  · have h3 : 3 ∣ p + 4 := by omega
    rcases h6.eq_one_or_self_of_dvd 3 h3 with h' | h' <;> omega

theorem three_dvd_triple_product (n : ℕ) : 3 ∣ n * (n + 1) * (n + 2) := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h
  · have h3 : 3 ∣ n := by omega
    exact (h3.mul_right (n + 1)).mul_right (n + 2)
  · have h3 : 3 ∣ n + 2 := by omega
    exact Dvd.dvd.mul_left h3 _
  · have h3 : 3 ∣ n + 1 := by omega
    exact (Dvd.dvd.mul_left h3 n).mul_right (n + 2)

theorem int_gcd_add_mul_self (a b k : ℤ) : Int.gcd a (b + k * a) = Int.gcd a b := by
  apply Nat.dvd_antisymm
  · have h1 : ((Int.gcd a (b + k * a) : ℕ) : ℤ) ∣ a := Int.gcd_dvd_left ..
    have h2 : ((Int.gcd a (b + k * a) : ℕ) : ℤ) ∣ b + k * a := Int.gcd_dvd_right ..
    have h3 := dvd_sub h2 (dvd_mul_of_dvd_right h1 k)
    have h4 : b + k * a - k * a = b := by ring
    rw [h4] at h3
    exact Int.dvd_gcd h1 h3
  · have h1 : ((Int.gcd a b : ℕ) : ℤ) ∣ a := Int.gcd_dvd_left ..
    have h2 : ((Int.gcd a b : ℕ) : ℤ) ∣ b := Int.gcd_dvd_right ..
    exact Int.dvd_gcd h1 (dvd_add h2 (dvd_mul_of_dvd_right h1 k))

theorem coprime_add_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a + b) (a * b) := by
  have ha : Nat.Coprime (a + b) a := by
    have h1 : Nat.gcd (a + b) a ∣ a + b := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (a + b) a ∣ a := Nat.gcd_dvd_right _ _
    have h3 : Nat.gcd (a + b) a ∣ b := (Nat.dvd_add_right h2).mp h1
    have h4 : Nat.gcd (a + b) a ∣ Nat.gcd a b := Nat.dvd_gcd h2 h3
    rw [Nat.Coprime.gcd_eq_one h] at h4
    exact Nat.dvd_one.mp h4
  have hb : Nat.Coprime (a + b) b := by
    have h1 : Nat.gcd (a + b) b ∣ a + b := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (a + b) b ∣ b := Nat.gcd_dvd_right _ _
    have h3 : Nat.gcd (a + b) b ∣ a := (Nat.dvd_add_left h2).mp h1
    have h4 : Nat.gcd (a + b) b ∣ Nat.gcd a b := Nat.dvd_gcd h3 h2
    rw [Nat.Coprime.gcd_eq_one h] at h4
    exact Nat.dvd_one.mp h4
  exact Nat.Coprime.mul_right ha hb

theorem gcd_two_pow_sub_one (m n : ℕ) : Nat.gcd (2 ^ m - 1) (2 ^ n - 1) = 2 ^ (Nat.gcd m n) - 1 := by
  have aux : ∀ A B : ℕ, 1 ≤ A → 1 ≤ B → A * B - 1 = (A - 1) * B + (B - 1) := by
    intro A B hA hB
    obtain ⟨a, rfl⟩ : ∃ a, A = a + 1 := ⟨A - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
    have h : (a + 1) * (b + 1) = a * (b + 1) + b + 1 := by ring
    rw [h]
    simp
  have hd : ∀ A k : ℕ, 1 ≤ A → A - 1 ∣ A ^ k - 1 := by
    intro A k hA
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : 1 ≤ A ^ k := Nat.pow_pos hA
      rw [pow_succ, aux (A ^ k) A hk hA]
      exact dvd_add (Dvd.dvd.mul_right ih _) dvd_rfl
  induction m, n using Nat.gcd.induction with
  | H0 n => simp
  | H1 m n hm ih =>
    have e1 : Nat.gcd m n = Nat.gcd (n % m) m := Nat.gcd_rec m n
    rw [e1, ← ih, Nat.gcd_comm (2 ^ (n % m) - 1)]
    have hdx : 2 ^ m - 1 ∣ 2 ^ (m * (n / m)) - 1 := by
      rw [pow_mul]
      exact hd (2 ^ m) (n / m) (Nat.two_pow_pos _)
    have hn : 2 ^ n - 1 = (2 ^ (m * (n / m)) - 1) * 2 ^ (n % m) + (2 ^ (n % m) - 1) := by
      have e : 2 ^ n = 2 ^ (m * (n / m)) * 2 ^ (n % m) := by
        rw [← pow_add, Nat.div_add_mod]
      have hA : 1 ≤ 2 ^ (m * (n / m)) := Nat.two_pow_pos _
      have hB : 1 ≤ 2 ^ (n % m) := Nat.two_pow_pos _
      rw [e]
      exact aux _ _ hA hB
    rw [hn]
    apply Nat.dvd_antisymm
    · have h : Nat.gcd (2 ^ m - 1) ((2 ^ (m * (n / m)) - 1) * 2 ^ (n % m) + (2 ^ (n % m) - 1)) ∣ (2 ^ (m * (n / m)) - 1) * 2 ^ (n % m) :=
        Dvd.dvd.mul_right (dvd_trans (Nat.gcd_dvd_left _ _) hdx) _
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.dvd_add_right h).mp (Nat.gcd_dvd_right _ _))
    · have h : Nat.gcd (2 ^ m - 1) (2 ^ (n % m) - 1) ∣ (2 ^ (m * (n / m)) - 1) * 2 ^ (n % m) :=
        Dvd.dvd.mul_right (dvd_trans (Nat.gcd_dvd_left _ _) hdx) _
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_add h (Nat.gcd_dvd_right _ _))

theorem chinese_remainder_exists (m n a b : ℕ) (h : Nat.Coprime m n) : ∃ x : ℕ, Nat.ModEq m x a ∧ Nat.ModEq n x b := by
  exact ⟨(Nat.chineseRemainder h a b).1, (Nat.chineseRemainder h a b).2⟩

theorem coprime_iff_bezout (a b : ℕ) : Nat.Coprime a b ↔ ∃ x y : ℤ, (a : ℤ) * x + (b : ℤ) * y = 1 := by
  constructor
  · intro h
    refine ⟨Nat.gcdA a b, Nat.gcdB a b, ?_⟩
    have h' : Nat.gcd a b = 1 := h
    have := Nat.gcd_eq_gcd_ab a b
    rw [h'] at this
    simpa using this.symm
  · rintro ⟨x, y, hxy⟩
    show Nat.gcd a b = 1
    have h1 : ((Nat.gcd a b : ℕ) : ℤ) ∣ (a : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a b)
    have h2 : ((Nat.gcd a b : ℕ) : ℤ) ∣ (b : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a b)
    have h3 : ((Nat.gcd a b : ℕ) : ℤ) ∣ 1 := by
      rw [← hxy]
      exact dvd_add (dvd_mul_of_dvd_left h1 x) (dvd_mul_of_dvd_left h2 y)
    have h4 : Nat.gcd a b ∣ 1 := by exact_mod_cast h3
    exact Nat.dvd_one.mp h4

theorem linear_congruence_solvable (a b : ℤ) (n : ℕ) (h : IsCoprime a (n : ℤ)) : ∃ x : ℤ, Int.ModEq n (a * x) b := by
  obtain ⟨u, v, huv⟩ := h
  refine ⟨u * b, ?_⟩
  rw [Int.modEq_iff_dvd]
  exact ⟨b * v, by linear_combination (-b) * huv⟩

theorem dvd_mul_pow_add_mul_pow_of_modEq (d a b x y n : ℕ) (h : a ≡ b [MOD d]) (hxy : d ∣ x + y) :
    d ∣ x * a ^ n + y * b ^ n := by
  have : x * a ^ n + y * b ^ n ≡ (x + y) * b ^ n [MOD d] := by
    rw [add_mul]; exact ((h.pow n).mul_left x).add_right _
  exact Nat.modEq_zero_iff_dvd.1 (this.trans (Nat.modEq_zero_iff_dvd.2 (dvd_mul_of_dvd_left hxy _)))

theorem seven_dvd_pow_expression (n : ℕ) : 7 ∣ 3 ^ (2 * n + 1) + 2 ^ (n + 2) := by
  have := dvd_mul_pow_add_mul_pow_of_modEq 7 (3^2) 2 3 (2^2) n (by decide) (by norm_num)
  rw [← pow_mul] at this
  convert this using 1
  ring

theorem one_thirty_three_dvd_pow_expression (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  have := dvd_mul_pow_add_mul_pow_of_modEq 133 11 (12^2) (11^2) 12 n (by decide) (by norm_num)
  rw [← pow_mul] at this
  convert this using 1
  ring

theorem prime_iff_two_divisors (n : ℕ) : n.Prime ↔ (Nat.divisors n).card = 2 := by
  constructor
  · intro hp
    rw [hp.divisors]
    exact Finset.card_pair hp.one_lt.ne
  · intro h
    have h0 : n ≠ 0 := by
      rintro rfl
      simp at h
    have h1 : n ≠ 1 := by
      rintro rfl
      simp at h
    have hsub : ({1, n} : Finset ℕ) ⊆ Nat.divisors n := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.mem_divisors.mpr ⟨one_dvd _, h0⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_rfl, h0⟩
    have hc : ({1, n} : Finset ℕ).card = 2 := Finset.card_pair (Ne.symm h1)
    have heq : ({1, n} : Finset ℕ) = Nat.divisors n :=
      Finset.eq_of_subset_of_card_le hsub (by rw [h, hc])
    rw [Nat.prime_def]
    refine ⟨by omega, ?_⟩
    intro m hm
    have : m ∈ Nat.divisors n := Nat.mem_divisors.mpr ⟨hm, h0⟩
    rw [← heq] at this
    simpa using this

theorem sum_divisors_prime_pow (p k : ℕ) (hp : p.Prime) : ∑ d ∈ Nat.divisors (p ^ k), d = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

theorem twenty_eight_is_perfect : ∑ d ∈ Nat.properDivisors 28, d = 28 := by decide

theorem totient_two_mul_of_odd (n : ℕ) (h : Odd n) : Nat.totient (2 * n) = Nat.totient n := by
  have hn : ¬ 2 ∣ n := by
    have := Nat.odd_iff.mp h
    omega
  have hc : Nat.Coprime 2 n := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hn
  rw [Nat.totient_mul hc, Nat.totient_two, one_mul]

theorem mul_dvd_of_coprime_of_dvd_of_dvd (a b c : ℕ) (h : Nat.Coprime a b) (ha : a ∣ c) (hb : b ∣ c) : a * b ∣ c := by
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd h ha hb

theorem gcd_eq_of_modeq (a b n : ℕ) (h : Nat.ModEq n a b) : Nat.gcd a n = Nat.gcd b n := by
  have h' : a % n = b % n := h
  rw [Nat.gcd_comm a n, Nat.gcd_comm b n, Nat.gcd_rec n a, Nat.gcd_rec n b, h']

theorem sum_two_squares_mod_four_ne_three (x y : ℤ) : (x ^ 2 + y ^ 2) % 4 ≠ 3 := by
  have key : ∀ z : ℤ, z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := by
    intro z
    have h : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
    rcases h with h | h | h | h <;>
      simp [pow_succ, Int.mul_emod, h]
  have hx := key x
  have hy := key y
  omega

theorem no_solution_sq_sub_three_sq_eq_two (x y : ℤ) : x ^ 2 - 3 * y ^ 2 ≠ 2 := by
  intro h
  have key : x ^ 2 % 3 = 0 ∨ x ^ 2 % 3 = 1 := by
    have h3 : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases h3 with h3 | h3 | h3 <;>
      simp [pow_succ, Int.mul_emod, h3]
  omega

theorem three_dvd_sum_squares_imp (a b : ℤ) (h : 3 ∣ a ^ 2 + b ^ 2) : 3 ∣ a ∧ 3 ∣ b := by
  have key : ∀ z : ℤ, (z % 3 = 0 ∧ z ^ 2 % 3 = 0) ∨ (z % 3 ≠ 0 ∧ z ^ 2 % 3 = 1) := by
    intro z
    have h3 : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
    rcases h3 with h3 | h3 | h3 <;>
      simp [pow_succ, Int.mul_emod, h3]
  have ha := key a
  have hb := key b
  omega

theorem lcm_succ_eq_mul (n : ℕ) : Nat.lcm n (n + 1) = n * (n + 1) := by
  have hc : Nat.Coprime n (n + 1) := by
    have h1 : Nat.gcd n (n + 1) ∣ n := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd n (n + 1) ∣ n + 1 := Nat.gcd_dvd_right _ _
    have h3 : Nat.gcd n (n + 1) ∣ 1 := (Nat.dvd_add_right h1).mp h2
    exact Nat.dvd_one.mp h3
  exact Nat.Coprime.lcm_eq_mul hc

theorem prime_exponent_of_prime_two_pow_sub_one (n : ℕ) (h : Nat.Prime (2 ^ n - 1)) : Nat.Prime n := by
  have hn1 : n ≠ 1 := by
    rintro rfl
    norm_num at h
  exact (Nat.prime_of_pow_sub_one_prime hn1 h).2

theorem odd_pow_four_mod_sixteen (n : ℤ) (h : Odd n) : n ^ 4 % 16 = 1 := by
  obtain ⟨k, hk⟩ := h
  have h8 : n % 16 = 1 ∨ n % 16 = 3 ∨ n % 16 = 5 ∨ n % 16 = 7 ∨ n % 16 = 9 ∨ n % 16 = 11 ∨ n % 16 = 13 ∨ n % 16 = 15 := by omega
  rcases h8 with h | h | h | h | h | h | h | h <;>
    simp [pow_succ, Int.mul_emod, h]

theorem two_pow_prime_modeq_two (p : ℕ) (hp : p.Prime) : Nat.ModEq p (2 ^ p) 2 := by
  haveI := Fact.mk hp
  have h : ((2 ^ p : ℕ) : ZMod p) = ((2 : ℕ) : ZMod p) := by
    push_cast
    exact ZMod.pow_card 2
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h

end NumberTheory
