import Mathlib

namespace NumberTheory

theorem coprime_succ_two_mul (n : ℕ) : Nat.gcd (2 * n + 1) (n + 1) = 1 := by
  have h1 : Nat.gcd (2*n+1) (n+1) ∣ 2*n+1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (2*n+1) (n+1) ∣ n+1 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (2*n+1) (n+1) ∣ 2*(n+1) := Dvd.dvd.mul_left h2 2
  have h4 : 2*(n+1) = (2*n+1)+1 := by ring
  rw [h4] at h3
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h1).mp h3)

theorem sq_mod_four_zero_or_one (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  have h2 : n ^ 2 % 4 = (n % 4) ^ 2 % 4 := Nat.pow_mod n 2 4
  have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rw [h2]
  rcases this with h | h | h | h <;> rw [h] <;> norm_num

theorem odd_sq_mod_eight (n : ℤ) (h : Odd n) : n ^ 2 % 8 = 1 := by
  obtain ⟨k, hk⟩ := h
  have h8 : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rw [pow_two, Int.mul_emod]
  rcases h8 with h | h | h | h <;> rw [h] <;> norm_num

theorem prime_sq_dvd_sq_of_dvd_sq (p a : ℕ) (hp : p.Prime) (h : p ∣ a ^ 2) : p ^ 2 ∣ a ^ 2 := by
  have h1 : p ∣ a := hp.dvd_of_dvd_pow h
  exact pow_dvd_pow_of_dvd h1 2

theorem prime_mod_six_one_or_five (p : ℕ) (hp : p.Prime) (h : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : p % 2 = 1 := by
    by_contra hc
    have hd : 2 ∣ p := by omega
    have := hp.eq_one_or_self_of_dvd 2 hd
    omega
  have h3 : p % 3 ≠ 0 := by
    intro hc
    have hd : 3 ∣ p := by omega
    have := hp.eq_one_or_self_of_dvd 3 hd
    omega
  omega

theorem prime_triple_forces_three (p : ℕ) (h2 : p.Prime) (h4 : (p + 2).Prime) (h6 : (p + 4).Prime) : p = 3 := by
  have h2le := h2.two_le
  have h : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h with h | h | h
  · have hd : 3 ∣ p := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h2).mp hd
    omega
  · have hd : 3 ∣ p + 2 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h4).mp hd
    omega
  · have hd : 3 ∣ p + 4 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h6).mp hd
    omega

theorem three_dvd_triple_product (n : ℕ) : 3 ∣ n * (n + 1) * (n + 2) := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h
  · have h3 : 3 ∣ n := by omega
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h3 _) _
  · have h3 : 3 ∣ n + 2 := by omega
    exact Dvd.dvd.mul_left h3 _
  · have h3 : 3 ∣ n + 1 := by omega
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left h3 n) (n+2)

theorem int_gcd_add_mul_self (a b k : ℤ) : Int.gcd a (b + k * a) = Int.gcd a b := by
  first
  | exact Int.gcd_add_mul_right_right a b k
  | simp
  | (rw [add_comm]; simp)

theorem coprime_add_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a + b) (a * b) := by
  have h1 : Nat.Coprime (a + b) a := by
    first
      | (rw [add_comm]; exact Nat.coprime_add_self_left.mpr h.symm)
      | (simpa [Nat.coprime_comm, add_comm] using h)
      | (simp [Nat.Coprime, Nat.gcd_comm] at h ⊢; exact h)
  have h2 : Nat.Coprime (a + b) b := by
    first
      | exact Nat.coprime_add_self_left.mpr h
      | (simpa using h)
      | (simp [Nat.Coprime] at h ⊢; exact h)
  exact Nat.Coprime.mul_right h1 h2

theorem gcd_two_pow_sub_one (m n : ℕ) : Nat.gcd (2 ^ m - 1) (2 ^ n - 1) = 2 ^ (Nat.gcd m n) - 1 := by
  induction m, n using Nat.gcd.induction with
  | H0 n => simp
  | H1 m n hm ih =>
    rw [Nat.gcd_rec m n, ← ih]
    have hr : n % m < m := Nat.mod_lt n hm
    have hn : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
    have hdvd : ∀ k : ℕ, 2 ^ m - 1 ∣ 2 ^ (m * k) - 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        have e : 2 ^ (m * (k + 1)) - 1 = 2 ^ m * (2 ^ (m * k) - 1) + (2 ^ m - 1) := by
          have hA : 1 ≤ 2 ^ (m * k) := Nat.one_le_two_pow
          have hC : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          rw [show m * (k + 1) = m * k + m by ring, pow_add]
          generalize 2 ^ (m * k) = A at hA ⊢
          generalize 2 ^ m = C at hC ⊢
          obtain ⟨a, rfl⟩ : ∃ a, A = a + 1 := ⟨A - 1, by omega⟩
          obtain ⟨c, rfl⟩ : ∃ c, C = c + 1 := ⟨C - 1, by omega⟩
          have h3 : (a + 1) * (c + 1) = (c + 1) * a + c + 1 := by ring
          rw [h3]
          simp
        rw [e]
        exact dvd_add (Dvd.dvd.mul_left ihk _) dvd_rfl
    obtain ⟨k, hk⟩ := hdvd (n / m)
    have hA : 1 ≤ 2 ^ (m * (n / m)) := Nat.one_le_two_pow
    have hB : 1 ≤ 2 ^ (n % m) := Nat.one_le_two_pow
    have h1 : 2 ^ n - 1 = (2 ^ m - 1) * (2 ^ (n % m) * k) + (2 ^ (n % m) - 1) := by
      have e : 2 ^ n = 2 ^ (m * (n / m)) * 2 ^ (n % m) := by
        rw [← pow_add, ← hn]
      have h2 : (2 ^ m - 1) * (2 ^ (n % m) * k) = 2 ^ (n % m) * (2 ^ (m * (n / m)) - 1) := by
        rw [hk]; ring
      rw [h2, e]
      generalize 2 ^ (m * (n / m)) = A at hA ⊢
      generalize 2 ^ (n % m) = B at hB ⊢
      obtain ⟨a, ha⟩ : ∃ a, A = a + 1 := ⟨A - 1, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
      subst ha
      subst hb
      rw [show (a + 1) * (b + 1) = (b + 1) * a + b + 1 by ring]
      simp
    have key : (2 ^ n - 1) % (2 ^ m - 1) = 2 ^ (n % m) - 1 := by
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt]
      have : 2 ^ (n % m) < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) hr
      omega
    rw [Nat.gcd_rec (2 ^ m - 1) (2 ^ n - 1), key]

theorem chinese_remainder_exists (m n a b : ℕ) (h : Nat.Coprime m n) : ∃ x : ℕ, Nat.ModEq m x a ∧ Nat.ModEq n x b := by
  exact ⟨(Nat.chineseRemainder h a b).1, (Nat.chineseRemainder h a b).2⟩

theorem coprime_iff_bezout (a b : ℕ) : Nat.Coprime a b ↔ ∃ x y : ℤ, (a : ℤ) * x + (b : ℤ) * y = 1 := by
  constructor
  · intro h
    refine ⟨Nat.gcdA a b, Nat.gcdB a b, ?_⟩
    have h1 : Nat.gcd a b = 1 := h
    have := Nat.gcd_eq_gcd_ab a b
    rw [h1] at this
    simpa using this.symm
  · rintro ⟨x, y, hxy⟩
    rw [← Nat.isCoprime_iff_coprime]
    exact ⟨x, y, by linarith⟩

theorem linear_congruence_solvable (a b : ℤ) (n : ℕ) (h : IsCoprime a (n : ℤ)) : ∃ x : ℤ, Int.ModEq n (a * x) b := by
  obtain ⟨u, v, h1⟩ := h
  refine ⟨u * b, ?_⟩
  rw [Int.modEq_iff_dvd]
  exact ⟨b * v, by linear_combination (-b) * h1⟩

theorem seven_dvd_pow_expression (n : ℕ) : 7 ∣ 3 ^ (2 * n + 1) + 2 ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : 3^(2*(n+1)+1) = 9 * 3^(2*n+1) := by ring
    have h2 : 2^(n+1+2) = 2 * 2^(n+2) := by ring
    rw [h1, h2]
    generalize 3^(2*n+1) = a at *
    generalize 2^(n+2) = b at *
    omega

theorem one_thirty_three_dvd_pow_expression (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : 11 ^ (n + 1 + 2) + 12 ^ (2 * (n + 1) + 1)
        = 11 * 11 ^ (n + 2) + 144 * 12 ^ (2 * n + 1) := by ring
    rw [h1]
    generalize 11 ^ (n + 2) = a at *
    generalize 12 ^ (2 * n + 1) = b at *
    omega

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
    have hsub : ({1, n} : Finset ℕ) ⊆ Nat.divisors n := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with ha | ha <;> rw [ha] <;> simp [hn0]
    have heq : ({1, n} : Finset ℕ) = Nat.divisors n :=
      Finset.eq_of_subset_of_card_le hsub (by rw [h, Finset.card_pair (Ne.symm hn1)])
    rw [Nat.prime_def]
    refine ⟨by omega, ?_⟩
    intro m hm
    have hmm : m ∈ Nat.divisors n := Nat.mem_divisors.2 ⟨hm, hn0⟩
    rw [← heq] at hmm
    simpa using hmm

theorem sum_divisors_prime_pow (p k : ℕ) (hp : p.Prime) : ∑ d ∈ Nat.divisors (p ^ k), d = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  first | rfl | simp

theorem twenty_eight_is_perfect : ∑ d ∈ Nat.properDivisors 28, d = 28 := by
  first
  | decide
  | rfl
  | simp [Nat.properDivisors]
  | norm_num [Nat.properDivisors, Finset.sum_filter]

theorem totient_two_mul_of_odd (n : ℕ) (h : Odd n) : Nat.totient (2 * n) = Nat.totient n := by
  have hc : Nat.Coprime 2 n := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    have := Nat.odd_iff.mp h
    omega
  rw [Nat.totient_mul hc, Nat.totient_two, one_mul]

theorem mul_dvd_of_coprime_of_dvd_of_dvd (a b c : ℕ) (h : Nat.Coprime a b) (ha : a ∣ c) (hb : b ∣ c) : a * b ∣ c := by
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd h ha hb

theorem gcd_eq_of_modeq (a b n : ℕ) (h : Nat.ModEq n a b) : Nat.gcd a n = Nat.gcd b n := by
  have h' : a % n = b % n := h
  rw [Nat.gcd_comm a n, Nat.gcd_comm b n, Nat.gcd_rec n a, Nat.gcd_rec n b, h']

theorem sum_two_squares_mod_four_ne_three (x y : ℤ) : (x ^ 2 + y ^ 2) % 4 ≠ 3 := by
  have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  have hy : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
  rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, hx, hy]

theorem no_solution_sq_sub_three_sq_eq_two (x y : ℤ) : x ^ 2 - 3 * y ^ 2 ≠ 2 := by
  intro h
  have h2 : ((x^2 - 3*y^2 : ℤ) : ZMod 3) = ((2:ℤ) : ZMod 3) := by rw [h]
  push_cast at h2
  generalize (x : ZMod 3) = a at h2
  generalize (y : ZMod 3) = b at h2
  revert a b
  decide

theorem three_dvd_sum_squares_imp (a b : ℤ) (h : 3 ∣ a ^ 2 + b ^ 2) : 3 ∣ a ∧ 3 ∣ b := by
  have key : ∀ x y : ZMod 3, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  have h' : ((a : ZMod 3)) ^ 2 + (b : ZMod 3) ^ 2 = 0 := by
    have h0 : ((3 : ℕ) : ℤ) ∣ a ^ 2 + b ^ 2 := by exact_mod_cast h
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + b ^ 2) 3).mpr h0
    push_cast at this
    exact this
  obtain ⟨h1, h2⟩ := key _ _ h'
  constructor
  · have := (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp h1
    exact_mod_cast this
  · have := (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mp h2
    exact_mod_cast this

theorem lcm_succ_eq_mul (n : ℕ) : Nat.lcm n (n + 1) = n * (n + 1) := by
  have h : Nat.Coprime n (n + 1) := by
    first
      | exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
      | simp [Nat.Coprime]
      | (show Nat.gcd n (n+1) = 1
         rw [Nat.gcd_comm, Nat.gcd_succ]
         simp)
  exact Nat.Coprime.lcm_eq_mul h

theorem prime_exponent_of_prime_two_pow_sub_one (n : ℕ) (h : Nat.Prime (2 ^ n - 1)) : Nat.Prime n := by
  have hn : n ≠ 1 := by
    rintro rfl
    norm_num at h
  first
    | exact (Nat.prime_of_pow_sub_one_prime hn h).2
    | exact (Nat.prime_of_pow_sub_one_prime h hn).2

theorem odd_pow_four_mod_sixteen (n : ℤ) (h : Odd n) : n ^ 4 % 16 = 1 := by
  obtain ⟨k, hk⟩ := h
  have h16 : n % 16 = 1 ∨ n % 16 = 3 ∨ n % 16 = 5 ∨ n % 16 = 7 ∨ n % 16 = 9 ∨ n % 16 = 11 ∨ n % 16 = 13 ∨ n % 16 = 15 := by
    omega
  rcases h16 with h | h | h | h | h | h | h | h <;>
    simp [pow_succ, Int.mul_emod, h]

theorem two_pow_prime_modeq_two (p : ℕ) (hp : p.Prime) : Nat.ModEq p (2 ^ p) 2 := by
  haveI := Fact.mk hp
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  exact ZMod.pow_card (2 : ZMod p)

end NumberTheory
