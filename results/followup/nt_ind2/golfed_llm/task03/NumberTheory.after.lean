import Mathlib

namespace NumberTheory

theorem coprime_succ_two_mul (n : ℕ) : Nat.gcd (2 * n + 1) (n + 1) = 1 := by
  rw [show 2*n+1 = n+(n+1) by omega]
  simp

theorem int_sq_mod_four (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h | h | h | h <;>
    simp [pow_two, Int.mul_emod, h]

theorem sq_mod_four_zero_or_one (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  have h := int_sq_mod_four n
  rw [← Nat.cast_pow] at h
  generalize n ^ 2 = a at h ⊢
  omega

theorem odd_sq_mod_eight (n : ℤ) (h : Odd n) : n ^ 2 % 8 = 1 := by
  obtain ⟨k, hk⟩ := h
  rw [pow_two, Int.mul_emod]
  rcases (by omega : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7) with h | h | h | h <;> simp [h]

theorem prime_sq_dvd_sq_of_dvd_sq (p a : ℕ) (hp : p.Prime) (h : p ∣ a ^ 2) : p ^ 2 ∣ a ^ 2 := pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2

theorem prime_mod_six_one_or_five (p : ℕ) (hp : p.Prime) (h : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have a := hp.eq_one_or_self_of_dvd 2
  have b := hp.eq_one_or_self_of_dvd 3
  by_cases 2 ∣ p <;> by_cases 3 ∣ p <;> simp_all <;> omega

theorem prime_triple_forces_three (p : ℕ) (h2 : p.Prime) (h4 : (p + 2).Prime) (h6 : (p + 4).Prime) : p = 3 := by
  have := h2.eq_one_or_self_of_dvd 3
  have := h4.eq_one_or_self_of_dvd 3
  have := h6.eq_one_or_self_of_dvd 3
  have := h2.two_le
  omega

theorem three_dvd_triple_product (n : ℕ) : 3 ∣ n * (n + 1) * (n + 2) := by
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;>
    simp [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, Nat.add_mod, h]

theorem int_gcd_add_mul_self (a b k : ℤ) : Int.gcd a (b + k * a) = Int.gcd a b := by simp

theorem coprime_add_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a + b) (a * b) := Nat.Coprime.mul_right (by rw [add_comm]; exact Nat.coprime_add_self_left.mpr h.symm) (Nat.coprime_add_self_left.mpr h)

theorem gcd_two_pow_sub_one (m n : ℕ) : Nat.gcd (2 ^ m - 1) (2 ^ n - 1) = 2 ^ (Nat.gcd m n) - 1 := Nat.pow_sub_one_gcd_pow_sub_one 2 m n

theorem chinese_remainder_exists (m n a b : ℕ) (h : Nat.Coprime m n) : ∃ x : ℕ, Nat.ModEq m x a ∧ Nat.ModEq n x b := ⟨_, (Nat.chineseRemainder h a b).2⟩

theorem coprime_iff_bezout (a b : ℕ) : Nat.Coprime a b ↔ ∃ x y : ℤ, (a : ℤ) * x + (b : ℤ) * y = 1 := by
  rw [← Nat.isCoprime_iff_coprime]
  simp only [IsCoprime, mul_comm]

theorem linear_congruence_solvable (a b : ℤ) (n : ℕ) (h : IsCoprime a (n : ℤ)) : ∃ x : ℤ, Int.ModEq n (a * x) b := by
  obtain ⟨u, v, h1⟩ := h
  exact ⟨u * b, Int.modEq_iff_dvd.2 ⟨b * v, by linear_combination (-b) * h1⟩⟩

theorem dvd_pow_mul_add {d u v p q n : ℕ} (h : u % d = v % d) (hd : (p + q) % d = 0) :
    d ∣ u ^ n * p + v ^ n * q := by
  rw [((Nat.ModEq.pow n h).mul_right p |>.add_right _).dvd_iff dvd_rfl, ← mul_add]
  exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hd) _

theorem seven_dvd_pow_expression (n : ℕ) : 7 ∣ 3 ^ (2 * n + 1) + 2 ^ (n + 2) := by
  rw [pow_succ 3, pow_mul 3, pow_add 2]
  exact dvd_pow_mul_add (by decide) (by decide)

theorem one_thirty_three_dvd_pow_expression (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  rw [pow_add 11, pow_succ 12, pow_mul 12, add_comm]
  exact dvd_pow_mul_add (by decide) (by decide)

theorem prime_iff_two_divisors (n : ℕ) : n.Prime ↔ (Nat.divisors n).card = 2 := by
  constructor
  · intro hp
    rw [hp.divisors]
    exact Finset.card_pair hp.one_lt.ne
  · intro h
    have hn0 : n ≠ 0 := by rintro rfl; simp at h
    have hn1 : n ≠ 1 := by rintro rfl; simp at h
    have heq : ({1, n} : Finset ℕ) = Nat.divisors n :=
      Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hn0])
        (by rw [h, Finset.card_pair (Ne.symm hn1)])
    refine Nat.prime_def.2 ⟨by omega, fun m hm => ?_⟩
    simpa [← heq] using Nat.mem_divisors.2 ⟨hm, hn0⟩

theorem sum_divisors_prime_pow (p k : ℕ) (hp : p.Prime) : ∑ d ∈ Nat.divisors (p ^ k), d = ∑ i ∈ Finset.range (k + 1), p ^ i := Nat.sum_divisors_prime_pow hp

theorem twenty_eight_is_perfect : ∑ d ∈ Nat.properDivisors 28, d = 28 := by decide

theorem totient_two_mul_of_odd (n : ℕ) (h : Odd n) : Nat.totient (2 * n) = Nat.totient n := by
  rw [Nat.totient_mul (Nat.coprime_two_left.mpr h), Nat.totient_two, one_mul]

theorem mul_dvd_of_coprime_of_dvd_of_dvd (a b c : ℕ) (h : Nat.Coprime a b) (ha : a ∣ c) (hb : b ∣ c) : a * b ∣ c := h.mul_dvd_of_dvd_of_dvd ha hb

theorem gcd_eq_of_modeq (a b n : ℕ) (h : Nat.ModEq n a b) : Nat.gcd a n = Nat.gcd b n := h.gcd_eq

theorem sum_two_squares_mod_four_ne_three (x y : ℤ) : (x ^ 2 + y ^ 2) % 4 ≠ 3 := by
  have h1 := int_sq_mod_four x
  have h2 := int_sq_mod_four y
  generalize x ^ 2 = a at *
  generalize y ^ 2 = b at *
  omega

theorem no_solution_sq_sub_three_sq_eq_two (x y : ℤ) : x ^ 2 - 3 * y ^ 2 ≠ 2 := by
  intro h
  have h2 := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at h2
  generalize (x : ZMod 3) = a, (y : ZMod 3) = b at h2
  revert a b; decide

theorem three_dvd_sum_squares_imp (a b : ℤ) (h : 3 ∣ a ^ 2 + b ^ 2) : 3 ∣ a ∧ 3 ∣ b := by
  have key : ∀ x y : ZMod 3, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  have := key a b (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + b ^ 2) 3).2 h)
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 3).1 this.1, (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).1 this.2⟩

theorem lcm_succ_eq_mul (n : ℕ) : Nat.lcm n (n + 1) = n * (n + 1) := Nat.Coprime.lcm_eq_mul (by
    first
      | exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
      | simp [Nat.Coprime])

theorem prime_exponent_of_prime_two_pow_sub_one (n : ℕ) (h : Nat.Prime (2 ^ n - 1)) : Nat.Prime n := (Nat.prime_of_pow_sub_one_prime (by rintro rfl; norm_num at h) h).2

theorem odd_pow_four_mod_sixteen (n : ℤ) (h : Odd n) : n ^ 4 % 16 = 1 := by
  obtain ⟨k, hk⟩ := h
  rcases (by omega : n % 16 = 1 ∨ n % 16 = 3 ∨ n % 16 = 5 ∨ n % 16 = 7 ∨ n % 16 = 9 ∨ n % 16 = 11 ∨ n % 16 = 13 ∨ n % 16 = 15) with h | h | h | h | h | h | h | h <;>
    simp [pow_succ, Int.mul_emod, h]

theorem two_pow_prime_modeq_two (p : ℕ) (hp : p.Prime) : Nat.ModEq p (2 ^ p) 2 := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by exact_mod_cast @ZMod.pow_card _ ⟨hp⟩ 2)

end NumberTheory
