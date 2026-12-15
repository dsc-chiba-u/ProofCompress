import Mathlib

namespace NumberTheory

theorem coprime_succ_two_mul (n : ℕ) : Nat.gcd (2 * n + 1) (n + 1) = 1 := by simp [two_mul, add_assoc, Nat.gcd_add_self_left, Nat.gcd_self_add_right]

theorem six_dvd_cube_sub_self (n : ℤ) : 6 ∣ n ^ 3 - n := by
  rw [Int.dvd_iff_emod_eq_zero]
  rcases (by omega : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5) with h | h | h | h | h | h <;>
    simp [pow_succ, Int.sub_emod, Int.mul_emod, h]

theorem sq_mod_four_zero_or_one (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h <;>
    simp [pow_succ, Nat.mul_mod, h]

theorem odd_sq_mod_eight (n : ℤ) (h : Odd n) : n ^ 2 % 8 = 1 := by
  obtain ⟨k, hk⟩ := h
  have h8 : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rw [sq, Int.mul_emod]
  rcases h8 with h | h | h | h <;> simp [h]

theorem prime_sq_dvd_sq_of_dvd_sq (p a : ℕ) (hp : p.Prime) (h : p ∣ a ^ 2) : p ^ 2 ∣ a ^ 2 := pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2

theorem prime_mod_six_one_or_five (p : ℕ) (hp : p.Prime) (h : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have := hp.eq_one_or_self_of_dvd 2
  have := hp.eq_one_or_self_of_dvd 3
  omega

theorem prime_triple_forces_three (p : ℕ) (h2 : p.Prime) (h4 : (p + 2).Prime) (h6 : (p + 4).Prime) : p = 3 := by
  have := h2.two_le
  have := h2.eq_one_or_self_of_dvd 3
  have := h4.eq_one_or_self_of_dvd 3
  have := h6.eq_one_or_self_of_dvd 3
  omega

theorem three_dvd_triple_product (n : ℕ) : 3 ∣ n * (n + 1) * (n + 2) := by
  rcases (by omega : 3 ∣ n ∨ 3 ∣ n + 1 ∨ 3 ∣ n + 2) with h | h | h
  · exact (h.mul_right _).mul_right _
  · exact (h.mul_left _).mul_right _
  · exact h.mul_left _

theorem int_gcd_add_mul_self (a b k : ℤ) : Int.gcd a (b + k * a) = Int.gcd a b := by simp

theorem coprime_add_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a + b) (a * b) := Nat.Coprime.mul_right (Nat.coprime_self_add_left.2 h.symm) (Nat.coprime_add_self_left.2 h)

theorem gcd_two_pow_sub_one (m n : ℕ) : Nat.gcd (2 ^ m - 1) (2 ^ n - 1) = 2 ^ (Nat.gcd m n) - 1 := Nat.pow_sub_one_gcd_pow_sub_one 2 m n

theorem chinese_remainder_exists (m n a b : ℕ) (h : Nat.Coprime m n) : ∃ x : ℕ, Nat.ModEq m x a ∧ Nat.ModEq n x b := ⟨_, (Nat.chineseRemainder h a b).2⟩

theorem coprime_iff_bezout (a b : ℕ) : Nat.Coprime a b ↔ ∃ x y : ℤ, (a : ℤ) * x + (b : ℤ) * y = 1 := by
  rw [← Nat.isCoprime_iff_coprime]
  constructor <;> rintro ⟨x, y, h⟩ <;> exact ⟨x, y, by linarith⟩

theorem linear_congruence_solvable (a b : ℤ) (n : ℕ) (h : IsCoprime a (n : ℤ)) : ∃ x : ℤ, Int.ModEq n (a * x) b := let ⟨u, v, huv⟩ := h; ⟨u * b, Int.modEq_iff_dvd.2 ⟨v * b, by linear_combination (-b) * huv⟩⟩

theorem seven_dvd_pow_expression (n : ℕ) : 7 ∣ 3 ^ (2 * n + 1) + 2 ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, show k + 1 + 2 = k + 2 + 1 by ring,
      pow_succ 3, pow_succ 3, pow_succ 2]
    omega

theorem one_thirty_three_dvd_pow_expression (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [show 11 ^ (k + 1 + 2) = 11 * 11 ^ (k + 2) by ring,
      show 12 ^ (2 * (k + 1) + 1) = 144 * 12 ^ (2 * k + 1) by ring]
    omega

theorem prime_iff_two_divisors (n : ℕ) : n.Prime ↔ (Nat.divisors n).card = 2 := by
  constructor
  · intro hp
    rw [hp.divisors]
    exact Finset.card_pair hp.one_lt.ne
  · intro hc
    have hn0 : n ≠ 0 := by rintro rfl; simp at hc
    have hn1 : n ≠ 1 := by rintro rfl; simp at hc
    have heq : ({1, n} : Finset ℕ) = Nat.divisors n :=
      Finset.eq_of_subset_of_card_le
        (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp [hn0])
        (by rw [hc, Finset.card_pair (Ne.symm hn1)])
    refine Nat.prime_def.2 ⟨by omega, fun m hm => ?_⟩
    have : m ∈ Nat.divisors n := by simp [hm, hn0]
    rw [← heq] at this
    simpa using this

theorem sum_divisors_prime_pow (p k : ℕ) (hp : p.Prime) : ∑ d ∈ Nat.divisors (p ^ k), d = ∑ i ∈ Finset.range (k + 1), p ^ i := Nat.sum_divisors_prime_pow hp

theorem twenty_eight_is_perfect : ∑ d ∈ Nat.properDivisors 28, d = 28 := rfl

theorem totient_two_mul_of_odd (n : ℕ) (h : Odd n) : Nat.totient (2 * n) = Nat.totient n := by rw [Nat.totient_mul (Nat.coprime_two_left.2 h), Nat.totient_two, one_mul]

theorem mul_dvd_of_coprime_of_dvd_of_dvd (a b c : ℕ) (h : Nat.Coprime a b) (ha : a ∣ c) (hb : b ∣ c) : a * b ∣ c := h.mul_dvd_of_dvd_of_dvd ha hb

theorem gcd_eq_of_modeq (a b n : ℕ) (h : Nat.ModEq n a b) : Nat.gcd a n = Nat.gcd b n := h.gcd_eq

theorem sum_two_squares_mod_four_ne_three (x y : ℤ) : (x ^ 2 + y ^ 2) % 4 ≠ 3 := by
  rw [Int.add_emod, pow_two, pow_two, Int.mul_emod x x, Int.mul_emod y y]
  rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h | h | h | h <;>
  rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with g | g | g | g <;>
    simp [*]

theorem no_solution_sq_sub_three_sq_eq_two (x y : ℤ) : x ^ 2 - 3 * y ^ 2 ≠ 2 := by
  intro h
  have h1 : x ^ 2 % 3 = 2 := by omega
  rw [pow_two, Int.mul_emod] at h1
  rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with hx | hx | hx <;> simp [hx] at h1

theorem three_dvd_sum_squares_imp (a b : ℤ) (h : 3 ∣ a ^ 2 + b ^ 2) : 3 ∣ a ∧ 3 ∣ b := by
  have h' : (a ^ 2 + b ^ 2) % 3 = 0 := Int.emod_eq_zero_of_dvd h
  rw [Int.add_emod, pow_two, pow_two, Int.mul_emod a a, Int.mul_emod b b] at h'
  rcases (by omega : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2) with ha | ha | ha <;>
    rcases (by omega : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2) with hb | hb | hb <;>
    simp [ha, hb] at h' <;>
    exact ⟨by omega, by omega⟩

theorem lcm_succ_eq_mul (n : ℕ) : Nat.lcm n (n + 1) = n * (n + 1) := Nat.Coprime.lcm_eq_mul (by simp)

theorem prime_exponent_of_prime_two_pow_sub_one (n : ℕ) (h : Nat.Prime (2 ^ n - 1)) : Nat.Prime n := (Nat.prime_of_pow_sub_one_prime (by rintro rfl; norm_num at h) h).2

theorem odd_pow_four_mod_sixteen (n : ℤ) (h : Odd n) : n ^ 4 % 16 = 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, n ^ 2 = 8 * m + 1 := ⟨n ^ 2 / 8, by have := odd_sq_mod_eight n h; omega⟩
  rw [show n ^ 4 = 1 + 16 * (4 * m ^ 2 + m) by linear_combination (n ^ 2 + 8 * m + 1) * hm]
  omega

theorem two_pow_prime_modeq_two (p : ℕ) (hp : p.Prime) : Nat.ModEq p (2 ^ p) 2 := by
  have := Fact.mk hp
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact ZMod.pow_card _)

end NumberTheory
