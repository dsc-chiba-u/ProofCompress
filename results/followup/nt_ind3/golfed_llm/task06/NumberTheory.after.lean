import Mathlib

namespace NumberTheory

theorem coprime_succ_two_mul (n : ℕ) : Nat.gcd (2 * n + 1) (n + 1) = 1 := by simp [two_mul, add_assoc]

theorem six_dvd_three_consec (n : ℤ) : 6 ∣ n * (n + 1) * (n + 2) :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).1 (by push_cast; generalize (n : ZMod 6) = x; revert x; decide)

theorem six_dvd_cube_sub_self (n : ℤ) : 6 ∣ n ^ 3 - n := by
  convert six_dvd_three_consec (n - 1) using 1; ring

theorem int_sq_mod_four_zero_or_one (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h | h | h | h <;>
    simp [pow_two, Int.mul_emod, h]

theorem sq_mod_four_zero_or_one (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  exact_mod_cast int_sq_mod_four_zero_or_one n

theorem odd_sq_mod_eight (n : ℤ) (h : Odd n) : n ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self k
  have : (2*k+1)^2 = 4*(k*(k+1)) + 1 := by ring
  omega

theorem prime_sq_dvd_sq_of_dvd_sq (p a : ℕ) (hp : p.Prime) (h : p ∣ a ^ 2) : p ^ 2 ∣ a ^ 2 := pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2

theorem prime_mod_ne_zero_or_eq {p : ℕ} (hp : p.Prime) (d : ℕ) (hd : 2 ≤ d := by norm_num) : p % d ≠ 0 ∨ p = d := by
  by_cases h : p % d = 0
  · have := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h); omega
  · exact .inl h

theorem prime_mod_six_one_or_five (p : ℕ) (hp : p.Prime) (h : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have := prime_mod_ne_zero_or_eq hp 2
  have := prime_mod_ne_zero_or_eq hp 3
  omega

theorem prime_triple_forces_three (p : ℕ) (h2 : p.Prime) (h4 : (p + 2).Prime) (h6 : (p + 4).Prime) : p = 3 := by
  have := h2.two_le
  have := prime_mod_ne_zero_or_eq h2 3
  have := prime_mod_ne_zero_or_eq h4 3
  have := prime_mod_ne_zero_or_eq h6 3
  omega

theorem three_dvd_triple_product (n : ℕ) : 3 ∣ n * (n + 1) * (n + 2) := by
  exact_mod_cast dvd_trans (by norm_num : (3:ℤ) ∣ 6) (six_dvd_three_consec n)

theorem int_gcd_add_mul_self (a b k : ℤ) : Int.gcd a (b + k * a) = Int.gcd a b := Int.gcd_add_mul_right_right a b k

theorem gcd_two_pow_sub_one (m n : ℕ) : Nat.gcd (2 ^ m - 1) (2 ^ n - 1) = 2 ^ (Nat.gcd m n) - 1 := Nat.pow_sub_one_gcd_pow_sub_one 2 m n

theorem chinese_remainder_exists (m n a b : ℕ) (h : Nat.Coprime m n) : ∃ x : ℕ, Nat.ModEq m x a ∧ Nat.ModEq n x b := ⟨_, (Nat.chineseRemainder h a b).2⟩

theorem coprime_iff_bezout (a b : ℕ) : Nat.Coprime a b ↔ ∃ x y : ℤ, (a : ℤ) * x + (b : ℤ) * y = 1 := by
  rw [← Nat.isCoprime_iff_coprime]
  exact ⟨fun ⟨u, v, h⟩ => ⟨u, v, by linarith⟩, fun ⟨x, y, h⟩ => ⟨x, y, by linarith⟩⟩

theorem linear_congruence_solvable (a b : ℤ) (n : ℕ) (h : IsCoprime a (n : ℤ)) : ∃ x : ℤ, Int.ModEq n (a * x) b := let ⟨u, v, huv⟩ := h; ⟨u * b, Int.modEq_iff_dvd.2 ⟨v * b, by linear_combination -b * huv⟩⟩

theorem dvd_lin_pow_of_modEq (d x y a b n : ℕ) (h1 : d ∣ x + y) (h2 : a ≡ b [MOD d]) :
    d ∣ x * a ^ n + y * b ^ n :=
  Nat.modEq_zero_iff_dvd.1 ((((h2.pow n).mul_left x).add_right _).trans
    (by rw [← add_mul]; exact Nat.modEq_zero_iff_dvd.2 (h1.mul_right _)))

theorem seven_dvd_pow_expression (n : ℕ) : 7 ∣ 3 ^ (2 * n + 1) + 2 ^ (n + 2) := by
  convert dvd_lin_pow_of_modEq 7 3 4 (3 ^ 2) 2 n (by norm_num) (by decide) using 1
  rw [← pow_mul]; ring

theorem one_thirty_three_dvd_pow_expression (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  convert dvd_lin_pow_of_modEq 133 12 121 (12 ^ 2) 11 n (by norm_num) (by decide) using 1
  rw [← pow_mul]; ring

theorem prime_iff_two_divisors (n : ℕ) : n.Prime ↔ (Nat.divisors n).card = 2 := by
  refine ⟨fun hp => by rw [hp.divisors]; exact Finset.card_pair hp.one_lt.ne, fun h => ?_⟩
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at h
  have hn1 : n ≠ 1 := by
    rintro rfl
    simp at h
  have heq : ({1, n} : Finset ℕ) = n.divisors :=
    Finset.eq_of_subset_of_card_le (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [Nat.mem_divisors, hn0])
      (by rw [h, Finset.card_pair (Ne.symm hn1)])
  rw [Nat.prime_def]
  refine ⟨by omega, fun m hm => ?_⟩
  have hm' : m ∈ n.divisors := Nat.mem_divisors.mpr ⟨hm, hn0⟩
  rw [← heq] at hm'
  simpa using hm'

theorem sum_divisors_prime_pow (p k : ℕ) (hp : p.Prime) : ∑ d ∈ Nat.divisors (p ^ k), d = ∑ i ∈ Finset.range (k + 1), p ^ i := Nat.sum_divisors_prime_pow hp

theorem twenty_eight_is_perfect : ∑ d ∈ Nat.properDivisors 28, d = 28 := by decide

theorem totient_two_mul_of_odd (n : ℕ) (h : Odd n) : Nat.totient (2 * n) = Nat.totient n := by
  rw [Nat.totient_mul (Nat.coprime_two_left.mpr h), Nat.totient_two, one_mul]

theorem mul_dvd_of_coprime_of_dvd_of_dvd (a b c : ℕ) (h : Nat.Coprime a b) (ha : a ∣ c) (hb : b ∣ c) : a * b ∣ c := h.mul_dvd_of_dvd_of_dvd ha hb

theorem gcd_eq_of_modeq (a b n : ℕ) (h : Nat.ModEq n a b) : Nat.gcd a n = Nat.gcd b n := h.gcd_eq

theorem sum_two_squares_mod_four_ne_three (x y : ℤ) : (x ^ 2 + y ^ 2) % 4 ≠ 3 := by
  have h1 := int_sq_mod_four_zero_or_one x
  have h2 := int_sq_mod_four_zero_or_one y
  generalize x ^ 2 = a at *
  generalize y ^ 2 = b at *
  omega

theorem sq_mod_three_cases (x : ℤ) : (x ^ 2 % 3 = 0 ∧ x % 3 = 0) ∨ x ^ 2 % 3 = 1 := by
  have h2 : x ^ 2 % 3 = ((x % 3) * (x % 3)) % 3 := by
    simp [pow_two, Int.mul_emod]
  rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with h | h | h <;>
  rw [h] at h2 <;> omega

theorem no_solution_sq_sub_three_sq_eq_two (x y : ℤ) : x ^ 2 - 3 * y ^ 2 ≠ 2 := by
  have := sq_mod_three_cases x
  omega

theorem three_dvd_sum_squares_imp (a b : ℤ) (h : 3 ∣ a ^ 2 + b ^ 2) : 3 ∣ a ∧ 3 ∣ b := by
  have := sq_mod_three_cases a
  have := sq_mod_three_cases b
  omega

theorem lcm_succ_eq_mul (n : ℕ) : Nat.lcm n (n + 1) = n * (n + 1) := Nat.Coprime.lcm_eq_mul (by first | exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n) | simp)

theorem prime_exponent_of_prime_two_pow_sub_one (n : ℕ) (h : Nat.Prime (2 ^ n - 1)) : Nat.Prime n := (Nat.prime_of_pow_sub_one_prime (by rintro rfl; norm_num at h) h).2

theorem odd_pow_four_mod_sixteen (n : ℤ) (h : Odd n) : n ^ 4 % 16 = 1 := by
  obtain ⟨k, hk⟩ := h
  rcases (by omega : n % 16 = 1 ∨ n % 16 = 3 ∨ n % 16 = 5 ∨ n % 16 = 7 ∨ n % 16 = 9 ∨ n % 16 = 11 ∨ n % 16 = 13 ∨ n % 16 = 15) with h | h | h | h | h | h | h | h <;>
    simp [pow_succ, Int.mul_emod, h]

theorem two_pow_prime_modeq_two (p : ℕ) (hp : p.Prime) : Nat.ModEq p (2 ^ p) 2 := by
  haveI := Fact.mk hp
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact ZMod.pow_card 2

end NumberTheory
