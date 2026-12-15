import Mathlib

namespace NumberTheory

theorem int_gcd_eq_of_dvd_sub (a b c : ℤ) (h : a ∣ c - b) : Int.gcd a c = Int.gcd a b := by
  obtain ⟨k, hk⟩ := h
  rw [show c = b + k * a by linear_combination hk, Int.gcd_add_mul_right_right]

theorem coprime_succ_two_mul (n : ℕ) : Nat.gcd (2 * n + 1) (n + 1) = 1 := by rw [show 2*n+1 = n + (n+1) by ring]; simp

theorem six_dvd_three_consec (n : ℤ) : 6 ∣ n * (n + 1) * (n + 2) :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).1
    (by push_cast; generalize (n : ZMod 6) = x; revert x; decide)

theorem six_dvd_cube_sub_self (n : ℤ) : 6 ∣ n ^ 3 - n := by
  convert six_dvd_three_consec (n - 1) using 1; ring

theorem int_sq_mod_four (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]

theorem sq_mod_four_zero_or_one (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by exact_mod_cast int_sq_mod_four n

theorem odd_pow_two_pow_dvd (n : ℤ) (h : Odd n) (k : ℕ) :
    (2:ℤ) ^ (k + 3) ∣ n ^ (2 ^ (k + 1)) - 1 := by
  induction k with
  | zero =>
    obtain ⟨m, rfl⟩ := h
    obtain ⟨t, ht⟩ := Int.even_mul_succ_self m
    exact ⟨t, by linear_combination 4 * ht⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨b, hb⟩ := (h.pow : Odd (n ^ (2 ^ (k + 1))))
    rw [pow_succ (2:ℕ) (k + 1), pow_mul]
    exact ⟨c * (b + 1), by linear_combination (n ^ 2 ^ (k + 1) + 1) * hc + 2 ^ (k + 3) * c * hb⟩

theorem odd_sq_mod_eight (n : ℤ) (h : Odd n) : n ^ 2 % 8 = 1 := by
  have := odd_pow_two_pow_dvd n h 0
  norm_num at this
  omega

theorem prime_sq_dvd_sq_of_dvd_sq (p a : ℕ) (hp : p.Prime) (h : p ∣ a ^ 2) : p ^ 2 ∣ a ^ 2 := pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2

theorem prime_mod_ne_zero_or_eq (q n : ℕ) (hq : q.Prime) (hn : n.Prime) : n % q ≠ 0 ∨ n = q := or_iff_not_imp_left.2 fun h => ((Nat.prime_dvd_prime_iff_eq hq hn).1 (Nat.dvd_of_mod_eq_zero (of_not_not h))).symm

theorem prime_mod_six_one_or_five (p : ℕ) (hp : p.Prime) (h : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have := hp.eq_one_or_self_of_dvd 2
  have := hp.eq_one_or_self_of_dvd 3
  omega

theorem prime_triple_forces_three (p : ℕ) (h2 : p.Prime) (h4 : (p + 2).Prime) (h6 : (p + 4).Prime) : p = 3 := by
  have a := prime_mod_ne_zero_or_eq _ _ Nat.prime_three h2
  have b := prime_mod_ne_zero_or_eq _ _ Nat.prime_three h4
  have c := prime_mod_ne_zero_or_eq _ _ Nat.prime_three h6
  have d := h2.two_le
  omega

theorem three_dvd_triple_product (n : ℕ) : 3 ∣ n * (n + 1) * (n + 2) := by
  exact_mod_cast dvd_trans (by norm_num : (3:ℤ) ∣ 6) (six_dvd_three_consec n)

theorem int_gcd_add_mul_self (a b k : ℤ) : Int.gcd a (b + k * a) = Int.gcd a b := Int.gcd_add_mul_right_right a b k

theorem coprime_add_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a + b) (a * b) := Nat.Coprime.mul_right (Nat.coprime_self_add_left.2 h.symm) (Nat.coprime_add_self_left.2 h)

theorem gcd_two_pow_sub_one (m n : ℕ) : Nat.gcd (2 ^ m - 1) (2 ^ n - 1) = 2 ^ (Nat.gcd m n) - 1 := Nat.pow_sub_one_gcd_pow_sub_one _ _ _

theorem chinese_remainder_exists (m n a b : ℕ) (h : Nat.Coprime m n) : ∃ x : ℕ, Nat.ModEq m x a ∧ Nat.ModEq n x b := ⟨_, (Nat.chineseRemainder h a b).2⟩

theorem coprime_iff_bezout (a b : ℕ) : Nat.Coprime a b ↔ ∃ x y : ℤ, (a : ℤ) * x + (b : ℤ) * y = 1 := by
  rw [← Nat.isCoprime_iff_coprime]
  constructor <;> exact fun ⟨u, v, h⟩ => ⟨u, v, by linarith⟩

theorem linear_congruence_solvable (a b : ℤ) (n : ℕ) (h : IsCoprime a (n : ℤ)) : ∃ x : ℤ, Int.ModEq n (a * x) b := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u * b, Int.modEq_iff_dvd.mpr ⟨v * b, by linear_combination -b * huv⟩⟩

theorem dvd_mul_pow_add_mul_pow_of_modEq (d a b p q n : ℕ) (h : d ∣ a + b) (hpq : p ≡ q [MOD d]) :
    d ∣ a * p ^ n + b * q ^ n := (((hpq.pow n).mul_left a).add_right _).dvd_iff dvd_rfl |>.2 (by rw [← add_mul]; exact h.mul_right _)

theorem seven_dvd_pow_expression (n : ℕ) : 7 ∣ 3 ^ (2 * n + 1) + 2 ^ (n + 2) := by
  convert dvd_mul_pow_add_mul_pow_of_modEq 7 3 4 (3 ^ 2) 2 n (by norm_num) (by decide) using 1
  rw [← pow_mul]
  ring

theorem one_thirty_three_dvd_pow_expression (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  convert dvd_mul_pow_add_mul_pow_of_modEq 133 121 12 11 (12 ^ 2) n (by norm_num) (by decide) using 1
  rw [← pow_mul]
  ring

theorem prime_iff_two_divisors (n : ℕ) : n.Prime ↔ (Nat.divisors n).card = 2 := by
  refine ⟨fun h => by rw [h.divisors]; exact Finset.card_pair h.one_lt.ne, fun h => ?_⟩
  have h0 : n ≠ 0 := by rintro rfl; simp at h
  have h1 : n ≠ 1 := by rintro rfl; simp at h
  have heq : ({1, n} : Finset ℕ) = Nat.divisors n :=
    Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, h0]) (by rw [Finset.card_pair (Ne.symm h1), h])
  refine Nat.prime_def.2 ⟨by omega, fun m hm => ?_⟩
  have : m ∈ Nat.divisors n := by simp [h0, hm]
  rw [← heq] at this
  simpa using this

theorem sum_divisors_prime_pow (p k : ℕ) (hp : p.Prime) : ∑ d ∈ Nat.divisors (p ^ k), d = ∑ i ∈ Finset.range (k + 1), p ^ i := Nat.sum_divisors_prime_pow hp

theorem twenty_eight_is_perfect : ∑ d ∈ Nat.properDivisors 28, d = 28 := by decide

theorem totient_two_mul_of_odd (n : ℕ) (h : Odd n) : Nat.totient (2 * n) = Nat.totient n := by
  rw [Nat.totient_mul (Nat.coprime_two_left.2 h), Nat.totient_two, one_mul]

theorem mul_dvd_of_coprime_of_dvd_of_dvd (a b c : ℕ) (h : Nat.Coprime a b) (ha : a ∣ c) (hb : b ∣ c) : a * b ∣ c := h.mul_dvd_of_dvd_of_dvd ha hb

theorem gcd_eq_of_modeq (a b n : ℕ) (h : Nat.ModEq n a b) : Nat.gcd a n = Nat.gcd b n := h.gcd_eq

theorem sum_two_squares_mod_four_ne_three (x y : ℤ) : (x ^ 2 + y ^ 2) % 4 ≠ 3 := by
  have := int_sq_mod_four x
  have := int_sq_mod_four y
  omega

theorem int_sq_mod_three (x : ℤ) : (x % 3 = 0 ∧ x ^ 2 % 3 = 0) ∨ x ^ 2 % 3 = 1 := by
  rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with h | h | h <;> simp [pow_two, Int.mul_emod, h]

theorem no_solution_sq_sub_three_sq_eq_two (x y : ℤ) : x ^ 2 - 3 * y ^ 2 ≠ 2 := by
  have := int_sq_mod_three x
  omega

theorem three_dvd_sum_squares_imp (a b : ℤ) (h : 3 ∣ a ^ 2 + b ^ 2) : 3 ∣ a ∧ 3 ∣ b := by
  have := int_sq_mod_three a
  have := int_sq_mod_three b
  omega

theorem lcm_succ_eq_mul (n : ℕ) : Nat.lcm n (n + 1) = n * (n + 1) := (Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)).lcm_eq_mul

theorem prime_exponent_of_prime_two_pow_sub_one (n : ℕ) (h : Nat.Prime (2 ^ n - 1)) : Nat.Prime n := (Nat.prime_of_pow_sub_one_prime (by rintro rfl; norm_num at h) h).2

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
