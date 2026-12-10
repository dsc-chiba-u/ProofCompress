import Mathlib

namespace NumberTheory

theorem gcd_eq_one_of_mul_eq_succ (a b k : ℕ) (h : k * b = a + 1) : Nat.gcd a b = 1 := by
  have h' := (Nat.gcd_dvd_right a b).mul_left k
  rw [h] at h'
  exact Nat.dvd_one.mp ((Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp h')

theorem coprime_succ_two_mul (n : ℕ) : Nat.gcd (2 * n + 1) (n + 1) = 1 := gcd_eq_one_of_mul_eq_succ _ _ 2 (by ring)

theorem six_dvd_cube_sub_self (n : ℤ) : 6 ∣ n ^ 3 - n := by
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (n^3 - n) 6).1 (by push_cast; generalize (n : ZMod 6) = x; revert x; decide)
  exact_mod_cast h

theorem sq_mod_four_zero_or_one (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  have := Nat.mod_lt n four_pos
  rw [Nat.pow_mod]
  interval_cases n % 4 <;> decide

theorem odd_sq_eq_eight_mul_add_one (n : ℤ) (h : Odd n) : ∃ m, n ^ 2 = 8 * m + 1 := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self k
  exact ⟨m, by rw [show (2*k+1)^2 = 4*(k*(k+1)) + 1 by ring, hm]; ring⟩

theorem odd_sq_mod_eight (n : ℤ) (h : Odd n) : n ^ 2 % 8 = 1 := by
  obtain ⟨m, hm⟩ := odd_sq_eq_eight_mul_add_one n h
  rw [hm]
  omega

theorem prime_sq_dvd_sq_of_dvd_sq (p a : ℕ) (hp : p.Prime) (h : p ∣ a ^ 2) : p ^ 2 ∣ a ^ 2 := pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2

theorem prime_mod_six_one_or_five (p : ℕ) (hp : p.Prime) (h : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have := hp.eq_one_or_self_of_dvd 2
  have := hp.eq_one_or_self_of_dvd 3
  omega

theorem prime_triple_forces_three (p : ℕ) (h2 : p.Prime) (h4 : (p + 2).Prime) (h6 : (p + 4).Prime) : p = 3 := by
  have := h2.two_le
  rcases (by omega : 3 ∣ p ∨ 3 ∣ p + 2 ∨ 3 ∣ p + 4) with h|h|h
  · have := h2.eq_one_or_self_of_dvd 3 h; omega
  · have := h4.eq_one_or_self_of_dvd 3 h; omega
  · have := h6.eq_one_or_self_of_dvd 3 h; omega

theorem three_dvd_triple_product (n : ℕ) : 3 ∣ n * (n + 1) * (n + 2) := by
  apply Nat.dvd_of_mod_eq_zero
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem int_gcd_add_mul_self (a b k : ℤ) : Int.gcd a (b + k * a) = Int.gcd a b := Int.gcd_add_mul_right_right a b k

theorem coprime_add_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a + b) (a * b) := Nat.Coprime.mul_right (Nat.coprime_self_add_left.2 h.symm) (Nat.coprime_add_self_left.2 h)

theorem gcd_two_pow_sub_one (m n : ℕ) : Nat.gcd (2 ^ m - 1) (2 ^ n - 1) = 2 ^ (Nat.gcd m n) - 1 := by rw [Nat.pow_sub_one_gcd_pow_sub_one]

theorem chinese_remainder_exists (m n a b : ℕ) (h : Nat.Coprime m n) : ∃ x : ℕ, Nat.ModEq m x a ∧ Nat.ModEq n x b := ⟨_, (Nat.chineseRemainder h a b).2⟩

theorem coprime_iff_bezout (a b : ℕ) : Nat.Coprime a b ↔ ∃ x y : ℤ, (a : ℤ) * x + (b : ℤ) * y = 1 := by
  rw [← Nat.isCoprime_iff_coprime]
  exact ⟨fun ⟨u, v, h⟩ => ⟨u, v, by linarith⟩, fun ⟨x, y, h⟩ => ⟨x, y, by linarith⟩⟩

theorem linear_congruence_solvable (a b : ℤ) (n : ℕ) (h : IsCoprime a (n : ℤ)) : ∃ x : ℤ, Int.ModEq n (a * x) b := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u * b, Int.modEq_iff_dvd.mpr ⟨v * b, by linear_combination (-b) * huv⟩⟩

theorem dvd_pow_odd_add_pow_of_modEq (d c e n : ℕ) (h2 : c ^ 2 ≡ e [MOD d]) (h : d ∣ c + e ^ 2) :
    d ∣ c ^ (2 * n + 1) + e ^ (n + 2) := by
  rw [← Nat.modEq_zero_iff_dvd] at *
  have := h.mul_right (e ^ n)
  rw [add_mul] at this
  convert ((h2.pow n).mul_left c).add_right _ |>.trans this using 2 <;> ring

theorem seven_dvd_pow_expression (n : ℕ) : 7 ∣ 3 ^ (2 * n + 1) + 2 ^ (n + 2) := dvd_pow_odd_add_pow_of_modEq 7 3 2 n (by decide) (by decide)

theorem one_thirty_three_dvd_pow_expression (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  rw [add_comm]
  exact dvd_pow_odd_add_pow_of_modEq 133 12 11 n (by decide) (by decide)

theorem prime_iff_two_divisors (n : ℕ) : n.Prime ↔ (Nat.divisors n).card = 2 := by
  refine ⟨fun h => by rw [h.divisors]; exact Finset.card_pair h.one_lt.ne, fun h => ?_⟩
  have h0 : n ≠ 0 := by rintro rfl; simp at h
  have h1 : n ≠ 1 := by rintro rfl; simp at h
  have heq : ({1, n} : Finset ℕ) = n.divisors :=
    Finset.eq_of_subset_of_card_le (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp [h0]) (by rw [Finset.card_pair (Ne.symm h1), h])
  refine Nat.prime_def.2 ⟨by omega, fun m hm => ?_⟩
  simpa [← heq] using (show m ∈ n.divisors by simp [h0, hm])

theorem sum_divisors_prime_pow (p k : ℕ) (hp : p.Prime) : ∑ d ∈ Nat.divisors (p ^ k), d = ∑ i ∈ Finset.range (k + 1), p ^ i := Nat.sum_divisors_prime_pow hp

theorem twenty_eight_is_perfect : ∑ d ∈ Nat.properDivisors 28, d = 28 := by decide

theorem totient_two_mul_of_odd (n : ℕ) (h : Odd n) : Nat.totient (2 * n) = Nat.totient n := by
  rw [Nat.totient_mul (Nat.coprime_two_left.2 h), Nat.totient_two, one_mul]

theorem mul_dvd_of_coprime_of_dvd_of_dvd (a b c : ℕ) (h : Nat.Coprime a b) (ha : a ∣ c) (hb : b ∣ c) : a * b ∣ c := h.mul_dvd_of_dvd_of_dvd ha hb

theorem gcd_eq_of_modeq (a b n : ℕ) (h : Nat.ModEq n a b) : Nat.gcd a n = Nat.gcd b n := h.gcd_eq

theorem sum_two_squares_mod_four_ne_three (x y : ℤ) : (x ^ 2 + y ^ 2) % 4 ≠ 3 := by
  obtain ⟨a, rfl | rfl⟩ := Int.even_or_odd' x <;>
  obtain ⟨b, rfl | rfl⟩ := Int.even_or_odd' y <;> ring_nf <;> omega

theorem no_solution_sq_sub_three_sq_eq_two (x y : ℤ) : x ^ 2 - 3 * y ^ 2 ≠ 2 := by
  intro h
  have := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at this
  generalize (x : ZMod 3) = a at this
  generalize (y : ZMod 3) = b at this
  revert a b
  decide

theorem three_dvd_sum_squares_imp (a b : ℤ) (h : 3 ∣ a ^ 2 + b ^ 2) : 3 ∣ a ∧ 3 ∣ b := by
  have h' := Int.emod_eq_zero_of_dvd h
  rcases (by omega : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2) with ha | ha | ha <;>
  rcases (by omega : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2) with hb | hb | hb <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, ha, hb] at h' ⊢ <;> omega

theorem lcm_succ_eq_mul (n : ℕ) : Nat.lcm n (n + 1) = n * (n + 1) := Nat.Coprime.lcm_eq_mul (gcd_eq_one_of_mul_eq_succ _ _ 1 (one_mul _))

theorem prime_exponent_of_prime_two_pow_sub_one (n : ℕ) (h : Nat.Prime (2 ^ n - 1)) : Nat.Prime n := (Nat.prime_of_pow_sub_one_prime (by rintro rfl; norm_num at h) h).2

theorem odd_pow_four_mod_sixteen (n : ℤ) (h : Odd n) : n ^ 4 % 16 = 1 := by
  obtain ⟨m, hm⟩ := odd_sq_eq_eight_mul_add_one n h
  rw [show n ^ 4 = (n ^ 2) ^ 2 by ring, hm,
    show (8 * m + 1) ^ 2 = 1 + 16 * (4 * m ^ 2 + m) by ring, Int.add_mul_emod_self_left]
  norm_num

theorem two_pow_prime_modeq_two (p : ℕ) (hp : p.Prime) : Nat.ModEq p (2 ^ p) 2 := by
  haveI := Fact.mk hp
  rw [← ZMod.natCast_eq_natCast_iff]
  simp [ZMod.pow_card]

end NumberTheory
