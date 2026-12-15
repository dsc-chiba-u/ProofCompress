import Mathlib

namespace NumberTheory

theorem coprime_succ_two_mul (n : ℕ) : Nat.gcd (2 * n + 1) (n + 1) = 1 := by simp [two_mul, add_assoc]

theorem six_dvd_cube_sub_self (n : ℤ) : 6 ∣ n ^ 3 - n := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).1
  push_cast
  generalize (n : ZMod 6) = x
  revert x
  decide

theorem int_sq_mod_four_zero_or_one (z : ℤ) : z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := by
  obtain h | h | h | h : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
  all_goals simp [pow_succ, Int.mul_emod, h]

theorem sq_mod_four_zero_or_one (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  exact_mod_cast int_sq_mod_four_zero_or_one n

theorem odd_sq_mod_eight (n : ℤ) (h : Odd n) : n ^ 2 % 8 = 1 := by
  obtain ⟨k, hk⟩ := h
  rcases (by omega : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7) with h | h | h | h <;>
    simp [pow_succ, Int.mul_emod, h]

theorem prime_sq_dvd_sq_of_dvd_sq (p a : ℕ) (hp : p.Prime) (h : p ∣ a ^ 2) : p ^ 2 ∣ a ^ 2 := pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2

theorem prime_mod_six_one_or_five (p : ℕ) (hp : p.Prime) (h : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have := hp.eq_one_or_self_of_dvd 2
  have := hp.eq_one_or_self_of_dvd 3
  omega

theorem prime_triple_forces_three (p : ℕ) (h2 : p.Prime) (h4 : (p + 2).Prime) (h6 : (p + 4).Prime) : p = 3 := by
  have := h2.two_le
  rcases (by omega : 3 ∣ p ∨ 3 ∣ p + 2 ∨ 3 ∣ p + 4) with h | h | h
  · rcases h2.eq_one_or_self_of_dvd 3 h with h' | h' <;> omega
  · rcases h4.eq_one_or_self_of_dvd 3 h with h' | h' <;> omega
  · rcases h6.eq_one_or_self_of_dvd 3 h with h' | h' <;> omega

theorem three_dvd_triple_product (n : ℕ) : 3 ∣ n * (n + 1) * (n + 2) := by
  rcases (by omega : 3 ∣ n ∨ 3 ∣ n + 1 ∨ 3 ∣ n + 2) with h | h | h
  · exact (h.mul_right _).mul_right _
  · exact (h.mul_left _).mul_right _
  · exact h.mul_left _

theorem int_gcd_add_mul_self (a b k : ℤ) : Int.gcd a (b + k * a) = Int.gcd a b := Int.gcd_add_mul_right_right a b k

theorem coprime_add_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a + b) (a * b) := Nat.Coprime.mul_right (Nat.coprime_self_add_left.2 h.symm) (Nat.coprime_add_self_left.2 h)

theorem gcd_two_pow_sub_one (m n : ℕ) : Nat.gcd (2 ^ m - 1) (2 ^ n - 1) = 2 ^ (Nat.gcd m n) - 1 := by simp [Nat.pow_sub_one_gcd_pow_sub_one]

theorem chinese_remainder_exists (m n a b : ℕ) (h : Nat.Coprime m n) : ∃ x : ℕ, Nat.ModEq m x a ∧ Nat.ModEq n x b := ⟨_, (Nat.chineseRemainder h a b).2⟩

theorem coprime_iff_bezout (a b : ℕ) : Nat.Coprime a b ↔ ∃ x y : ℤ, (a : ℤ) * x + (b : ℤ) * y = 1 := by
  rw [← Nat.isCoprime_iff_coprime, IsCoprime]
  exact ⟨fun ⟨u, v, h⟩ => ⟨u, v, by linear_combination h⟩, fun ⟨u, v, h⟩ => ⟨u, v, by linear_combination h⟩⟩

theorem linear_congruence_solvable (a b : ℤ) (n : ℕ) (h : IsCoprime a (n : ℤ)) : ∃ x : ℤ, Int.ModEq n (a * x) b := let ⟨u, v, huv⟩ := h; ⟨u * b, Int.modEq_iff_dvd.2 ⟨b * v, by linear_combination (-b) * huv⟩⟩

theorem dvd_pow_add_succ_pow_general (a n : ℕ) : a ^ 2 + a + 1 ∣ a ^ (n + 2) + (a + 1) ^ (2 * n + 1) := by
  induction n with
  | zero => exact ⟨1, by ring⟩
  | succ k ih =>
    rw [show a ^ (k + 1 + 2) + (a + 1) ^ (2 * (k + 1) + 1) = a * (a ^ (k + 2) + (a + 1) ^ (2 * k + 1)) + (a ^ 2 + a + 1) * (a + 1) ^ (2 * k + 1) by ring]
    exact (ih.mul_left a).add (dvd_mul_right _ _)

theorem seven_dvd_pow_expression (n : ℕ) : 7 ∣ 3 ^ (2 * n + 1) + 2 ^ (n + 2) := by
  simpa [add_comm] using dvd_pow_add_succ_pow_general 2 n

theorem one_thirty_three_dvd_pow_expression (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  simpa using dvd_pow_add_succ_pow_general 11 n

theorem prime_iff_two_divisors (n : ℕ) : n.Prime ↔ (Nat.divisors n).card = 2 := by
  constructor
  · intro hp
    rw [hp.divisors]
    exact Finset.card_pair hp.one_lt.ne
  · intro h
    have h0 : n ≠ 0 := by rintro rfl; simp at h
    have h1 : n ≠ 1 := by rintro rfl; simp at h
    have heq : ({1, n} : Finset ℕ) = Nat.divisors n :=
      Finset.eq_of_subset_of_card_le
        (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp [h0])
        (by rw [h, Finset.card_pair (Ne.symm h1)])
    refine Nat.prime_def.2 ⟨by omega, fun m hm => ?_⟩
    have : m ∈ Nat.divisors n := Nat.mem_divisors.mpr ⟨hm, h0⟩
    rw [← heq] at this
    simpa using this

theorem sum_divisors_prime_pow (p k : ℕ) (hp : p.Prime) : ∑ d ∈ Nat.divisors (p ^ k), d = ∑ i ∈ Finset.range (k + 1), p ^ i := Nat.sum_divisors_prime_pow hp

theorem twenty_eight_is_perfect : ∑ d ∈ Nat.properDivisors 28, d = 28 := rfl

theorem totient_two_mul_of_odd (n : ℕ) (h : Odd n) : Nat.totient (2 * n) = Nat.totient n := by
  rw [Nat.totient_mul (Nat.coprime_two_left.mpr h), Nat.totient_two, one_mul]

theorem mul_dvd_of_coprime_of_dvd_of_dvd (a b c : ℕ) (h : Nat.Coprime a b) (ha : a ∣ c) (hb : b ∣ c) : a * b ∣ c := h.mul_dvd_of_dvd_of_dvd ha hb

theorem gcd_eq_of_modeq (a b n : ℕ) (h : Nat.ModEq n a b) : Nat.gcd a n = Nat.gcd b n := h.gcd_eq

theorem sum_two_squares_mod_four_ne_three (x y : ℤ) : (x ^ 2 + y ^ 2) % 4 ≠ 3 := by
  have := int_sq_mod_four_zero_or_one x
  have := int_sq_mod_four_zero_or_one y
  omega

theorem no_solution_sq_sub_three_sq_eq_two (x y : ℤ) : x ^ 2 - 3 * y ^ 2 ≠ 2 := by
  intro h
  have key : x ^ 2 % 3 = 0 ∨ x ^ 2 % 3 = 1 := by
    rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with h3 | h3 | h3 <;>
      simp [pow_succ, Int.mul_emod, h3]
  omega

theorem three_dvd_sum_squares_imp (a b : ℤ) (h : 3 ∣ a ^ 2 + b ^ 2) : 3 ∣ a ∧ 3 ∣ b := by
  have key : ∀ z : ℤ, (z % 3 = 0 ∧ z ^ 2 % 3 = 0) ∨ z ^ 2 % 3 = 1 := by
    intro z
    have h3 : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
    rcases h3 with h3 | h3 | h3 <;>
      simp [pow_succ, Int.mul_emod, h3]
  have ha := key a
  have hb := key b
  omega

theorem lcm_succ_eq_mul (n : ℕ) : Nat.lcm n (n + 1) = n * (n + 1) := Nat.Coprime.lcm_eq_mul (Nat.dvd_one.mp ((Nat.dvd_add_right (Nat.gcd_dvd_left n (n + 1))).mp (Nat.gcd_dvd_right n (n + 1))))

theorem prime_exponent_of_prime_two_pow_sub_one (n : ℕ) (h : Nat.Prime (2 ^ n - 1)) : Nat.Prime n := (Nat.prime_of_pow_sub_one_prime (by rintro rfl; norm_num at h) h).2

theorem odd_pow_four_mod_sixteen (n : ℤ) (h : Odd n) : n ^ 4 % 16 = 1 := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k <;> ring_nf <;> omega

theorem two_pow_prime_modeq_two (p : ℕ) (hp : p.Prime) : Nat.ModEq p (2 ^ p) 2 := by
  haveI := Fact.mk hp
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact ZMod.pow_card 2)

end NumberTheory
