import Mathlib

namespace NumberTheory

theorem three_dvd_iff_three_dvd_digit_sum (n : ℕ) : 3 ∣ n ↔ 3 ∣ (Nat.digits 10 n).sum := Nat.three_dvd_iff n

theorem sq_emod_residue (x m : ℤ) (hm : 0 < m) :
    ∃ r, 0 ≤ r ∧ r < m ∧ x % m = r ∧ x ^ 2 % m = (r * r) % m :=
  ⟨x % m, Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm, rfl, by rw [pow_two, Int.mul_emod]⟩

theorem not_three_dvd_sq_add_one (n : ℤ) : ¬ ((3 : ℤ) ∣ n ^ 2 + 1) := by
  intro h
  obtain ⟨r, h0, h1, h2, h3⟩ := sq_emod_residue n 3 (by norm_num)
  generalize n ^ 2 = y at *
  interval_cases r <;> omega

theorem zmod_isSquare_neg_one_iff (p : ℕ) [Fact p.Prime] : IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff

theorem not_seven_dvd_sq_add_one (n : ℤ) : ¬ ((7 : ℤ) ∣ n ^ 2 + 1) := by
  intro h
  obtain ⟨r, h0, h1, h2, h3⟩ := sq_emod_residue n 7 (by norm_num)
  generalize n ^ 2 = y at *
  interval_cases r <;> omega

lemma cube_mod_nine_aux (x : ℤ) : x ^ 3 % 9 = 0 ∨ x ^ 3 % 9 = 1 ∨ x ^ 3 % 9 = 8 := by
  have h1 := Int.emod_nonneg x (by norm_num : (9:ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos x (by norm_num : (0:ℤ) < 9)
  interval_cases h : x % 9 <;> simp [pow_succ, Int.mul_emod, h]

theorem sum_three_cubes_mod_nine (x y z : ℤ) : (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 4 ∧ (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 5 := by
  have := cube_mod_nine_aux x
  have := cube_mod_nine_aux y
  have := cube_mod_nine_aux z
  omega

theorem card_divisors_prime_pow (p k : ℕ) (hp : Nat.Prime p) : (Nat.divisors (p ^ k)).card = k + 1 := by simp [Nat.divisors_prime_pow hp]

theorem prime_dvd_sq_sub_sq_int (p : ℕ) (a b : ℤ) (hp : Nat.Prime p) (h : (p : ℤ) ∣ a ^ 2 - b ^ 2) : (p : ℤ) ∣ a - b ∨ (p : ℤ) ∣ a + b := Or.comm.1 ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd (by convert h using 1; ring))

theorem prime_two_pow_thirteen_sub_one_and_not_prime_two_pow_nine_sub_one : Nat.Prime (2 ^ 13 - 1) ∧ ¬ Nat.Prime (2 ^ 9 - 1) := by norm_num

theorem prime_dvd_choose_prime_self (p k : ℕ) (hp : Nat.Prime p) (hk0 : 0 < k) (hkp : k < p) : p ∣ Nat.choose p k := hp.dvd_choose_self (by omega) hkp

theorem totient_two_mul_odd_prime (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : Nat.totient (2 * p) = p - 1 := by
  rw [Nat.totient_mul ((Nat.coprime_primes Nat.prime_two hp).2 h.symm), Nat.totient_two, Nat.totient_prime hp, one_mul]

lemma sq_mod_three_aux_xx (x : ℤ) : (x % 3 = 0 ∧ x^2 % 3 = 0) ∨ (x % 3 ≠ 0 ∧ x^2 % 3 = 1) := by
  obtain ⟨r, h0, h1, h2, h3⟩ := sq_emod_residue x 3 (by norm_num)
  generalize x ^ 2 = y at *
  interval_cases r <;> omega

theorem three_dvd_pythagorean_leg_product (x y z : ℤ) (h : x ^ 2 + y ^ 2 = z ^ 2) : 3 ∣ x * y := by
  have hx := sq_mod_three_aux_xx x
  have hy := sq_mod_three_aux_xx y
  have hz := sq_mod_three_aux_xx z
  by_cases h1 : 3 ∣ x
  · exact h1.mul_right y
  by_cases h2 : 3 ∣ y
  · exact h2.mul_left x
  generalize x ^ 2 = a at *
  generalize y ^ 2 = b at *
  generalize z ^ 2 = c at *
  omega

theorem gcd_self_add_two_dvd_two (n : ℕ) : Nat.gcd n (n + 2) ∣ 2 := (Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _)

theorem three_pow_hundred_mod_seven : (3 : ℕ) ^ 100 % 7 = 4 := rfl

theorem not_prime_two_pow_add_one_of_odd (n : ℕ) (hodd : Odd n) (h : 1 < n) : ¬ Nat.Prime (2 ^ n + 1) := by
  intro hp
  have := hp.eq_one_or_self_of_dvd 3 (by simpa using Odd.nat_add_dvd_pow_add_pow 2 1 hodd)
  have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right two_pos h
  omega

theorem five_pow_hundred_mod_thirteen : (5 : ℕ) ^ 100 % 13 = 1 := rfl

theorem exists_sq_sub_sq_of_odd (n : ℤ) (h : Odd n) : ∃ a b : ℤ, n = a ^ 2 - b ^ 2 := by obtain ⟨k, rfl⟩ := h; exact ⟨k + 1, k, by ring⟩

theorem twenty_five_dvd_iff_twenty_five_dvd_mod_hundred (n : ℕ) : 25 ∣ n ↔ 25 ∣ n % 100 := by
  omega

theorem not_prime_mul_of_two_le (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) : ¬ Nat.Prime (a * b) := Nat.not_prime_mul (by omega) (by omega)

theorem not_exists_three_five_representation_seven : ¬ ∃ a b : ℕ, 7 = 3 * a + 5 * b := by simp; omega

theorem int_bezout_exists (a b : ℤ) : ∃ x y : ℤ, (Int.gcd a b : ℤ) = a * x + b * y := ⟨_, _, Int.gcd_eq_gcd_ab a b⟩

theorem squarefree_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Squarefree (p * q) := Nat.squarefree_mul_iff.2 ⟨(Nat.coprime_primes hp hq).2 h, hp.prime.squarefree, hq.prime.squarefree⟩

lemma two_pow_mod_seven_aux (n : ℕ) : 2 ^ n % 7 = 1 ∨ 2 ^ n % 7 = 2 ∨ 2 ^ n % 7 = 4 := by
  induction n <;> simp [pow_succ] <;> omega

theorem not_seven_dvd_two_pow_add_one (n : ℕ) : ¬ 7 ∣ 2 ^ n + 1 := by
  have := two_pow_mod_seven_aux n
  omega

theorem card_divisors_of_prime (p : ℕ) (hp : Nat.Prime p) : (Nat.divisors p).card = 2 := by rw [hp.divisors, Finset.card_pair hp.one_lt.ne]

lemma sq_mod_four_aux_xx (x : ℤ) : (x % 2 = 0 ∧ x^2 % 4 = 0) ∨ (x % 2 = 1 ∧ x^2 % 4 = 1) := by
  obtain ⟨r, h0, h1, h2, h3⟩ := sq_emod_residue x 4 (by norm_num)
  generalize x ^ 2 = y at *
  interval_cases r <;> omega

theorem two_dvd_both_of_four_dvd_sum_two_squares (x y : ℤ) (h : (4 : ℤ) ∣ x ^ 2 + y ^ 2) : (2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ y := by
  have := sq_mod_four_aux_xx x
  have := sq_mod_four_aux_xx y
  omega

theorem nat_lcm_eq_mul_iff_coprime (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : Nat.lcm a b = a * b ↔ Nat.Coprime a b := ⟨fun h => Nat.eq_of_mul_eq_mul_right (Nat.mul_pos ha hb) ((h ▸ Nat.gcd_mul_lcm a b).trans (one_mul _).symm), Nat.Coprime.lcm_eq_mul⟩

theorem prime_sum_two_squares_of_mod_four_eq_one (p : ℕ) (hp : Nat.Prime p) (h : p % 4 = 1) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := @Nat.Prime.sq_add_sq _ ⟨hp⟩ (by omega)

theorem seven_dvd_two_pow_three_mul_sub_one (n : ℕ) : 7 ∣ 2 ^ (3 * n) - 1 := by simpa [pow_mul] using Nat.sub_dvd_pow_sub_pow 8 1 n

theorem dvd_sum_range_of_odd (n : ℕ) (h : Odd n) : n ∣ ∑ i ∈ Finset.range n, i := by
  obtain ⟨k, rfl⟩ := h
  have h := Finset.sum_range_id_mul_two (2 * k + 1)
  rw [Nat.add_sub_cancel] at h
  exact ⟨k, by nlinarith⟩

theorem three_dvd_odd_step_triple_product (n : ℕ) : 3 ∣ n * (n + 2) * (n + 4) := by
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;>
    simp [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, Nat.add_mod, h]

end NumberTheory
