import Mathlib

namespace NumberTheory

theorem int_bezout_exists (a b : ℤ) : ∃ x y : ℤ, (Int.gcd a b : ℤ) = a * x + b * y := ⟨_, _, Int.gcd_eq_gcd_ab a b⟩

theorem card_divisors_of_prime (p : ℕ) (hp : Nat.Prime p) : (Nat.divisors p).card = 2 := hp.divisors ▸ Finset.card_pair hp.one_lt.ne

theorem three_dvd_iff_three_dvd_digit_sum (n : ℕ) : 3 ∣ n ↔ 3 ∣ (Nat.digits 10 n).sum := Nat.three_dvd_iff n

theorem pow_emod_reduce (n m : ℤ) (k : ℕ) : n ^ k % m = (n % m) ^ k % m :=
  ((Int.mod_modEq n m).pow k).symm

theorem sum_three_cubes_mod_nine (x y z : ℤ) : (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 4 ∧ (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 5 := by
  have h : ∀ a : ℤ, a^3 % 9 = 0 ∨ a^3 % 9 = 1 ∨ a^3 % 9 = 8 := by
    intro a
    rw [pow_emod_reduce]
    have h0 := Int.emod_nonneg a (by decide : (9:ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos a (by decide : (0:ℤ) < 9)
    interval_cases a % 9 <;> simp
  have hx := h x
  have hy := h y
  have hz := h z
  generalize x^3 = a at *
  generalize y^3 = b at *
  generalize z^3 = c at *
  omega

theorem three_dvd_pythagorean_leg_product (x y z : ℤ) (h : x ^ 2 + y ^ 2 = z ^ 2) : 3 ∣ x * y := by
  have h1 : (x^2 + y^2) % 3 = z^2 % 3 := by rw [h]
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  have hz : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
  rw [Int.add_emod, pow_emod_reduce x, pow_emod_reduce y, pow_emod_reduce z] at h1
  rw [Int.dvd_iff_emod_eq_zero, Int.mul_emod]
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rcases hz with hz | hz | hz <;>
    simp [hx, hy, hz] at h1 ⊢

theorem not_three_dvd_sq_add_one (n : ℤ) : ¬ ((3 : ℤ) ∣ n ^ 2 + 1) := by
  intro h
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 h
  push_cast at this
  generalize (n : ZMod 3) = x at this
  revert x
  decide

theorem gcd_self_add_two_dvd_two (n : ℕ) : Nat.gcd n (n + 2) ∣ 2 := (Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _)

theorem card_divisors_prime_pow (p k : ℕ) (hp : Nat.Prime p) : (Nat.divisors (p ^ k)).card = k + 1 := by simp [Nat.divisors_prime_pow hp]

theorem prime_dvd_sq_sub_sq_int (p : ℕ) (a b : ℤ) (hp : Nat.Prime p) (h : (p : ℤ) ∣ a ^ 2 - b ^ 2) : (p : ℤ) ∣ a - b ∨ (p : ℤ) ∣ a + b := (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd (by convert h using 1; ring)

theorem dvd_sum_range_of_odd (n : ℕ) (h : Odd n) : n ∣ ∑ i ∈ Finset.range n, i := by
  obtain ⟨k, rfl⟩ := h
  rw [Finset.sum_range_id, Nat.add_sub_cancel, mul_left_comm, Nat.mul_div_cancel_left _ two_pos]
  exact dvd_mul_right _ _

theorem not_seven_dvd_two_pow_add_one (n : ℕ) : ¬ 7 ∣ 2 ^ n + 1 := by
  have h : ∀ n : ℕ, 2 ^ n % 7 = 1 ∨ 2 ^ n % 7 = 2 ∨ 2 ^ n % 7 = 4 := by
    intro n
    induction n <;> simp [pow_succ] <;> omega
  have := h n
  omega

theorem squarefree_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Squarefree (p * q) := Nat.squarefree_mul_iff.mpr ⟨(Nat.coprime_primes hp hq).mpr h, hp.squarefree, hq.squarefree⟩

theorem cube_mod_seven_cases (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  rw [pow_emod_reduce]
  have h1 := Int.emod_nonneg n (by decide : (7:ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos n (by decide : (0:ℤ) < 7)
  interval_cases n % 7 <;> norm_num

theorem totient_thirty_six : Nat.totient 36 = 12 := by decide

theorem three_pow_hundred_mod_seven : (3 : ℕ) ^ 100 % 7 = 4 := rfl

theorem not_exists_three_five_representation_seven : ¬ ∃ a b : ℕ, 7 = 3 * a + 5 * b := by
  rintro ⟨a, b, h⟩
  omega

theorem not_prime_mul_of_two_le (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) : ¬ Nat.Prime (a * b) := Nat.not_prime_mul (by omega) (by omega)

theorem exists_sq_sub_sq_of_odd (n : ℤ) (h : Odd n) : ∃ a b : ℤ, n = a ^ 2 - b ^ 2 := by obtain ⟨k, rfl⟩ := h; exact ⟨k + 1, k, by ring⟩

theorem prime_sum_two_squares_of_mod_four_eq_one (p : ℕ) (hp : Nat.Prime p) (h : p % 4 = 1) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := @Nat.Prime.sq_add_sq _ ⟨hp⟩ (by omega)

theorem zmod_isSquare_neg_one_iff (p : ℕ) [Fact p.Prime] : IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff

theorem nat_lcm_eq_mul_iff_coprime (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : Nat.lcm a b = a * b ↔ Nat.Coprime a b := ⟨fun h => Nat.eq_of_mul_eq_mul_right (Nat.mul_pos ha hb) (by rw [one_mul]; simpa only [h] using Nat.gcd_mul_lcm a b), Nat.Coprime.lcm_eq_mul⟩

theorem not_prime_two_pow_add_one_of_odd (n : ℕ) (hodd : Odd n) (h : 1 < n) : ¬ Nat.Prime (2 ^ n + 1) := by
  intro hp
  have h4 : 3 = 2^n+1 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (by simpa using Odd.nat_add_dvd_pow_add_pow 2 1 hodd)
  have h5 : 2^2 ≤ 2^n := Nat.pow_le_pow_right two_pos h
  omega

theorem five_pow_hundred_mod_thirteen : (5 : ℕ) ^ 100 % 13 = 1 := rfl

theorem not_seven_dvd_sq_add_one (n : ℤ) : ¬ ((7 : ℤ) ∣ n ^ 2 + 1) := by
  intro h
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).2 h
  push_cast at this
  generalize (n : ZMod 7) = x at this
  revert x
  decide

theorem two_dvd_both_of_four_dvd_sum_two_squares (x y : ℤ) (h : (4 : ℤ) ∣ x ^ 2 + y ^ 2) : (2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨a, rfl | rfl⟩ := Int.even_or_odd' x <;>
  obtain ⟨b, rfl | rfl⟩ := Int.even_or_odd' y
  · exact ⟨⟨a, rfl⟩, b, rfl⟩
  all_goals exfalso; ring_nf at hc; omega

theorem totient_two_mul_odd_prime (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : Nat.totient (2 * p) = p - 1 := by
  rw [Nat.totient_mul ((Nat.coprime_primes Nat.prime_two hp).2 h.symm), Nat.totient_two, Nat.totient_prime hp, one_mul]

theorem prime_dvd_choose_prime_self (p k : ℕ) (hp : Nat.Prime p) (hk0 : 0 < k) (hkp : k < p) : p ∣ Nat.choose p k := hp.dvd_choose_self hk0.ne' hkp

theorem three_dvd_odd_step_triple_product (n : ℕ) : 3 ∣ n * (n + 2) * (n + 4) := by
  apply Nat.dvd_of_mod_eq_zero
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem prime_two_pow_thirteen_sub_one_and_not_prime_two_pow_nine_sub_one : Nat.Prime (2 ^ 13 - 1) ∧ ¬ Nat.Prime (2 ^ 9 - 1) := by norm_num

theorem twenty_five_dvd_iff_twenty_five_dvd_mod_hundred (n : ℕ) : 25 ∣ n ↔ 25 ∣ n % 100 := by
  omega

end NumberTheory
