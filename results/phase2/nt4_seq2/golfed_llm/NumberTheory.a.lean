import Mathlib

namespace NumberTheory

theorem prime_sum_two_squares_of_mod_four_eq_one (p : ℕ) (hp : Nat.Prime p) (h : p % 4 = 1) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := @Nat.Prime.sq_add_sq _ ⟨hp⟩ (by omega)

theorem three_dvd_pythagorean_leg_product (x y z : ℤ) (h : x ^ 2 + y ^ 2 = z ^ 2) : 3 ∣ x * y := by
  have key : ∀ a b c : ZMod 3, a ^ 2 + b ^ 2 = c ^ 2 → a * b = 0 := by decide
  have h3 : ((x : ZMod 3)) ^ 2 + (y : ZMod 3) ^ 2 = (z : ZMod 3) ^ 2 := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 3) h
  have h4 := key _ _ _ h3
  have h5 : ((x * y : ℤ) : ZMod 3) = 0 := by
    push_cast
    exact h4
  have h6 := (ZMod.intCast_zmod_eq_zero_iff_dvd (x * y) 3).mp h5
  exact_mod_cast h6

theorem seven_dvd_two_pow_three_mul_sub_one (n : ℕ) : 7 ∣ 2 ^ (3 * n) - 1 := by
  simpa [pow_mul] using (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by decide) n)).mp (Nat.ModEq.pow n (by decide : 8 ≡ 1 [MOD 7])).symm

theorem prime_two_pow_thirteen_sub_one_and_not_prime_two_pow_nine_sub_one : Nat.Prime (2 ^ 13 - 1) ∧ ¬ Nat.Prime (2 ^ 9 - 1) := by norm_num

theorem three_pow_hundred_mod_seven : (3 : ℕ) ^ 100 % 7 = 4 := rfl

theorem not_prime_mul_of_two_le (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) : ¬ Nat.Prime (a * b) := Nat.not_prime_mul (by omega) (by omega)

theorem nat_lcm_eq_mul_iff_coprime (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : Nat.lcm a b = a * b ↔ Nat.Coprime a b := ⟨fun h => Nat.eq_of_mul_eq_mul_right (Nat.mul_pos ha hb) (by rw [one_mul]; nth_rw 1 [← h]; exact Nat.gcd_mul_lcm a b), Nat.Coprime.lcm_eq_mul⟩

theorem prime_dvd_sq_sub_sq_int (p : ℕ) (a b : ℤ) (hp : Nat.Prime p) (h : (p : ℤ) ∣ a ^ 2 - b ^ 2) : (p : ℤ) ∣ a - b ∨ (p : ℤ) ∣ a + b := (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd (by convert h using 1; ring)

theorem prime_dvd_choose_prime_self (p k : ℕ) (hp : Nat.Prime p) (hk0 : 0 < k) (hkp : k < p) : p ∣ Nat.choose p k := hp.dvd_choose_self hk0.ne' hkp

theorem three_dvd_iff_three_dvd_digit_sum (n : ℕ) : 3 ∣ n ↔ 3 ∣ (Nat.digits 10 n).sum := Nat.three_dvd_iff n

theorem totient_thirty_six : Nat.totient 36 = 12 := rfl

theorem squarefree_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Squarefree (p * q) := Nat.squarefree_mul_iff.2 ⟨(Nat.coprime_primes hp hq).2 h, hp.prime.irreducible.squarefree, hq.prime.irreducible.squarefree⟩

theorem dvd_sum_range_of_odd (n : ℕ) (h : Odd n) : n ∣ ∑ i ∈ Finset.range n, i := by
  obtain ⟨k, rfl⟩ := h
  have h1 := Finset.sum_range_id_mul_two (2 * k + 1)
  rw [Nat.add_sub_cancel] at h1
  exact ⟨k, by linarith⟩

theorem exists_sq_sub_sq_of_odd (n : ℤ) (h : Odd n) : ∃ a b : ℤ, n = a ^ 2 - b ^ 2 := by obtain ⟨k, rfl⟩ := h; exact ⟨k + 1, k, by ring⟩

theorem gcd_self_add_two_dvd_two (n : ℕ) : Nat.gcd n (n + 2) ∣ 2 := (Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _)

theorem card_divisors_prime_pow (p k : ℕ) (hp : Nat.Prime p) : (Nat.divisors (p ^ k)).card = k + 1 := by simp [Nat.divisors_prime_pow hp]

theorem card_divisors_of_prime (p : ℕ) (hp : Nat.Prime p) : (Nat.divisors p).card = 2 := by rw [hp.divisors, Finset.card_pair hp.one_lt.ne]

theorem not_seven_dvd_sq_add_one (n : ℤ) : ¬ ((7 : ℤ) ∣ n ^ 2 + 1) := by
  intro h
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).2 h
  push_cast at this
  generalize (n : ZMod 7) = a at this
  revert a
  decide

theorem int_bezout_exists (a b : ℤ) : ∃ x y : ℤ, (Int.gcd a b : ℤ) = a * x + b * y := ⟨_, _, a.gcd_eq_gcd_ab b⟩

theorem five_pow_hundred_mod_thirteen : (5 : ℕ) ^ 100 % 13 = 1 := by norm_num

lemma cube_mod_nine_aux (x : ℤ) : x ^ 3 % 9 = 0 ∨ x ^ 3 % 9 = 1 ∨ x ^ 3 % 9 = 8 := by
  have : x % 9 < 9 := by omega
  have : 0 ≤ x % 9 := by omega
  rw [pow_succ, pow_two, Int.mul_emod, Int.mul_emod x x]
  interval_cases x % 9 <;> norm_num

theorem sum_three_cubes_mod_nine (x y z : ℤ) : (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 4 ∧ (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 5 := by
  have := cube_mod_nine_aux x
  have := cube_mod_nine_aux y
  have := cube_mod_nine_aux z
  omega

theorem two_dvd_both_of_four_dvd_sum_two_squares (x y : ℤ) (h : (4 : ℤ) ∣ x ^ 2 + y ^ 2) : (2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ y := by
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' x <;> obtain ⟨m, hm | hm⟩ := Int.even_or_odd' y <;> subst hk hm <;> ring_nf at h <;> omega

theorem totient_two_mul_odd_prime (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : Nat.totient (2 * p) = p - 1 := by
  rw [Nat.totient_mul ((Nat.coprime_primes Nat.prime_two hp).mpr h.symm), Nat.totient_prime hp, Nat.totient_two, one_mul]

theorem not_prime_two_pow_add_one_of_odd (n : ℕ) (hodd : Odd n) (h : 1 < n) : ¬ Nat.Prime (2 ^ n + 1) := by
  intro hp
  have h1 := hp.eq_one_or_self_of_dvd 3 (by simpa using hodd.nat_add_dvd_pow_add_pow 2 1)
  have h2 : 2 ^ 1 < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) h
  generalize 2 ^ n = N at *
  omega

theorem three_dvd_odd_step_triple_product (n : ℕ) : 3 ∣ n * (n + 2) * (n + 4) := by
  apply Nat.dvd_of_mod_eq_zero
  have := Nat.mod_lt n (show 3 > 0 by norm_num)
  interval_cases h : n % 3 <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem zmod_isSquare_neg_one_iff (p : ℕ) [Fact p.Prime] : IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff

theorem not_exists_three_five_representation_seven : ¬ ∃ a b : ℕ, 7 = 3 * a + 5 * b := by
  rintro ⟨a, b, h⟩
  omega

theorem cube_mod_seven_cases (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  have : 0 ≤ n % 7 := by omega
  have : n % 7 < 7 := by omega
  interval_cases h : n % 7 <;> simp [pow_succ, Int.mul_emod, h]

theorem twenty_five_dvd_iff_twenty_five_dvd_mod_hundred (n : ℕ) : 25 ∣ n ↔ 25 ∣ n % 100 := by
  omega

theorem not_three_dvd_sq_add_one (n : ℤ) : ¬ ((3 : ℤ) ∣ n ^ 2 + 1) := by
  intro h
  have h5 := (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 2 + 1) 3).mpr h
  push_cast at h5
  generalize (n : ZMod 3) = a at h5
  revert a
  decide

theorem not_seven_dvd_two_pow_add_one (n : ℕ) : ¬ 7 ∣ 2 ^ n + 1 := by
  have h : ∀ n, 2 ^ n % 7 = 1 ∨ 2 ^ n % 7 = 2 ∨ 2 ^ n % 7 = 4 := fun n => by
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ]; omega
  have := h n
  omega

end NumberTheory
