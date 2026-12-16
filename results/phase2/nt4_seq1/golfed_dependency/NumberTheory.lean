import Mathlib

namespace NumberTheory

theorem card_divisors_prime_pow (p k : ℕ) (hp : Nat.Prime p) : (Nat.divisors (p ^ k)).card = k + 1 := by simp [Nat.divisors_prime_pow hp]

theorem not_prime_mul_of_two_le (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) : ¬ Nat.Prime (a * b) := Nat.not_prime_mul (by omega) (by omega)

theorem padicValNat_prime_factorial (p : ℕ) (hp : Nat.Prime p) : padicValNat p (Nat.factorial p) = 1 := by
  have h1 : ¬ p ∣ (p - 1).factorial := by
    rw [hp.dvd_factorial]
    have := hp.two_le
    omega
  have h2 : Nat.factorial p = p * (p - 1).factorial := (Nat.mul_factorial_pred hp.ne_zero).symm
  have h4 : (p * (p - 1).factorial).factorization p = 1 + 0 := by
    rw [Nat.factorization_mul hp.ne_zero (Nat.factorial_ne_zero _),
      Finsupp.add_apply, hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd h1]
  have h5 := Nat.factorization_def (p * (p - 1).factorial) hp
  rw [h2]
  rw [h4] at h5
  first
    | (have h6 := h5.symm; omega)
    | exact h5.symm
    | simpa using h5.symm
    | (simp [padicValNat] at h5 ⊢; omega)

theorem three_dvd_odd_step_triple_product (n : ℕ) : 3 ∣ n * (n + 2) * (n + 4) := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, Nat.mul_mod n, Nat.add_mod n, Nat.add_mod n 4]
  have := Nat.mod_lt n (show 3 > 0 by norm_num)
  interval_cases n % 3 <;> rfl

theorem prime_dvd_sq_sub_sq_int (p : ℕ) (a b : ℤ) (hp : Nat.Prime p) (h : (p : ℤ) ∣ a ^ 2 - b ^ 2) : (p : ℤ) ∣ a - b ∨ (p : ℤ) ∣ a + b := (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd (by convert h using 2; ring)

theorem nat_lcm_eq_mul_iff_coprime (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : Nat.lcm a b = a * b ↔ Nat.Coprime a b := ⟨fun h => Nat.eq_of_mul_eq_mul_right (Nat.mul_pos ha hb) (by have := Nat.gcd_mul_lcm a b; rw [h] at this; rw [one_mul]; exact this), Nat.Coprime.lcm_eq_mul⟩

theorem int_bezout_exists (a b : ℤ) : ∃ x y : ℤ, (Int.gcd a b : ℤ) = a * x + b * y := ⟨_, _, Int.gcd_eq_gcd_ab a b⟩

theorem prime_dvd_choose_prime_self (p k : ℕ) (hp : Nat.Prime p) (hk0 : 0 < k) (hkp : k < p) : p ∣ Nat.choose p k := hp.dvd_choose_self hk0.ne' hkp

theorem not_seven_dvd_two_pow_add_one (n : ℕ) : ¬ 7 ∣ 2 ^ n + 1 := by
  have h : 2 ^ n % 7 = 1 ∨ 2 ^ n % 7 = 2 ∨ 2 ^ n % 7 = 4 := by
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ]; omega
  omega

theorem totient_thirty_six : Nat.totient 36 = 12 := rfl

theorem prime_two_pow_thirteen_sub_one_and_not_prime_two_pow_nine_sub_one : Nat.Prime (2 ^ 13 - 1) ∧ ¬ Nat.Prime (2 ^ 9 - 1) := by norm_num

theorem seven_dvd_two_pow_three_mul_sub_one (n : ℕ) : 7 ∣ 2 ^ (3 * n) - 1 := by
  rw [pow_mul]
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))).1 (by simpa using (Nat.ModEq.pow n (show 2^3 ≡ 1 [MOD 7] by decide)).symm)

theorem five_pow_hundred_mod_thirteen : (5 : ℕ) ^ 100 % 13 = 1 := rfl

theorem exists_sq_sub_sq_of_odd (n : ℤ) (h : Odd n) : ∃ a b : ℤ, n = a ^ 2 - b ^ 2 := h.elim fun k hk => ⟨k + 1, k, by linear_combination hk⟩

theorem totient_two_mul_odd_prime (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : Nat.totient (2 * p) = p - 1 := by
  rw [Nat.totient_mul ((Nat.coprime_primes Nat.prime_two hp).2 h.symm), Nat.totient_prime hp, Nat.totient_two, one_mul]

theorem not_prime_two_pow_add_one_of_odd (n : ℕ) (hodd : Odd n) (h : 1 < n) : ¬ Nat.Prime (2 ^ n + 1) := by
  intro hp
  have h3 := hodd.nat_add_dvd_pow_add_pow 2 1
  rw [one_pow] at h3
  have h5 := hp.eq_one_or_self_of_dvd _ h3
  have h6 : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h
  have h7 : (2:ℕ) ^ 2 = 4 := by norm_num
  omega

theorem three_dvd_iff_three_dvd_digit_sum (n : ℕ) : 3 ∣ n ↔ 3 ∣ (Nat.digits 10 n).sum := Nat.three_dvd_iff n

theorem three_dvd_pythagorean_leg_product (x y z : ℤ) (h : x ^ 2 + y ^ 2 = z ^ 2) : 3 ∣ x * y := by
  have key : ∀ a b c : ZMod 3, a ^ 2 + b ^ 2 = c ^ 2 → a * b = 0 := by decide
  have h1 := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at h1
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x * y) 3).mp (by push_cast; exact key _ _ _ h1)

theorem not_three_dvd_sq_add_one (n : ℤ) : ¬ ((3 : ℤ) ∣ n ^ 2 + 1) := by
  intro hd
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 2 + 1) 3).mpr (by exact_mod_cast hd)
  push_cast at h2
  exact (by decide : ∀ a : ZMod 3, a ^ 2 + 1 ≠ 0) _ h2

theorem squarefree_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Squarefree (p * q) := (Nat.squarefree_mul ((Nat.coprime_primes hp hq).2 h)).2 ⟨hp.squarefree, hq.squarefree⟩

lemma cube_mod_nine_aux (x : ℤ) : x ^ 3 % 9 = 0 ∨ x ^ 3 % 9 = 1 ∨ x ^ 3 % 9 = 8 := by
  have : 0 ≤ x % 9 := by omega
  have : x % 9 < 9 := by omega
  interval_cases h : x % 9 <;> simp [pow_succ, Int.mul_emod, h]

theorem sum_three_cubes_mod_nine (x y z : ℤ) : (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 4 ∧ (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 5 := by
  have := cube_mod_nine_aux x
  have := cube_mod_nine_aux y
  have := cube_mod_nine_aux z
  constructor <;> omega

theorem card_divisors_of_prime (p : ℕ) (hp : Nat.Prime p) : (Nat.divisors p).card = 2 := by rw [hp.divisors, Finset.card_pair hp.one_lt.ne]

theorem gcd_self_add_two_dvd_two (n : ℕ) : Nat.gcd n (n + 2) ∣ 2 := (Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _)

lemma sq_mod_four_aux_two (x : ℤ) : (x % 2 = 0 ∧ x ^ 2 % 4 = 0) ∨ (x % 2 = 1 ∧ x ^ 2 % 4 = 1) := by
  rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h | h | h | h <;>
    [left; right; left; right] <;>
    exact ⟨by omega, by simp [pow_succ, Int.mul_emod, h]⟩

theorem two_dvd_both_of_four_dvd_sum_two_squares (x y : ℤ) (h : (4 : ℤ) ∣ x ^ 2 + y ^ 2) : (2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ y := by
  have := sq_mod_four_aux_two x
  have := sq_mod_four_aux_two y
  omega

theorem not_exists_three_five_representation_seven : ¬ ∃ a b : ℕ, 7 = 3 * a + 5 * b := by simp; omega

theorem cube_mod_seven_cases (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  have h := Int.emod_nonneg n (by omega : (7:ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos n (by omega : (0:ℤ) < 7)
  interval_cases hn : n % 7 using h, h2 <;> simp [pow_succ, Int.mul_emod, hn]

theorem prime_sum_two_squares_of_mod_four_eq_one (p : ℕ) (hp : Nat.Prime p) (h : p % 4 = 1) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := @Nat.Prime.sq_add_sq _ ⟨hp⟩ (by omega)

theorem twenty_five_dvd_iff_twenty_five_dvd_mod_hundred (n : ℕ) : 25 ∣ n ↔ 25 ∣ n % 100 := by
  omega

theorem three_pow_hundred_mod_seven : (3 : ℕ) ^ 100 % 7 = 4 := by norm_num

theorem not_seven_dvd_sq_add_one (n : ℤ) : ¬ ((7 : ℤ) ∣ n ^ 2 + 1) := by
  rw [Int.dvd_iff_emod_eq_zero, Int.add_emod, pow_two, Int.mul_emod]
  have h := Int.emod_nonneg n (by decide : (7:ℤ) ≠ 0)
  have := Int.emod_lt_of_pos n (by decide : (0:ℤ) < 7)
  interval_cases n % 7 <;> omega

theorem dvd_sum_range_of_odd (n : ℕ) (h : Odd n) : n ∣ ∑ i ∈ Finset.range n, i := by
  obtain ⟨k, rfl⟩ := h
  rw [Finset.sum_range_id, Nat.add_sub_cancel, mul_left_comm, Nat.mul_div_cancel_left _ two_pos]
  exact dvd_mul_right _ _

theorem zmod_isSquare_neg_one_iff (p : ℕ) [Fact p.Prime] : IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff

end NumberTheory
