import Mathlib

namespace NumberTheory

theorem int_dvd_of_dvd_add_left (a b c : ℤ) (h : a ∣ b + c) (hb : a ∣ b) : a ∣ c := (dvd_add_right hb).1 h

theorem int_eq_or_eq_neg_of_dvd_antisymm (a b : ℤ) (h1 : a ∣ b) (h2 : b ∣ a) : a = b ∨ a = -b := Int.natAbs_eq_natAbs_iff.mp (Int.natAbs_eq_of_dvd_dvd h1 h2)

theorem int_natAbs_le_of_dvd_of_ne_zero (a b : ℤ) (h : a ∣ b) (hb : b ≠ 0) : a.natAbs ≤ b.natAbs := Int.natAbs_le_of_dvd_ne_zero h hb

theorem int_mul_eq_one_cases (a b : ℤ) (h : a * b = 1) : (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1) := Int.eq_one_or_neg_one_of_mul_eq_one' h

theorem int_two_dvd_add_iff (a b : ℤ) : 2 ∣ a + b ↔ (2 ∣ a ↔ 2 ∣ b) := by
  omega

theorem eight_dvd_odd_sq_sub_one (n : ℤ) (h : Odd n) : 8 ∣ n ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self k
  exact ⟨m, by linear_combination 4 * hm⟩

theorem seven_dvd_eight_pow_sub_one (n : ℕ) : 7 ∣ 8 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

theorem nine_dvd_ten_pow_sub_one (n : ℕ) : 9 ∣ 10 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

theorem dvd_133_eleven_twelve_pow (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 11^(n+1+2) + 12^(2*(n+1)+1) = 11*(11^(n+2)+12^(2*n+1)) + 133*12^(2*n+1) by ring]
    exact (ih.mul_left _).add (dvd_mul_right _ _)

theorem gcd_eq_one_of_mul_eq_mul_add_one (x y c d : ℕ) (h : c * x = d * y + 1) : Nat.gcd x y = 1 :=
  Nat.dvd_one.mp ((Nat.dvd_add_right ((Nat.gcd_dvd_right x y).mul_left d)).mp
    (by rw [← h]; exact (Nat.gcd_dvd_left x y).mul_left c))

theorem gcd_self_succ_eq_one (n : ℕ) : Nat.gcd n (n + 1) = 1 := by
  rw [Nat.gcd_comm]; exact gcd_eq_one_of_mul_eq_mul_add_one _ _ 1 1 (by ring)

theorem gcd_linear_forms_eq_one (n : ℕ) : Nat.gcd (3 * n + 2) (5 * n + 3) = 1 := gcd_eq_one_of_mul_eq_mul_add_one _ _ 5 3 (by ring)

theorem gcd_two_mul_add_one_self_eq_one (n : ℕ) : Nat.gcd (2 * n + 1) n = 1 := gcd_eq_one_of_mul_eq_mul_add_one _ _ 1 2 (by ring)

theorem gcd_dvd_lcm_nat (a b : ℕ) : Nat.gcd a b ∣ Nat.lcm a b := (Nat.gcd_dvd_left a b).trans (Nat.dvd_lcm_left a b)

theorem coprime_add_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a + b) (a * b) := Nat.Coprime.mul_right (Nat.coprime_self_add_left.2 h.symm) (Nat.coprime_add_self_left.2 h)

theorem int_bezout_exists (a b : ℤ) : ∃ x y : ℤ, a * x + b * y = (Int.gcd a b : ℤ) := ⟨_, _, (a.gcd_eq_gcd_ab b).symm⟩

theorem int_gcd_add_sub_dvd_two (a b : ℤ) (h : Int.gcd a b = 1) : (Int.gcd (a + b) (a - b) : ℤ) ∣ 2 := by
  have h1 : ((Int.gcd (a + b) (a - b) : ℕ) : ℤ) ∣ 2 * a := by
    convert dvd_add (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..) using 1; ring
  have h2 : ((Int.gcd (a + b) (a - b) : ℕ) : ℤ) ∣ 2 * b := by
    convert dvd_sub (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..) using 1; ring
  have := Int.dvd_gcd h1 h2
  simp [Int.gcd_mul_left, h] at this
  exact_mod_cast this

theorem isCoprime_add_mul_of_isCoprime (a b : ℤ) (h : IsCoprime a b) : IsCoprime (a + b) (a * b) := by
  obtain ⟨u, v, huv⟩ := h
  exact IsCoprime.mul_right ⟨v, u - v, by linear_combination huv⟩ ⟨u, v - u, by linear_combination huv⟩

theorem card_divisors_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : (Nat.divisors (a * b)).card = (Nat.divisors a).card * (Nat.divisors b).card := by
  first
    | exact Nat.Coprime.card_divisors_mul h
    | simpa [ArithmeticFunction.sigma_zero_apply] using (ArithmeticFunction.isMultiplicative_sigma (k := 0)).map_mul_of_coprime h

theorem gcd_dvd_nat_sub (a b : ℕ) : Nat.gcd a b ∣ a - b := by
  first
    | exact Nat.dvd_sub (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
    | exact Nat.dvd_sub' (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)

theorem int_sq_mod_four_eq_mod_two (n : ℤ) : n ^ 2 % 4 = n % 2 := by
  have h2 : n ^ 2 % 4 = (n % 4) ^ 2 % 4 := by rw [pow_two, pow_two, Int.mul_emod]
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h|h|h|h <;> rw [h] at h2 <;> norm_num at h2 <;> omega

theorem int_sq_mod_four (n : ℤ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  have := int_sq_mod_four_eq_mod_two n
  omega

theorem int_sq_mod_three (n : ℤ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  rw [pow_two, Int.mul_emod]
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;> simp [h]

theorem int_sq_mod_eight (n : ℤ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  rw [pow_two, Int.mul_emod]
  have := Int.emod_nonneg n (by norm_num : (8:ℤ) ≠ 0)
  have := Int.emod_lt_of_pos n (by norm_num : (0:ℤ) < 8)
  interval_cases n % 8 <;> omega

theorem sum_two_squares_mod_four_ne_three (a b : ℤ) : (a ^ 2 + b ^ 2) % 4 ≠ 3 := by
  have := int_sq_mod_four_eq_mod_two a
  have := int_sq_mod_four_eq_mod_two b
  omega

theorem seven_dvd_sum_squares_imp (x y : ℤ) (h : 7 ∣ x ^ 2 + y ^ 2) : 7 ∣ x ∧ 7 ∣ y := by
  have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).2 (by exact_mod_cast h)
  push_cast at h1
  simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using
    (by decide : ∀ a b : ZMod 7, a^2 + b^2 = 0 → a = 0 ∧ b = 0) _ _ h1

theorem int_cube_modEq_self_mod_six (a : ℤ) : Int.ModEq 6 (a ^ 3) a := by
  unfold Int.ModEq
  have h : a % 6 = 0 ∨ a % 6 = 1 ∨ a % 6 = 2 ∨ a % 6 = 3 ∨ a % 6 = 4 ∨ a % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;> simp [pow_succ, Int.mul_emod, h]

theorem ten_pow_modEq_one_mod_nine (n : ℕ) : Nat.ModEq 9 (10 ^ n) 1 := by simpa using (by decide : Nat.ModEq 9 10 1).pow n

theorem fermat_little_modEq (p : ℕ) (hp : p.Prime) (a : ℕ) : Nat.ModEq p (a ^ p) a := by
  have := Fact.mk hp
  rw [← ZMod.natCast_eq_natCast_iff]
  simp [ZMod.pow_card]

theorem neg_one_not_square_mod_prime_three_mod_four (p : ℕ) (hp : p.Prime) (h : p % 4 = 3) : ¬ ∃ x : ℤ, Int.ModEq (p : ℤ) (x ^ 2) (-1) := by
  rintro ⟨x, hx⟩
  haveI := Fact.mk hp
  have h1 := (ZMod.intCast_eq_intCast_iff _ _ p).2 hx
  push_cast at h1
  exact ZMod.exists_sq_eq_neg_one_iff.1 ⟨(x : ZMod p), by linear_combination -h1⟩ h

theorem zmod_five_fourth_pow_values (a : ZMod 5) : a ^ 4 = 0 ∨ a ^ 4 = 1 := by
  revert a
  decide

theorem prime_dvd_twelve (p : ℕ) (hp : p.Prime) (h : p ∣ 12) : p = 2 ∨ p = 3 := by
  have := Nat.le_of_dvd (by norm_num) h
  interval_cases p <;> norm_num at *
end NumberTheory
