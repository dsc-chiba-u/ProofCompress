import Mathlib

namespace NumberTheory

theorem int_dvd_of_dvd_add_left (a b c : ℤ) (h : a ∣ b + c) (hb : a ∣ b) : a ∣ c := (dvd_add_right hb).1 h

theorem int_eq_or_eq_neg_of_dvd_antisymm (a b : ℤ) (h1 : a ∣ b) (h2 : b ∣ a) : a = b ∨ a = -b := Int.natAbs_eq_natAbs_iff.mp (Int.natAbs_eq_of_dvd_dvd h1 h2)

theorem int_natAbs_le_of_dvd_of_ne_zero (a b : ℤ) (h : a ∣ b) (hb : b ≠ 0) : a.natAbs ≤ b.natAbs := Int.natAbs_le_of_dvd_ne_zero h hb

theorem int_sq_dvd_sq_iff_dvd (a b : ℤ) : a ^ 2 ∣ b ^ 2 ↔ a ∣ b := Int.pow_dvd_pow_iff two_ne_zero

theorem int_pow_dvd_pow_iff_dvd_of_ne_zero (a b : ℤ) (n : ℕ) (hn : n ≠ 0) : a ^ n ∣ b ^ n ↔ a ∣ b := Int.pow_dvd_pow_iff hn

theorem int_eq_one_or_neg_one_of_dvd_one (a : ℤ) (h : a ∣ 1) : a = 1 ∨ a = -1 := by
  exact Int.isUnit_iff.mp (isUnit_of_dvd_one h)

theorem int_mul_eq_one_cases (a b : ℤ) (h : a * b = 1) : (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1) := Int.eq_one_or_neg_one_of_mul_eq_one' h

theorem int_sub_dvd_sq_sub_sq (a b : ℤ) : a - b ∣ a ^ 2 - b ^ 2 := sub_dvd_pow_sub_pow a b 2

theorem int_sub_one_dvd_pow_sub_one (a : ℤ) (n : ℕ) : a - 1 ∣ a ^ n - 1 := by simpa using sub_dvd_pow_sub_pow a 1 n

theorem int_add_one_dvd_odd_pow_add_one (a : ℤ) (n : ℕ) (h : Odd n) : a + 1 ∣ a ^ n + 1 := by simpa using Odd.add_dvd_pow_add_pow a 1 h

theorem int_two_dvd_add_iff (a b : ℤ) : 2 ∣ a + b ↔ (2 ∣ a ↔ 2 ∣ b) := by
  omega

theorem even_sq_add_self (n : ℕ) : Even (n ^ 2 + n) := by rw [sq, ← Nat.mul_succ]; exact Nat.even_mul_succ_self n

theorem two_dvd_mul_succ (n : ℕ) : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd

theorem six_dvd_mul_succ_mul_add_two (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  apply Nat.dvd_of_mod_eq_zero
  have := n.mod_lt (show 6 > 0 by omega)
  interval_cases h : n % 6 <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem dvd_pow_sub_self_of_zmod (m k : ℕ) [NeZero m] (h : ∀ x : ZMod m, x ^ k - x = 0) (n : ℤ) :
    (m : ℤ) ∣ n ^ k - n :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp (by push_cast; exact h _)

theorem six_dvd_cube_sub_self_int (n : ℤ) : 6 ∣ n ^ 3 - n := by exact_mod_cast dvd_pow_sub_self_of_zmod 6 3 (by decide) n

theorem thirty_dvd_fifth_pow_sub_self_int (n : ℤ) : 30 ∣ n ^ 5 - n := by exact_mod_cast dvd_pow_sub_self_of_zmod 30 5 (by decide) n

theorem three_dvd_cube_add_two_mul (n : ℕ) : 3 ∣ n ^ 3 + 2 * n := by
  apply Nat.dvd_of_mod_eq_zero
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;> simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h]

theorem six_dvd_cube_add_five_mul (n : ℕ) : 6 ∣ n ^ 3 + 5 * n := by
  apply Nat.dvd_of_mod_eq_zero
  have : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  rw [Nat.add_mod, Nat.pow_mod, Nat.mul_mod]
  interval_cases n % 6 <;> norm_num

theorem eight_dvd_odd_sq_sub_odd_sq (a b : ℤ) : Odd a → Odd b → 8 ∣ a ^ 2 - b ^ 2 := by
  rintro ⟨k, rfl⟩ ⟨l, rfl⟩
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self k
  obtain ⟨j, hj⟩ := Int.even_mul_succ_self l
  exact ⟨m - j, by linear_combination 4 * hm - 4 * hj⟩

theorem eight_dvd_odd_sq_sub_one (n : ℤ) (h : Odd n) : 8 ∣ n ^ 2 - 1 := by
  simpa using eight_dvd_odd_sq_sub_odd_sq n 1 h odd_one

theorem twentyfour_dvd_prime_sq_sub_one (p : ℕ) (hp : p.Prime) (h : 3 < p) : 24 ∣ p ^ 2 - 1 := by
  have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).not.2 (by omega)
  have h3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).not.2 (by omega)
  have key : p ^ 2 % 24 = 1 := by
    rw [sq, Nat.mul_mod]
    have := Nat.mod_lt p (show 24 > 0 by norm_num)
    interval_cases h : p % 24 <;> omega
  generalize p ^ 2 = q at key ⊢
  omega

theorem nat_dvd_succ_pow_sub_one' (a n : ℕ) : a ∣ (a + 1) ^ n - 1 := by
  have := int_sub_one_dvd_pow_sub_one (a + 1) n
  zify [Nat.one_le_pow n (a + 1) (by omega)]
  simpa using this

theorem six_dvd_seven_pow_sub_one (n : ℕ) : 6 ∣ 7 ^ n - 1 := nat_dvd_succ_pow_sub_one' 6 n

theorem seven_dvd_eight_pow_sub_one (n : ℕ) : 7 ∣ 8 ^ n - 1 := nat_dvd_succ_pow_sub_one' 7 n

theorem nine_dvd_ten_pow_sub_one (n : ℕ) : 9 ∣ 10 ^ n - 1 := nat_dvd_succ_pow_sub_one' 9 n

theorem five_dvd_two_pow_four_mul_sub_one (n : ℕ) : 5 ∣ 2 ^ (4 * n) - 1 := by
  rw [pow_mul]
  exact (by norm_num : 5 ∣ 15).trans (nat_dvd_succ_pow_sub_one' 15 n)

theorem four_dvd_five_pow_add_three (n : ℕ) : 4 ∣ 5 ^ n + 3 := by simp [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]

theorem dvd_133_eleven_twelve_pow (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 11^(n+1+2) + 12^(2*(n+1)+1) = 11*(11^(n+2)+12^(2*n+1)) + 133*12^(2*n+1) by ring]
    exact (ih.mul_left _).add (dvd_mul_right _ _)

theorem sixtyfour_dvd_nine_pow_sub_eight_mul_sub_one (n : ℕ) : (64 : ℤ) ∣ 9 ^ n - 8 * (n : ℤ) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨9*k+n, by push_cast; linear_combination 9 * hk⟩

theorem nine_dvd_four_pow_add_fifteen_mul_sub_one (n : ℕ) : 9 ∣ 4 ^ n + 15 * n - 1 := by
  induction n with
  | zero => norm_num
  | succ m ih =>
    have : 0 < 4^m := by positivity
    rw [pow_succ]
    omega

theorem three_dvd_or_three_dvd_sq_sub_one (n : ℤ) : 3 ∣ n ∨ 3 ∣ n ^ 2 - 1 := by
  rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, Int.sub_emod, pow_two, Int.mul_emod]
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h|h|h <;> simp [h]

theorem five_dvd_iff_last_digit (n : ℕ) : 5 ∣ n ↔ n % 10 = 0 ∨ n % 10 = 5 := by
  omega

theorem four_dvd_iff_four_dvd_mod_hundred (n : ℕ) : 4 ∣ n ↔ 4 ∣ n % 100 := by
  omega

theorem eight_dvd_iff_eight_dvd_mod_thousand (n : ℕ) : 8 ∣ n ↔ 8 ∣ n % 1000 := by
  omega

theorem gcd_self_succ_eq_one (n : ℕ) : Nat.gcd n (n + 1) = 1 := by simp

theorem gcd_self_add_two_dvd_two (n : ℕ) : Nat.gcd n (n + 2) ∣ 2 := (Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _)

theorem gcd_eq_one_of_mul_eq_mul_add_one (a b c d : ℕ) (h : c * a = d * b + 1) : Nat.gcd a b = 1 :=
  Nat.dvd_one.mp ((Nat.dvd_add_right ((Nat.gcd_dvd_right a b).mul_left d)).mp (by rw [← h]; exact (Nat.gcd_dvd_left a b).mul_left c))

theorem gcd_consecutive_odd_eq_one (n : ℕ) : Nat.gcd (2 * n + 1) (2 * n + 3) = 1 := by
  rw [Nat.gcd_comm]; exact gcd_eq_one_of_mul_eq_mul_add_one _ _ (n+1) (n+2) (by ring)

theorem gcd_add_self_right_eq (a b : ℕ) : Nat.gcd (a + b) b = Nat.gcd a b := by simp

theorem gcd_add_mul_right_eq (a b k : ℕ) : Nat.gcd (a + k * b) b = Nat.gcd a b := by simp

theorem gcd_linear_forms_eq_one (n : ℕ) : Nat.gcd (3 * n + 2) (5 * n + 3) = 1 := gcd_eq_one_of_mul_eq_mul_add_one _ _ 5 3 (by ring)

theorem gcd_two_mul_add_one_self_eq_one (n : ℕ) : Nat.gcd (2 * n + 1) n = 1 := gcd_eq_one_of_mul_eq_mul_add_one _ _ 1 2 (by ring)

theorem gcd_dvd_lcm_nat (a b : ℕ) : Nat.gcd a b ∣ Nat.lcm a b := (Nat.gcd_dvd_left a b).trans (Nat.dvd_lcm_left a b)

theorem coprime_add_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a + b) (a * b) := Nat.Coprime.mul_right (Nat.coprime_self_add_left.2 h.symm) (Nat.coprime_add_self_left.2 h)

theorem gcd_sq_sq_eq_one_of_gcd_eq_one (a b : ℕ) (h : Nat.gcd a b = 1) : Nat.gcd (a ^ 2) (b ^ 2) = 1 := Nat.Coprime.pow 2 2 h

theorem gcd_dvd_mul_gcd_mul_gcd (a b c : ℕ) : Nat.gcd a (b * c) ∣ Nat.gcd a b * Nat.gcd a c := gcd_mul_dvd_mul_gcd a b c

theorem coprime_div_gcd_div_gcd_nat (a b : ℕ) (h : 0 < Nat.gcd a b) : Nat.Coprime (a / Nat.gcd a b) (b / Nat.gcd a b) := Nat.coprime_div_gcd_div_gcd h

theorem lcm_self_succ_eq_mul (n : ℕ) : Nat.lcm n (n + 1) = n * (n + 1) := (Nat.coprime_self_add_right.2 (Nat.coprime_one_right n)).lcm_eq_mul

theorem gcd_eq_lcm_iff_eq (a b : ℕ) : Nat.gcd a b = Nat.lcm a b ↔ a = b := ⟨fun h => (Nat.dvd_antisymm (h ▸ Nat.dvd_lcm_left a b : a ∣ Nat.gcd a b) (Nat.gcd_dvd_left a b)).trans (Nat.dvd_antisymm (h ▸ Nat.dvd_lcm_right a b : b ∣ Nat.gcd a b) (Nat.gcd_dvd_right a b)).symm, by rintro rfl; simp⟩

theorem int_bezout_exists (a b : ℤ) : ∃ x y : ℤ, a * x + b * y = (Int.gcd a b : ℤ) := ⟨_, _, (a.gcd_eq_gcd_ab b).symm⟩

theorem linear_diophantine_solvable_iff (a b c : ℤ) : (∃ x y : ℤ, a * x + b * y = c) ↔ (Int.gcd a b : ℤ) ∣ c := ⟨fun ⟨x, y, h⟩ => h ▸ dvd_add ((Int.gcd_dvd_left ..).mul_right x) ((Int.gcd_dvd_right ..).mul_right y), fun ⟨k, hk⟩ => ⟨Int.gcdA a b * k, Int.gcdB a b * k, by rw [hk, Int.gcd_eq_gcd_ab]; ring⟩⟩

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

theorem odd_sq_modEq_one_mod_eight (a : ℤ) (h : Odd a) : Int.ModEq 8 (a ^ 2) 1 := Int.modEq_iff_dvd.2 (by simpa using eight_dvd_odd_sq_sub_odd_sq 1 a odd_one h)

theorem int_sq_mod_four (n : ℤ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h|h|h|h <;> simp [pow_two, Int.mul_emod, h]

theorem int_sq_mod_three (n : ℤ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  rw [pow_two, Int.mul_emod]
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;> simp [h]

theorem int_sq_mod_five (n : ℤ) : n ^ 2 % 5 = 0 ∨ n ^ 2 % 5 = 1 ∨ n ^ 2 % 5 = 4 := by
  rw [pow_two, Int.mul_emod]
  have : n % 5 < 5 := by omega
  have : 0 ≤ n % 5 := by omega
  interval_cases n % 5 <;> omega

theorem int_sq_mod_eight (n : ℤ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  rw [pow_two, Int.mul_emod]
  have := Int.emod_nonneg n (by norm_num : (8:ℤ) ≠ 0)
  have := Int.emod_lt_of_pos n (by norm_num : (0:ℤ) < 8)
  interval_cases n % 8 <;> omega

theorem int_sq_mod_seven_ne_three (x : ℤ) : x ^ 2 % 7 ≠ 3 := by
  rw [pow_two, Int.mul_emod]
  have : 0 ≤ x % 7 := by omega
  have : x % 7 < 7 := by omega
  interval_cases x % 7 <;> omega

theorem nat_cube_mod_nine (n : ℕ) : n ^ 3 % 9 = 0 ∨ n ^ 3 % 9 = 1 ∨ n ^ 3 % 9 = 8 := by
  rw [Nat.pow_mod]
  have hk : n % 9 < 9 := Nat.mod_lt _ (by norm_num)
  interval_cases n % 9 <;> simp

theorem int_fourth_pow_mod_sixteen (x : ℤ) : x ^ 4 % 16 = 0 ∨ x ^ 4 % 16 = 1 := by
  have h : x ^ 4 % 16 = (x % 16) ^ 4 % 16 := ((Int.mod_modEq x 16).symm.pow 4)
  have h0 : 0 ≤ x % 16 := by omega
  have h1 : x % 16 < 16 := by omega
  rw [h]
  interval_cases x % 16 <;> norm_num

theorem sq_add_sq_mod_four_ne (a b c : ℤ) (h : c % 4 = 3) : (a ^ 2 + b ^ 2) % 4 ≠ c % 4 := by
  have := int_sq_mod_four a
  have := int_sq_mod_four b
  omega

theorem sum_two_squares_mod_four_ne_three (a b : ℤ) : (a ^ 2 + b ^ 2) % 4 ≠ 3 := by
  have := sq_add_sq_mod_four_ne a b 3 rfl
  omega

theorem sum_two_squares_ne_four_mul_add_three (x y k : ℤ) : x ^ 2 + y ^ 2 ≠ 4 * k + 3 := by
  have := sq_add_sq_mod_four_ne x y (4 * k + 3) (by omega)
  omega

theorem sum_two_odd_squares_not_dvd_four (a b : ℤ) (ha : Odd a) (hb : Odd b) : ¬ 4 ∣ a ^ 2 + b ^ 2 := by
  rintro ⟨k, hk⟩
  obtain ⟨m, rfl⟩ := ha
  obtain ⟨n, rfl⟩ := hb
  have h : 4*(m^2+m+n^2+n) + 2 = 4*k := by linear_combination hk
  generalize m^2+m+n^2+n = c at h
  omega

theorem pythagorean_three_dvd_product (x y z : ℤ) (h : x ^ 2 + y ^ 2 = z ^ 2) : 3 ∣ x * y := by
  have key : ∀ a b c : ZMod 3, a^2 + b^2 = c^2 → a * b = 0 := by decide
  have := key x y z (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 3) h)
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (x * y) 3).mp (by push_cast; exact this)

theorem dvd_sum_sq_of_zmod (n : ℕ) (hn : ∀ a b : ZMod n, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0)
    (x y : ℤ) (h : (n : ℤ) ∣ x ^ 2 + y ^ 2) : (n : ℤ) ∣ x ∧ (n : ℤ) ∣ y := by
  have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2 h
  push_cast at h1
  simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hn _ _ h1

theorem seven_dvd_sum_squares_imp (x y : ℤ) (h : 7 ∣ x ^ 2 + y ^ 2) : 7 ∣ x ∧ 7 ∣ y := by
  exact_mod_cast dvd_sum_sq_of_zmod 7 (by decide) x y (by exact_mod_cast h)

theorem three_dvd_sum_squares_imp (a b : ℤ) (h : 3 ∣ a ^ 2 + b ^ 2) : 3 ∣ a ∧ 3 ∣ b := by
  exact_mod_cast dvd_sum_sq_of_zmod 3 (by decide) a b (by exact_mod_cast h)

theorem zmod_pow_id_modEq (m k : ℕ) (h : ∀ x : ZMod m, x ^ k = x) (a : ℤ) :
    a ^ k ≡ a [ZMOD (m : ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  exact h _

theorem int_cube_modEq_self_mod_six (a : ℤ) : Int.ModEq 6 (a ^ 3) a := by
  exact_mod_cast zmod_pow_id_modEq 6 3 (by decide) a

theorem int_fifth_pow_modEq_self_mod_five (x : ℤ) : Int.ModEq 5 (x ^ 5) x := by
  exact_mod_cast zmod_pow_id_modEq 5 5 (by decide) x

theorem two_pow_mod_seven (n : ℕ) : 2 ^ n % 7 = 1 ∨ 2 ^ n % 7 = 2 ∨ 2 ^ n % 7 = 4 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

theorem ten_pow_modEq_one_mod_nine (n : ℕ) : Nat.ModEq 9 (10 ^ n) 1 := by simpa using (by decide : Nat.ModEq 9 10 1).pow n

theorem ten_pow_modEq_neg_one_pow_mod_eleven (n : ℕ) : Int.ModEq 11 ((10 : ℤ) ^ n) ((-1) ^ n) := Int.ModEq.pow n (by decide)

theorem fermat_little_modEq (p : ℕ) (hp : p.Prime) (a : ℕ) : Nat.ModEq p (a ^ p) a := by
  have := Fact.mk hp
  rw [← ZMod.natCast_eq_natCast_iff]
  have h := (ZMod.intCast_eq_intCast_iff _ _ _).mpr
    (zmod_pow_id_modEq p p (fun x => ZMod.pow_card x) (a : ℤ))
  push_cast at h ⊢
  exact h

theorem wilson_factorial_neg_one_zmod (p : ℕ) (hp : p.Prime) : ((Nat.factorial (p - 1) : ℕ) : ZMod p) = -1 := @ZMod.wilsons_lemma p ⟨hp⟩

theorem add_pow_prime_modEq (p : ℕ) (hp : p.Prime) (a b : ℕ) : Nat.ModEq p ((a + b) ^ p) (a ^ p + b ^ p) := by
  have := Fact.mk hp
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact add_pow_char ..

theorem chinese_remainder_exists (a b m n : ℕ) (h : Nat.Coprime m n) : ∃ x : ℕ, Nat.ModEq m x a ∧ Nat.ModEq n x b := ⟨_, (Nat.chineseRemainder h a b).2⟩

theorem exists_inverse_mod_of_coprime (a n : ℕ) (h : Nat.Coprime a n) : ∃ b : ℕ, Nat.ModEq n (a * b) 1 := by
  rcases n with _ | n
  · obtain rfl := (Nat.coprime_zero_right a).1 h
    exact ⟨1, rfl⟩
  · have h1 := Units.mul_inv (ZMod.unitOfCoprime a h : (ZMod (n+1))ˣ)
    rw [ZMod.coe_unitOfCoprime] at h1
    refine ⟨(((ZMod.unitOfCoprime a h)⁻¹ : (ZMod (n+1))ˣ) : ZMod (n+1)).val, (ZMod.natCast_eq_natCast_iff _ _ _).1 ?_⟩
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact h1

theorem linear_congruence_solvable_iff (a b n : ℤ) : (∃ x : ℤ, Int.ModEq n (a * x) b) ↔ (Int.gcd a n : ℤ) ∣ b := by
  constructor
  · rintro ⟨x, hx⟩
    rw [← sub_add_cancel b (a * x)]
    exact dvd_add ((Int.gcd_dvd_right ..).trans (Int.modEq_iff_dvd.mp hx)) ((Int.gcd_dvd_left ..).mul_right x)
  · rintro ⟨k, rfl⟩
    exact ⟨Int.gcdA a n * k, Int.modEq_iff_dvd.mpr ⟨Int.gcdB a n * k, by rw [Int.gcd_eq_gcd_ab]; ring⟩⟩

theorem cancel_modEq_of_isCoprime (a b c n : ℤ) (hc : IsCoprime c n) (h : Int.ModEq n (c * a) (c * b)) : Int.ModEq n a b := Int.modEq_of_dvd (hc.symm.dvd_of_dvd_mul_left (by rw [mul_sub]; exact h.dvd))

theorem sq_modEq_one_prime_cases (p : ℕ) (hp : p.Prime) (a : ℤ) (h : Int.ModEq (p : ℤ) (a ^ 2) 1) : Int.ModEq (p : ℤ) a 1 ∨ Int.ModEq (p : ℤ) a (-1) := by
  have h2 : (p : ℤ) ∣ (a - 1) * (a + 1) := by
    convert Int.modEq_iff_dvd.mp h.symm using 1; ring
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h2 with h3 | h3
  · exact .inl (Int.modEq_iff_dvd.mpr h3).symm
  · exact .inr (Int.modEq_iff_dvd.mpr (by simpa using h3 : (p : ℤ) ∣ a - -1)).symm

theorem neg_one_not_square_mod_prime_three_mod_four (p : ℕ) (hp : p.Prime) (h : p % 4 = 3) : ¬ ∃ x : ℤ, Int.ModEq (p : ℤ) (x ^ 2) (-1) := by
  rintro ⟨x, hx⟩
  haveI := Fact.mk hp
  have h1 := (ZMod.intCast_eq_intCast_iff _ _ p).2 hx
  push_cast at h1
  exact ZMod.exists_sq_eq_neg_one_iff.1 ⟨(x : ZMod p), by linear_combination -h1⟩ h

theorem modEq_mul_iff_modEq_and_modEq_of_coprime (a b m n : ℕ) (h : Nat.Coprime m n) : Nat.ModEq (m * n) a b ↔ Nat.ModEq m a b ∧ Nat.ModEq n a b := (Nat.modEq_and_modEq_iff_modEq_mul h).symm

theorem zmod_seven_cube_values (a : ZMod 7) : a ^ 3 = 0 ∨ a ^ 3 = 1 ∨ a ^ 3 = -1 := by fin_cases a <;> decide

theorem zmod_five_fourth_pow_values (a : ZMod 5) : a ^ 4 = 0 ∨ a ^ 4 = 1 := by
  revert a
  decide

theorem zmod_eight_unit_sq_eq_one (x : ZMod 8) (h : IsUnit x) : x ^ 2 = 1 := (by decide : ∀ x y : ZMod 8, x * y = 1 → x ^ 2 = 1) _ _ h.mul_val_inv

theorem zmod_seven_pow_six_eq_one (a : ZMod 7) (h : a ≠ 0) : a ^ 6 = 1 := by revert a; decide

theorem prime_mod_six_of_five_le (p : ℕ) (hp : p.Prime) (h : 5 ≤ p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have := hp.eq_one_or_self_of_dvd 2
  have := hp.eq_one_or_self_of_dvd 3
  by_cases a : 2 ∣ p <;> by_cases b : 3 ∣ p <;> simp_all <;> omega

theorem prime_mod_four_of_two_lt (p : ℕ) (hp : p.Prime) (h : 2 < p) : p % 4 = 1 ∨ p % 4 = 3 := by
  have := hp.eq_two_or_odd
  omega

theorem prime_dvd_twelve (p : ℕ) (hp : p.Prime) (h : p ∣ 12) : p = 2 ∨ p = 3 := by
  have := Nat.le_of_dvd (by norm_num) h
  interval_cases p <;> norm_num at *

theorem prime_dvd_two_pow_eq_two (p n : ℕ) (hp : p.Prime) (h : p ∣ 2 ^ n) : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)

theorem prime_dvd_pow_imp_pow_dvd_pow (p a n : ℕ) (hp : p.Prime) (h : p ∣ a ^ n) : p ^ n ∣ a ^ n := pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) n

theorem prime_not_isSquare (p : ℕ) (hp : p.Prime) : ¬ IsSquare p := by
  rintro ⟨r, hr⟩
  rcases hp.eq_one_or_self_of_dvd r ⟨r, hr⟩ with rfl | rfl <;> nlinarith [hp.two_le]

theorem prime_triple_p_add_two_add_four (p : ℕ) (h1 : p.Prime) (h2 : (p + 2).Prime) (h3 : (p + 4).Prime) : p = 3 := by
  have := h1.two_le
  rcases (by omega : 3 ∣ p ∨ 3 ∣ p + 2 ∨ 3 ∣ p + 4) with h | h | h
  · have := h1.eq_one_or_self_of_dvd 3 h; omega
  · have := h2.eq_one_or_self_of_dvd 3 h; omega
  · have := h3.eq_one_or_self_of_dvd 3 h; omega

end NumberTheory
