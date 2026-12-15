import Mathlib

namespace NumberTheory

theorem int_dvd_of_dvd_add_left (a b c : ℤ) (h : a ∣ b + c) (hb : a ∣ b) : a ∣ c := (dvd_add_right hb).1 h

theorem int_eq_or_eq_neg_of_dvd_antisymm (a b : ℤ) (h1 : a ∣ b) (h2 : b ∣ a) : a = b ∨ a = -b := Int.natAbs_eq_natAbs_iff.mp (Int.natAbs_eq_of_dvd_dvd h1 h2)

theorem int_natAbs_le_of_dvd_of_ne_zero (a b : ℤ) (h : a ∣ b) (hb : b ≠ 0) : a.natAbs ≤ b.natAbs := Int.natAbs_le_of_dvd_ne_zero h hb

theorem int_mul_eq_one_cases (a b : ℤ) (h : a * b = 1) : (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1) := Int.eq_one_or_neg_one_of_mul_eq_one' h

theorem int_sub_dvd_sq_sub_sq (a b : ℤ) : a - b ∣ a ^ 2 - b ^ 2 := sub_dvd_pow_sub_pow a b 2

theorem int_add_one_dvd_odd_pow_add_one (a : ℤ) (n : ℕ) (h : Odd n) : a + 1 ∣ a ^ n + 1 := by simpa using Odd.add_dvd_pow_add_pow a 1 h

theorem int_two_dvd_add_iff (a b : ℤ) : 2 ∣ a + b ↔ (2 ∣ a ↔ 2 ∣ b) := by
  omega

theorem two_dvd_mul_succ (n : ℕ) : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd

theorem dvd_cube_sub_self_of_dvd_six (m n : ℤ) (hm : m ∣ 6) : m ∣ n ^ 3 - n := hm.trans (by
  rw [Int.dvd_iff_emod_eq_zero]
  obtain h | h | h | h | h | h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  all_goals simp [pow_succ, Int.mul_emod, Int.sub_emod, h])

theorem six_dvd_cube_sub_self_int (n : ℤ) : 6 ∣ n ^ 3 - n := dvd_cube_sub_self_of_dvd_six 6 n dvd_rfl

theorem three_dvd_cube_add_two_mul (n : ℕ) : 3 ∣ n ^ 3 + 2 * n := by
  apply Nat.dvd_of_mod_eq_zero
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;> simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h]

theorem eight_dvd_odd_sq_sub_one (n : ℤ) (h : Odd n) : 8 ∣ n ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self k
  exact ⟨m, by linear_combination 4 * hm⟩

theorem six_dvd_seven_pow_sub_one (n : ℕ) : 6 ∣ 7 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

theorem seven_dvd_eight_pow_sub_one (n : ℕ) : 7 ∣ 8 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

theorem nine_dvd_ten_pow_sub_one (n : ℕ) : 9 ∣ 10 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

theorem five_dvd_two_pow_four_mul_sub_one (n : ℕ) : 5 ∣ 2 ^ (4 * n) - 1 := by
  rw [pow_mul]
  simpa using (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by norm_num) n)).1 ((show 1 ≡ 2^4 [MOD 5] from rfl).pow n)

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

theorem four_dvd_iff_four_dvd_mod_hundred (n : ℕ) : 4 ∣ n ↔ 4 ∣ n % 100 := by
  omega

theorem gcd_eq_one_of_mul_eq_mul_add_one (x y a b : ℕ) (h : a * x = b * y + 1) : Nat.gcd x y = 1 := by
  apply Nat.dvd_one.mp
  apply (Nat.dvd_add_right ((Nat.gcd_dvd_right x y).mul_left b)).mp
  rw [← h]
  exact (Nat.gcd_dvd_left x y).mul_left a

theorem gcd_self_succ_eq_one (n : ℕ) : Nat.gcd n (n + 1) = 1 := by
  rw [Nat.gcd_comm]
  exact gcd_eq_one_of_mul_eq_mul_add_one (n + 1) n 1 1 (by ring)

theorem gcd_add_self_right_eq (a b : ℕ) : Nat.gcd (a + b) b = Nat.gcd a b := by simp

theorem gcd_linear_forms_eq_one (n : ℕ) : Nat.gcd (3 * n + 2) (5 * n + 3) = 1 := gcd_eq_one_of_mul_eq_mul_add_one _ _ 5 3 (by ring)

theorem gcd_two_mul_add_one_self_eq_one (n : ℕ) : Nat.gcd (2 * n + 1) n = 1 := gcd_eq_one_of_mul_eq_mul_add_one _ _ 1 2 (by ring)

theorem gcd_dvd_lcm_nat (a b : ℕ) : Nat.gcd a b ∣ Nat.lcm a b := (Nat.gcd_dvd_left a b).trans (Nat.dvd_lcm_left a b)

theorem coprime_add_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a + b) (a * b) := Nat.Coprime.mul_right (Nat.coprime_self_add_left.2 h.symm) (Nat.coprime_add_self_left.2 h)

theorem gcd_sq_sq_eq_one_of_gcd_eq_one (a b : ℕ) (h : Nat.gcd a b = 1) : Nat.gcd (a ^ 2) (b ^ 2) = 1 := Nat.Coprime.pow 2 2 h

theorem coprime_div_gcd_div_gcd_nat (a b : ℕ) (h : 0 < Nat.gcd a b) : Nat.Coprime (a / Nat.gcd a b) (b / Nat.gcd a b) := Nat.coprime_div_gcd_div_gcd h

theorem lcm_self_succ_eq_mul (n : ℕ) : Nat.lcm n (n + 1) = n * (n + 1) := (Nat.coprime_self_add_right.2 (Nat.coprime_one_right n)).lcm_eq_mul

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

theorem int_sq_emod_exists_residue (n m : ℤ) (hm : 0 < m) :
    ∃ r, 0 ≤ r ∧ r < m ∧ n ^ 2 % m = r ^ 2 % m :=
  ⟨n % m, Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm, by
    rw [pow_two, pow_two, Int.mul_emod]⟩

theorem int_sq_mod_four (n : ℤ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  obtain ⟨r, h0, h1, h⟩ := int_sq_emod_exists_residue n 4 (by norm_num)
  rw [h]
  interval_cases r <;> norm_num

theorem int_sq_mod_three (n : ℤ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  obtain ⟨r, h0, h1, h⟩ := int_sq_emod_exists_residue n 3 (by norm_num)
  rw [h]
  interval_cases r <;> norm_num

theorem int_sq_mod_five (n : ℤ) : n ^ 2 % 5 = 0 ∨ n ^ 2 % 5 = 1 ∨ n ^ 2 % 5 = 4 := by
  obtain ⟨r, h0, h1, h⟩ := int_sq_emod_exists_residue n 5 (by norm_num)
  rw [h]
  interval_cases r <;> norm_num

theorem int_sq_mod_eight (n : ℤ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  obtain ⟨r, h0, h1, h⟩ := int_sq_emod_exists_residue n 8 (by norm_num)
  rw [h]
  interval_cases r <;> norm_num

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

theorem sum_two_squares_mod_four_ne_three (a b : ℤ) : (a ^ 2 + b ^ 2) % 4 ≠ 3 := by
  have key (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
    rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]
  have := key a
  have := key b
  omega

theorem pythagorean_three_dvd_product (x y z : ℤ) (h : x ^ 2 + y ^ 2 = z ^ 2) : 3 ∣ x * y := by
  have key : ∀ a b c : ZMod 3, a^2 + b^2 = c^2 → a * b = 0 := by decide
  have := key x y z (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 3) h)
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (x * y) 3).mp (by push_cast; exact this)

theorem seven_dvd_sum_squares_imp (x y : ℤ) (h : 7 ∣ x ^ 2 + y ^ 2) : 7 ∣ x ∧ 7 ∣ y := by
  have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).2 (by exact_mod_cast h)
  push_cast at h1
  simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using
    (by decide : ∀ a b : ZMod 7, a^2 + b^2 = 0 → a = 0 ∧ b = 0) _ _ h1

theorem int_cube_modEq_self_mod_six (a : ℤ) : Int.ModEq 6 (a ^ 3) a := (Int.modEq_iff_dvd.2 (dvd_cube_sub_self_of_dvd_six 6 a dvd_rfl)).symm

theorem ten_pow_modEq_one_mod_nine (n : ℕ) : Nat.ModEq 9 (10 ^ n) 1 := by simpa using (by decide : Nat.ModEq 9 10 1).pow n

theorem fermat_little_modEq (p : ℕ) (hp : p.Prime) (a : ℕ) : Nat.ModEq p (a ^ p) a := by
  have := Fact.mk hp
  rw [← ZMod.natCast_eq_natCast_iff]
  simp [ZMod.pow_card]

theorem wilson_factorial_neg_one_zmod (p : ℕ) (hp : p.Prime) : ((Nat.factorial (p - 1) : ℕ) : ZMod p) = -1 := @ZMod.wilsons_lemma p ⟨hp⟩

theorem add_pow_prime_modEq (p : ℕ) (hp : p.Prime) (a b : ℕ) : Nat.ModEq p ((a + b) ^ p) (a ^ p + b ^ p) := by
  have := Fact.mk hp
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact add_pow_char ..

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

theorem neg_one_not_square_mod_prime_three_mod_four (p : ℕ) (hp : p.Prime) (h : p % 4 = 3) : ¬ ∃ x : ℤ, Int.ModEq (p : ℤ) (x ^ 2) (-1) := by
  rintro ⟨x, hx⟩
  haveI := Fact.mk hp
  have h1 := (ZMod.intCast_eq_intCast_iff _ _ p).2 hx
  push_cast at h1
  exact ZMod.exists_sq_eq_neg_one_iff.1 ⟨(x : ZMod p), by linear_combination -h1⟩ h

theorem modEq_mul_iff_modEq_and_modEq_of_coprime (a b m n : ℕ) (h : Nat.Coprime m n) : Nat.ModEq (m * n) a b ↔ Nat.ModEq m a b ∧ Nat.ModEq n a b := (Nat.modEq_and_modEq_iff_modEq_mul h).symm

theorem zmod_five_fourth_pow_values (a : ZMod 5) : a ^ 4 = 0 ∨ a ^ 4 = 1 := by
  revert a
  decide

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
