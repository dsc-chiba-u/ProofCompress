import Mathlib

namespace NumberTheory

theorem int_dvd_of_dvd_add_left (a b c : ℤ) (h : a ∣ b + c) (hb : a ∣ b) : a ∣ c := by
  have := dvd_sub h hb
  simpa using this

theorem int_eq_or_eq_neg_of_dvd_antisymm (a b : ℤ) (h1 : a ∣ b) (h2 : b ∣ a) : a = b ∨ a = -b := by
  have h : a.natAbs = b.natAbs := Int.natAbs_eq_of_dvd_dvd h1 h2
  exact Int.natAbs_eq_natAbs_iff.mp h

theorem int_natAbs_le_of_dvd_of_ne_zero (a b : ℤ) (h : a ∣ b) (hb : b ≠ 0) : a.natAbs ≤ b.natAbs := by
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (Int.natAbs_dvd_natAbs.mpr h)

theorem int_mul_eq_one_cases (a b : ℤ) (h : a * b = 1) : (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1) := by
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h with rfl | rfl
  · left
    exact ⟨rfl, by linarith⟩
  · right
    exact ⟨rfl, by linarith⟩

theorem int_two_dvd_add_iff (a b : ℤ) : 2 ∣ a + b ↔ (2 ∣ a ↔ 2 ∣ b) := by
  omega

theorem eight_dvd_odd_sq_sub_one (n : ℤ) (h : Odd n) : 8 ∣ n ^ 2 - 1 := by
  obtain ⟨k, hk⟩ := h
  subst hk
  rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · subst hm
    exact ⟨m * (2 * m + 1), by ring⟩
  · subst hm
    exact ⟨(2 * m + 1) * (m + 1), by ring⟩

theorem seven_dvd_eight_pow_sub_one (n : ℕ) : 7 ∣ 8 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 8 ^ k := Nat.one_le_pow _ _ (by norm_num)
    obtain ⟨m, hm⟩ := ih
    have h2 : 8 ^ k = 7 * m + 1 := by omega
    rw [pow_succ, h2]
    omega

theorem nine_dvd_ten_pow_sub_one (n : ℕ) : 9 ∣ 10 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : 10 ^ (k + 1) = 10 * 10 ^ k := by ring
    have h2 : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num)
    omega

theorem dvd_133_eleven_twelve_pow (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have e : 11^(n+1+2) + 12^(2*(n+1)+1) = 11*(11^(n+2)+12^(2*n+1)) + 133*12^(2*n+1) := by
      ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_right _ _)

theorem gcd_self_succ_eq_one (n : ℕ) : Nat.gcd n (n + 1) = 1 := by
  have h1 : Nat.gcd n (n+1) ∣ n := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd n (n+1) ∣ n + 1 := Nat.gcd_dvd_right _ _
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h1).mp h2)

theorem gcd_linear_forms_eq_one (n : ℕ) : Nat.gcd (3 * n + 2) (5 * n + 3) = 1 := by
  have h1 : Nat.gcd (3 * n + 2) (5 * n + 3) ∣ 3 * n + 2 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (3 * n + 2) (5 * n + 3) ∣ 5 * n + 3 := Nat.gcd_dvd_right _ _
  have h3 := Dvd.dvd.mul_left h1 5
  have h4 := Dvd.dvd.mul_left h2 3
  have e : 5 * (3 * n + 2) = 3 * (5 * n + 3) + 1 := by ring
  rw [e] at h3
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h4).mp h3)

theorem gcd_two_mul_add_one_self_eq_one (n : ℕ) : Nat.gcd (2 * n + 1) n = 1 := by
  have h1 : Nat.gcd (2*n+1) n ∣ 2*n+1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (2*n+1) n ∣ n := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (2*n+1) n ∣ 2*n := Dvd.dvd.mul_left h2 2
  have h4 : Nat.gcd (2*n+1) n ∣ 1 := (Nat.dvd_add_right h3).mp h1
  exact Nat.dvd_one.mp h4

theorem gcd_dvd_lcm_nat (a b : ℕ) : Nat.gcd a b ∣ Nat.lcm a b := by
  exact Nat.dvd_trans (Nat.gcd_dvd_left a b) (Nat.dvd_lcm_left a b)

theorem coprime_add_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a + b) (a * b) := by
  have g : Nat.gcd a b = 1 := Nat.Coprime.gcd_eq_one h
  have h1 : Nat.Coprime (a+b) a := by
    have hd1 : Nat.gcd (a+b) a ∣ a+b := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (a+b) a ∣ a := Nat.gcd_dvd_right _ _
    have hd3 : Nat.gcd (a+b) a ∣ b := (Nat.dvd_add_right hd2).mp hd1
    have h4 : Nat.gcd (a+b) a ∣ Nat.gcd a b := Nat.dvd_gcd hd2 hd3
    rw [g] at h4
    exact Nat.dvd_one.mp h4
  have h2 : Nat.Coprime (a+b) b := by
    have hd1 : Nat.gcd (a+b) b ∣ a+b := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (a+b) b ∣ b := Nat.gcd_dvd_right _ _
    have hd3 : Nat.gcd (a+b) b ∣ a := (Nat.dvd_add_left hd2).mp hd1
    have h4 : Nat.gcd (a+b) b ∣ Nat.gcd a b := Nat.dvd_gcd hd3 hd2
    rw [g] at h4
    exact Nat.dvd_one.mp h4
  exact Nat.Coprime.mul_right h1 h2

theorem int_bezout_exists (a b : ℤ) : ∃ x y : ℤ, a * x + b * y = (Int.gcd a b : ℤ) := by
  exact ⟨Int.gcdA a b, Int.gcdB a b, (Int.gcd_eq_gcd_ab a b).symm⟩

theorem int_gcd_add_sub_dvd_two (a b : ℤ) (h : Int.gcd a b = 1) : (Int.gcd (a + b) (a - b) : ℤ) ∣ 2 := by
  have hl : ((Int.gcd (a + b) (a - b) : ℕ) : ℤ) ∣ a + b := Int.gcd_dvd_left ..
  have hr : ((Int.gcd (a + b) (a - b) : ℕ) : ℤ) ∣ a - b := Int.gcd_dvd_right ..
  have h1 : ((Int.gcd (a + b) (a - b) : ℕ) : ℤ) ∣ 2 * a := by
    have := dvd_add hl hr
    have e : a + b + (a - b) = 2 * a := by ring
    rwa [e] at this
  have h2 : ((Int.gcd (a + b) (a - b) : ℕ) : ℤ) ∣ 2 * b := by
    have := dvd_sub hl hr
    have e : a + b - (a - b) = 2 * b := by ring
    rwa [e] at this
  have h3 : Int.gcd (a + b) (a - b) ∣ Int.gcd (2 * a) (2 * b) :=
    Int.dvd_gcd h1 h2
  have h4 : Int.gcd (2 * a) (2 * b) = 2 := by
    simp [Int.gcd_mul_left, h]
  rw [h4] at h3
  exact_mod_cast h3

theorem isCoprime_add_mul_of_isCoprime (a b : ℤ) (h : IsCoprime a b) : IsCoprime (a + b) (a * b) := by
  obtain ⟨u, v, huv⟩ := h
  have h1 : IsCoprime (a + b) a := ⟨v, u - v, by linear_combination huv⟩
  have h2 : IsCoprime (a + b) b := ⟨u, v - u, by linear_combination huv⟩
  exact h1.mul_right h2

theorem card_divisors_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : (Nat.divisors (a * b)).card = (Nat.divisors a).card * (Nat.divisors b).card := by
  first
    | exact Nat.Coprime.card_divisors_mul h
    | (have := (ArithmeticFunction.isMultiplicative_sigma (k := 0)).map_mul_of_coprime h
       simpa [ArithmeticFunction.sigma_zero_apply] using this)

theorem gcd_dvd_nat_sub (a b : ℕ) : Nat.gcd a b ∣ a - b := by
  have h1 := Nat.gcd_dvd_left a b
  have h2 := Nat.gcd_dvd_right a b
  by_cases h : b ≤ a
  · first
      | exact Nat.dvd_sub' h1 h2
      | exact Nat.dvd_sub h h1 h2
      | exact Nat.dvd_sub h1 h2
  · have : a - b = 0 := by omega
    rw [this]
    exact dvd_zero _

theorem int_sq_mod_four (n : ℤ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  rcases Int.emod_two_eq_zero_or_one n with h | h
  · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    subst hk
    left
    have : (2 * k) ^ 2 = 4 * (k * k) := by ring
    rw [this]
    exact Int.mul_emod_right 4 (k * k)
  · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    subst hk
    right
    have : (2 * k + 1) ^ 2 = 1 + 4 * (k * k + k) := by ring
    rw [this]
    have h2 : (4 : ℤ) * (k * k + k) % 4 = 0 := Int.mul_emod_right 4 _
    omega

theorem int_sq_mod_three (n : ℤ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rw [pow_two, Int.mul_emod]
  rcases h with h | h | h <;> rw [h] <;> norm_num

theorem int_sq_mod_eight (n : ℤ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  have h : n ^ 2 % 8 = ((n % 8) * (n % 8)) % 8 := by
    rw [pow_two, Int.mul_emod]
  have h8 : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
  generalize n ^ 2 = m at h ⊢
  rcases h8 with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] at h <;> omega

theorem sum_two_squares_mod_four_ne_three (a b : ℤ) : (a ^ 2 + b ^ 2) % 4 ≠ 3 := by
  have key : ∀ x : ℤ, x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
    intro x
    have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases h with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]
  have hx := key a
  have hy := key b
  omega

theorem seven_dvd_sum_squares_imp (x y : ℤ) (h : 7 ∣ x ^ 2 + y ^ 2) : 7 ∣ x ∧ 7 ∣ y := by
  have key : ∀ a b : ZMod 7, a^2 + b^2 = 0 → a = 0 ∧ b = 0 := by decide
  have h1 : (((x ^ 2 + y ^ 2 : ℤ)) : ZMod 7) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast h
  push_cast at h1
  obtain ⟨hx, hy⟩ := key _ _ h1
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx hy
  exact ⟨by exact_mod_cast hx, by exact_mod_cast hy⟩

theorem int_cube_modEq_self_mod_six (a : ℤ) : Int.ModEq 6 (a ^ 3) a := by
  unfold Int.ModEq
  have h : a % 6 = 0 ∨ a % 6 = 1 ∨ a % 6 = 2 ∨ a % 6 = 3 ∨ a % 6 = 4 ∨ a % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;> simp [pow_succ, Int.mul_emod, h]

theorem ten_pow_modEq_one_mod_nine (n : ℕ) : Nat.ModEq 9 (10 ^ n) 1 := by
  have h : Nat.ModEq 9 10 1 := by decide
  have := h.pow n
  rwa [one_pow] at this

theorem fermat_little_modEq (p : ℕ) (hp : p.Prime) (a : ℕ) : Nat.ModEq p (a ^ p) a := by
  haveI := Fact.mk hp
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  exact ZMod.pow_card _

theorem neg_one_not_square_mod_prime_three_mod_four (p : ℕ) (hp : p.Prime) (h : p % 4 = 3) : ¬ ∃ x : ℤ, Int.ModEq (p : ℤ) (x ^ 2) (-1) := by
  rintro ⟨x, hx⟩
  haveI := Fact.mk hp
  have h1 := (ZMod.intCast_eq_intCast_iff (x ^ 2) (-1) p).2 hx
  push_cast at h1
  have h2 : IsSquare (-1 : ZMod p) := ⟨(x : ZMod p), by linear_combination -h1⟩
  exact (ZMod.exists_sq_eq_neg_one_iff.1 h2) h

theorem zmod_five_fourth_pow_values (a : ZMod 5) : a ^ 4 = 0 ∨ a ^ 4 = 1 := by
  revert a
  decide

theorem prime_dvd_twelve (p : ℕ) (hp : p.Prime) (h : p ∣ 12) : p = 2 ∨ p = 3 := by
  have hle : p ≤ 12 := Nat.le_of_dvd (by norm_num) h
  interval_cases p <;> first | omega | (exfalso; norm_num at hp) | (exfalso; norm_num at h)
end NumberTheory
