import Mathlib

namespace NumberTheory

theorem sq_gap (n k : ℕ) (h1 : n ^ 2 < k ^ 2) (h2 : k ^ 2 < (n + 1) ^ 2) : False := by
  simp [Nat.pow_lt_pow_iff_left] at h1 h2
  omega

theorem sq_ne_sq_add_one_nat (n k : ℕ) (hn : 0 < n) : k ^ 2 ≠ n ^ 2 + 1 := fun h => sq_gap n k (by omega) (by nlinarith)

theorem sq_mod_cases (n m : ℤ) (hm : 0 < m) : ∃ r, 0 ≤ r ∧ r < m ∧ n^2 % m = r^2 % m :=
  ⟨n % m, Int.emod_nonneg n hm.ne', Int.emod_lt_of_pos n hm, by rw [pow_two, pow_two, Int.mul_emod]⟩

lemma sq_mod_eight_aux_xyz (a : ℤ) : a^2 % 8 = 0 ∨ a^2 % 8 = 1 ∨ a^2 % 8 = 4 := by
  obtain ⟨r, h0, h1, h⟩ := sq_mod_cases a 8 (by norm_num)
  interval_cases r <;> simp [h]

theorem sum_three_squares_mod_eight_ne_seven (a b c : ℤ) : (a ^ 2 + b ^ 2 + c ^ 2) % 8 ≠ 7 := by
  have ha := sq_mod_eight_aux_xyz a
  have hb := sq_mod_eight_aux_xyz b
  have hc := sq_mod_eight_aux_xyz c
  generalize a ^ 2 = x at *
  generalize b ^ 2 = y at *
  generalize c ^ 2 = z at *
  omega

theorem square_last_digit_excluded (n : ℕ) : n ^ 2 % 10 ≠ 2 ∧ n ^ 2 % 10 ≠ 3 ∧ n ^ 2 % 10 ≠ 7 ∧ n ^ 2 % 10 ≠ 8 := by
  have h : n^2 % 10 = (n%10)^2 % 10 := Nat.pow_mod n 2 10
  have h10 : n % 10 < 10 := Nat.mod_lt _ (by norm_num)
  obtain ⟨k, hk, hk'⟩ : ∃ k, k < 10 ∧ n % 10 = k := ⟨n % 10, h10, rfl⟩
  rw [h, hk']
  interval_cases k <;> first | decide | norm_num

theorem prime_seven_thousand_nine_hundred_nineteen : Nat.Prime 7919 := by
  norm_num

theorem sq_add_sq_add_prod_sq (n : ℤ) : n ^ 2 + (n + 1) ^ 2 + (n * (n + 1)) ^ 2 = (n ^ 2 + n + 1) ^ 2 := by
  ring

theorem gcd_dvd_mul_gcd_of_forall (x y c a b : ℕ) (ha : ∀ d, d ∣ x → d ∣ y → d ∣ c * a)
    (hb : ∀ d, d ∣ x → d ∣ y → d ∣ c * b) : Nat.gcd x y ∣ c * Nat.gcd a b := by
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd (ha _ (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    (hb _ (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))

theorem coprime_two_pow_add_one_sub_one (n : ℕ) (hn : 0 < n) : Nat.Coprime (2 ^ n + 1) (2 ^ n - 1) := by
  have h2 : 2 ∣ 2^n := dvd_pow_self 2 hn.ne'
  have hpos : 1 ≤ 2^n := Nat.one_le_two_pow
  have key : ∀ d : ℕ, d ∣ 2^n+1 → d ∣ 2^n-1 → d ∣ 2 * 1 := by
    intro d hd1 hd2
    have e : 2^n+1 = (2^n-1)+2*1 := by omega
    rw [e] at hd1
    exact (Nat.dvd_add_right hd2).mp hd1
  have hd := gcd_dvd_mul_gcd_of_forall (2^n+1) (2^n-1) 2 1 1 key key
  rw [Nat.gcd_one_left, mul_one] at hd
  have hd2 : Nat.gcd (2^n+1) (2^n-1) ∣ 2^n-1 := Nat.gcd_dvd_right _ _
  unfold Nat.Coprime
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
  · exact h
  · rw [h] at hd2
    generalize 2^n = m at *
    omega

theorem zmod_sq_add_sq_eq_zero_of_mod_four_eq_three (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 3) (x y : ZMod p) (h : x ^ 2 + y ^ 2 = 0) : y = 0 := by
  by_contra hn
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hn (x := x) (by linear_combination h) h4

theorem prime_dvd_sq_add_sq_of_mod_four_eq_three (p : ℕ) (hp : p.Prime) (h4 : p % 4 = 3) (a b : ℤ) (h : (p : ℤ) ∣ a ^ 2 + b ^ 2) : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  have := Fact.mk hp
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd] at *
  push_cast at h
  exact ⟨zmod_sq_add_sq_eq_zero_of_mod_four_eq_three p h4 b a (by linear_combination h), zmod_sq_add_sq_eq_zero_of_mod_four_eq_three p h4 a b h⟩

theorem fermat_number_five_dvd_641 : 641 ∣ 2 ^ (2 ^ 5) + 1 := by
  norm_num

theorem six_dvd_cube_add_eleven_mul (n : ℤ) : 6 ∣ n ^ 3 + 11 * n := by
  rw [Int.dvd_iff_emod_eq_zero]
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h|h|h|h|h|h <;> simp [pow_succ, Int.add_emod, Int.mul_emod, h]

theorem sum_proper_divisors_28 : ∑ i ∈ Nat.properDivisors 28, i = 28 := by
  first
  | decide
  | rfl
  | (simp [Nat.properDivisors]; decide)
  | (rw [show Nat.properDivisors 28 = {1,2,4,7,14} by decide]; rfl)

theorem dvd_pow_mul_sub_one_of_dvd {R : Type*} [CommRing R] (d a : R) (k n : ℕ)
    (h : d ∣ a ^ k - 1) : d ∣ a ^ (k * n) - 1 := by
  have := sub_dvd_pow_sub_pow (a ^ k) 1 n
  rw [one_pow, ← pow_mul] at this
  exact h.trans this

theorem eleven_dvd_three_pow_five_mul_sub_one (n : ℕ) : (11 : ℤ) ∣ 3 ^ (5 * n) - 1 := dvd_pow_mul_sub_one_of_dvd 11 3 5 n (by norm_num)

theorem carmichael_561 : ¬ Nat.Prime 561 ∧ 5 ^ 560 % 561 = 1 := by
  constructor
  · norm_num
  · decide +kernel

theorem not_prime_forty_one_poly : ¬ Nat.Prime (41 ^ 2 + 41 + 41) := by
  norm_num

theorem coprime_pow_pow_iff (a b m n : ℕ) (hm : 0 < m) (hn : 0 < n) : Nat.Coprime (a ^ m) (b ^ n) ↔ Nat.Coprime a b := by
  rw [Nat.coprime_pow_left_iff hm, Nat.coprime_pow_right_iff hn]

theorem thirteen_dvd_three_pow_three_mul_sub_one (n : ℕ) : (13 : ℤ) ∣ 3 ^ (3 * n) - 1 := dvd_pow_mul_sub_one_of_dvd 13 3 3 n (by norm_num)

theorem prime_mod_four_one_or_three (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p % 4 = 1 ∨ p % 4 = 3 := by
  rcases hp.eq_two_or_odd with h2 | h2
  · exact absurd h2 h
  · omega

theorem sq_mod_three_zero_or_one (n : ℤ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  obtain ⟨r, h0, h1, h⟩ := sq_mod_cases n 3 (by norm_num)
  interval_cases r <;> simp [h]

theorem no_sq_eq_neg_one_zmod_eleven : ¬ ∃ x : ZMod 11, x ^ 2 = -1 := fun ⟨x, hx⟩ => absurd (@zmod_sq_add_sq_eq_zero_of_mod_four_eq_three 11 ⟨by norm_num⟩ rfl x 1 (by linear_combination hx)) (by decide)

theorem four_pow_mod_three (n : ℕ) : 4 ^ n % 3 = 1 := by
  have := dvd_pow_mul_sub_one_of_dvd (3:ℤ) 4 1 n (by norm_num)
  rw [Nat.pow_mod]
  norm_num

lemma sq_mod_five_aux_qq (n : ℤ) : n ^ 2 % 5 = 0 ∨ n ^ 2 % 5 = 1 ∨ n ^ 2 % 5 = 4 := by
  obtain ⟨r, h0, h1, h⟩ := sq_mod_cases n 5 (by norm_num)
  interval_cases r <;> simp [h]

theorem sq_ne_five_mul_add_two : ¬ ∃ x y : ℤ, x ^ 2 = 5 * y + 2 := by
  rintro ⟨x, y, h⟩
  have h1 := sq_mod_five_aux_qq x
  omega

theorem not_three_dvd_sq_add_self_add_two (n : ℤ) : ¬ (3 : ℤ) ∣ n ^ 2 + n + 2 := by
  intro hd
  rw [Int.dvd_iff_emod_eq_zero] at hd
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h|h|h <;> simp [pow_two, Int.add_emod, Int.mul_emod, h] at hd

theorem chicken_mcnugget_three_five (n : ℕ) (h : 8 ≤ n) : ∃ a b : ℕ, 3 * a + 5 * b = n := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨1, 1, by norm_num⟩
  | succ n hn ih =>
    obtain ⟨a, b, hab⟩ := ih
    by_cases hb : b = 0
    · subst hb
      exact ⟨a - 3, 2, by omega⟩
    · exact ⟨a + 2, b - 1, by omega⟩

theorem linear_congruence_seven_mul_mod_ten (x : ℤ) : 7 * x ≡ 1 [ZMOD 10] ↔ x ≡ 3 [ZMOD 10] := by
  unfold Int.ModEq
  omega

theorem card_filter_dvd_Icc (n d : ℕ) : (Finset.filter (fun k => d ∣ k) (Finset.Icc 1 n)).card = n / d := by
  have h : Finset.Icc 1 n = Finset.Ioc 0 n := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [h]
  exact Nat.Ioc_filter_dvd_card_eq_div n d

theorem minFac_ninety_one : Nat.minFac 91 = 7 := by
  first
  | norm_num
  | decide
  | rfl

theorem mul_succ_ne_sq (n k : ℕ) (hn : 0 < n) : n * (n + 1) ≠ k ^ 2 := fun h => sq_gap n k (by nlinarith) (by nlinarith)

lemma sq_mod_four_aux_zz (x : ℤ) : (x % 2 = 0 ∧ x^2 % 4 = 0) ∨ (x % 2 = 1 ∧ x^2 % 4 = 1) := by
  have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases h with h|h|h|h
  · left; refine ⟨by omega, ?_⟩; simp [pow_two, Int.mul_emod, h]
  · right; refine ⟨by omega, ?_⟩; simp [pow_two, Int.mul_emod, h]
  · left; refine ⟨by omega, ?_⟩; simp [pow_two, Int.mul_emod, h]
  · right; refine ⟨by omega, ?_⟩; simp [pow_two, Int.mul_emod, h]

theorem four_dvd_sq_add_sq_imp_even (a b : ℤ) (h : (4 : ℤ) ∣ a ^ 2 + b ^ 2) : Even a ∧ Even b := by
  have h0 : (a ^ 2 + b ^ 2) % 4 = 0 := Int.emod_eq_zero_of_dvd h
  have ha := sq_mod_four_aux_zz a
  have hb := sq_mod_four_aux_zz b
  generalize a ^ 2 = x at *
  generalize b ^ 2 = y at *
  rw [Int.even_iff, Int.even_iff]
  omega

theorem card_divisors_thirty_six : (Nat.divisors 36).card = 9 := by
  decide +kernel

theorem gcd_add_two_mul_dvd_three (a b : ℕ) (h : Nat.Coprime a b) : Nat.gcd (a + 2 * b) (2 * a + b) ∣ 3 := by
  have := gcd_dvd_mul_gcd_of_forall _ _ 3 a b
    (fun d h1 h2 => (Nat.dvd_add_right h1).mp
      (by rw [show (a + 2 * b) + 3 * a = 2 * (2 * a + b) by ring]; exact h2.mul_left 2))
    (fun d h1 h2 => (Nat.dvd_add_right h2).mp
      (by rw [show (2 * a + b) + 3 * b = 2 * (a + 2 * b) by ring]; exact h1.mul_left 2))
  rwa [Nat.Coprime.gcd_eq_one h, mul_one] at this

theorem sum_divisors_thirty_six : ∑ d ∈ Nat.divisors 36, d = 91 := by
  decide +kernel

lemma cube_mod_nine_aux_qq (a : ℤ) : a^3 % 9 = 0 ∨ a^3 % 9 = 1 ∨ a^3 % 9 = 8 := by
  have h : a % 9 = 0 ∨ a % 9 = 1 ∨ a % 9 = 2 ∨ a % 9 = 3 ∨ a % 9 = 4 ∨ a % 9 = 5 ∨ a % 9 = 6 ∨ a % 9 = 7 ∨ a % 9 = 8 := by omega
  rcases h with h|h|h|h|h|h|h|h|h <;> simp [pow_succ, Int.mul_emod, h]

theorem sum_three_cubes_mod_nine_ne_four_five (a b c : ℤ) : (a ^ 3 + b ^ 3 + c ^ 3) % 9 ≠ 4 ∧ (a ^ 3 + b ^ 3 + c ^ 3) % 9 ≠ 5 := by
  have ha := cube_mod_nine_aux_qq a
  have hb := cube_mod_nine_aux_qq b
  have hc := cube_mod_nine_aux_qq c
  generalize a ^ 3 = x at *
  generalize b ^ 3 = y at *
  generalize c ^ 3 = z at *
  omega

theorem coprime_two_pow_of_odd (k m : ℕ) (h : Odd m) : Nat.Coprime (2 ^ k) m := by
  first
  | exact Nat.Coprime.pow_left k (Nat.coprime_two_left_iff_odd.mpr h)
  | exact Nat.Coprime.pow_left k ((Nat.coprime_two_left).mpr h)
  | exact Nat.Coprime.pow_left k (by
      obtain ⟨r, hr⟩ := h
      subst hr
      simp [Nat.coprime_comm])

end NumberTheory
