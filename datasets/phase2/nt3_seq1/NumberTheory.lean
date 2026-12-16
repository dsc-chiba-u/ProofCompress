import Mathlib

namespace NumberTheory

theorem prime_mod_four_one_or_three (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p % 4 = 1 ∨ p % 4 = 3 := by
  have h2 : p % 2 = 1 := by
    by_contra hne
    have hd : 2 ∣ p := by omega
    rcases hp.eq_one_or_self_of_dvd 2 hd with h1 | h1
    · omega
    · exact h h1.symm
  omega

theorem coprime_two_pow_add_one_sub_one (n : ℕ) (hn : 0 < n) : Nat.Coprime (2 ^ n + 1) (2 ^ n - 1) := by
  have h2 : 2 ∣ 2 ^ n := dvd_pow_self 2 hn.ne'
  have h1 : 0 < 2 ^ n := by positivity
  unfold Nat.Coprime
  have d1 : Nat.gcd (2 ^ n + 1) (2 ^ n - 1) ∣ 2 ^ n + 1 := Nat.gcd_dvd_left _ _
  have d2 : Nat.gcd (2 ^ n + 1) (2 ^ n - 1) ∣ 2 ^ n - 1 := Nat.gcd_dvd_right _ _
  generalize Nat.gcd (2 ^ n + 1) (2 ^ n - 1) = d at d1 d2 ⊢
  generalize 2 ^ n = x at *
  have e : x + 1 = (x - 1) + 2 := by omega
  rw [e] at d1
  have d3 : d ∣ 2 := (Nat.dvd_add_right d2).mp d1
  rcases (Nat.dvd_prime Nat.prime_two).mp d3 with h | h
  · exact h
  · subst h
    omega

theorem four_dvd_sq_add_sq_imp_even (a b : ℤ) (h : (4 : ℤ) ∣ a ^ 2 + b ^ 2) : Even a ∧ Even b := by
  obtain ⟨c, hc⟩ := h
  rcases Int.even_or_odd' a with ⟨k, hk | hk⟩ <;>
  rcases Int.even_or_odd' b with ⟨m, hm | hm⟩ <;> subst hk <;> subst hm
  · exact ⟨⟨k, by ring⟩, ⟨m, by ring⟩⟩
  · exfalso
    have e : 4 * c = 4 * (k^2 + m^2 + m) + 1 := by rw [← hc]; ring
    generalize k^2 + m^2 + m = K at e
    omega
  · exfalso
    have e : 4 * c = 4 * (k^2 + k + m^2) + 1 := by rw [← hc]; ring
    generalize k^2 + k + m^2 = K at e
    omega
  · exfalso
    have e : 4 * c = 4 * (k^2 + k + m^2 + m) + 2 := by rw [← hc]; ring
    generalize k^2 + k + m^2 + m = K at e
    omega

theorem minFac_ninety_one : Nat.minFac 91 = 7 := by
  first
  | norm_num
  | decide
  | rfl

theorem fermat_number_five_dvd_641 : 641 ∣ 2 ^ (2 ^ 5) + 1 := by
  norm_num

theorem prime_dvd_sq_add_sq_of_mod_four_eq_three (p : ℕ) (hp : p.Prime) (h4 : p % 4 = 3) (a b : ℤ) (h : (p : ℤ) ∣ a ^ 2 + b ^ 2) : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  haveI := Fact.mk hp
  have hz : ((a ^ 2 + b ^ 2 : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  push_cast at hz
  have hb : (b : ZMod p) = 0 := by
    by_contra hb
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hb (x := (a : ZMod p)) (by linear_combination hz) h4
  have ha : (a : ZMod p) = 0 := by
    rw [hb] at hz
    simpa using hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hb⟩

theorem four_pow_mod_three (n : ℕ) : 4 ^ n % 3 = 1 := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

theorem six_dvd_cube_add_eleven_mul (n : ℤ) : 6 ∣ n ^ 3 + 11 * n := by
  have key : ((n ^ 3 + 11 * n : ℤ) : ZMod 6) = 0 := by
    push_cast
    generalize (n : ZMod 6) = x
    revert x
    decide
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 3 + 11 * n) 6).mp key
  exact_mod_cast this

theorem coprime_two_pow_of_odd (k m : ℕ) (h : Odd m) : Nat.Coprime (2 ^ k) m := by
  have h2 : Nat.Coprime 2 m := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    rintro ⟨c, hc⟩
    obtain ⟨j, hj⟩ := h
    omega
  exact Nat.Coprime.pow_left k h2

theorem eleven_dvd_three_pow_five_mul_sub_one (n : ℕ) : (11 : ℤ) ∣ 3 ^ (5 * n) - 1 := by
  have h : (3:ℤ)^(5*n) = 243^n := by
    rw [pow_mul]; norm_num
  have h1 := sub_dvd_pow_sub_pow (243:ℤ) 1 n
  rw [h]
  simp only [one_pow] at h1
  have h2 : (11:ℤ) ∣ 243 - 1 := by norm_num
  exact dvd_trans h2 h1

theorem prime_seven_thousand_nine_hundred_nineteen : Nat.Prime 7919 := by
  norm_num

theorem square_last_digit_excluded (n : ℕ) : n ^ 2 % 10 ≠ 2 ∧ n ^ 2 % 10 ≠ 3 ∧ n ^ 2 % 10 ≠ 7 ∧ n ^ 2 % 10 ≠ 8 := by
  have h : n ^ 2 % 10 = (n % 10) ^ 2 % 10 := by rw [Nat.pow_mod]
  have hr : n % 10 < 10 := Nat.mod_lt _ (by norm_num)
  rw [h]
  generalize n % 10 = r at *
  interval_cases r <;> first | decide | norm_num

theorem sq_ne_five_mul_add_two : ¬ ∃ x y : ℤ, x ^ 2 = 5 * y + 2 := by
  rintro ⟨x, y, h⟩
  have h' : ((x ^ 2 : ℤ) : ZMod 5) = ((5 * y + 2 : ℤ) : ZMod 5) := by
    rw [h]
  push_cast at h'
  have h5 : (5 : ZMod 5) = 0 := by decide
  rw [h5] at h'
  have h6 : (x : ZMod 5) ^ 2 = 2 := by
    rw [h']; ring
  generalize (x : ZMod 5) = z at h6
  revert z
  decide

theorem coprime_pow_pow_iff (a b m n : ℕ) (hm : 0 < m) (hn : 0 < n) : Nat.Coprime (a ^ m) (b ^ n) ↔ Nat.Coprime a b := by
  rw [Nat.coprime_pow_left_iff hm, Nat.coprime_pow_right_iff hn]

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

theorem sum_proper_divisors_28 : ∑ i ∈ Nat.properDivisors 28, i = 28 := by
  first
  | decide
  | rfl
  | (have h : Nat.properDivisors 28 = {1, 2, 4, 7, 14} := by decide
     rw [h]
     rfl)
  | (simp (config := {decide := true}) [Nat.properDivisors])

lemma sq_mod_eight_cases_aux (a : ℤ) : a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := by
  have h : a % 8 = 0 ∨ a % 8 = 1 ∨ a % 8 = 2 ∨ a % 8 = 3 ∨ a % 8 = 4 ∨ a % 8 = 5 ∨ a % 8 = 6 ∨ a % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> simp [pow_two, Int.mul_emod, h]

theorem sum_three_squares_mod_eight_ne_seven (a b c : ℤ) : (a ^ 2 + b ^ 2 + c ^ 2) % 8 ≠ 7 := by
  have ha := sq_mod_eight_cases_aux a
  have hb := sq_mod_eight_cases_aux b
  have hc := sq_mod_eight_cases_aux c
  generalize a ^ 2 = x at *
  generalize b ^ 2 = y at *
  generalize c ^ 2 = z at *
  omega

lemma cube_mod_nine_cases_aux (a : ℤ) : a ^ 3 % 9 = 0 ∨ a ^ 3 % 9 = 1 ∨ a ^ 3 % 9 = 8 := by
  have h : a % 9 = 0 ∨ a % 9 = 1 ∨ a % 9 = 2 ∨ a % 9 = 3 ∨ a % 9 = 4 ∨ a % 9 = 5 ∨ a % 9 = 6 ∨ a % 9 = 7 ∨ a % 9 = 8 := by omega
  rcases h with h | h | h | h | h | h | h | h | h <;> simp [pow_succ, Int.mul_emod, h]

theorem sum_three_cubes_mod_nine_ne_four_five (a b c : ℤ) : (a ^ 3 + b ^ 3 + c ^ 3) % 9 ≠ 4 ∧ (a ^ 3 + b ^ 3 + c ^ 3) % 9 ≠ 5 := by
  have ha := cube_mod_nine_cases_aux a
  have hb := cube_mod_nine_cases_aux b
  have hc := cube_mod_nine_cases_aux c
  generalize a ^ 3 = x at *
  generalize b ^ 3 = y at *
  generalize c ^ 3 = z at *
  omega

theorem carmichael_561 : ¬ Nat.Prime 561 ∧ 5 ^ 560 % 561 = 1 := by
  constructor
  · norm_num
  · have h : (5:ℕ) ^ 560 = (5 ^ 56) ^ 10 := pow_mul 5 56 10
    rw [h]
    norm_num

theorem not_three_dvd_sq_add_self_add_two (n : ℤ) : ¬ (3 : ℤ) ∣ n ^ 2 + n + 2 := by
  intro h
  have hmod : (n ^ 2 + n + 2) % 3 = 0 := Int.emod_eq_zero_of_dvd h
  have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h3 with h3 | h3 | h3 <;> simp [pow_two, Int.add_emod, Int.mul_emod, h3] at hmod

theorem sq_mod_three_zero_or_one (n : ℤ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [pow_two, Int.mul_emod, h]

theorem thirteen_dvd_three_pow_three_mul_sub_one (n : ℕ) : (13 : ℤ) ∣ 3 ^ (3 * n) - 1 := by
  have h : (3:ℤ)^(3*n) = 27^n := by
    rw [pow_mul]; norm_num
  have h1 := sub_dvd_pow_sub_pow (27:ℤ) 1 n
  rw [h]
  simp only [one_pow] at h1
  have h2 : (13:ℤ) ∣ 27 - 1 := by norm_num
  exact dvd_trans h2 h1

theorem chicken_mcnugget_three_five (n : ℕ) (h : 8 ≤ n) : ∃ a b : ℕ, 3 * a + 5 * b = n := by
  have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h3 with h3 | h3 | h3
  · exact ⟨n / 3, 0, by omega⟩
  · exact ⟨(n - 10) / 3, 2, by omega⟩
  · exact ⟨(n - 5) / 3, 1, by omega⟩

theorem card_divisors_thirty_six : (Nat.divisors 36).card = 9 := by
  first
  | decide
  | rfl
  | simp (config := {decide := true}) [Nat.divisors]
  | (have h : Nat.divisors 36 = {1, 2, 3, 4, 6, 9, 12, 18, 36} := by decide
     rw [h]
     rfl)

theorem gcd_add_two_mul_dvd_three (a b : ℕ) (h : Nat.Coprime a b) : Nat.gcd (a + 2 * b) (2 * a + b) ∣ 3 := by
  have h1 : Nat.gcd (a + 2 * b) (2 * a + b) ∣ a + 2 * b := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (a + 2 * b) (2 * a + b) ∣ 2 * a + b := Nat.gcd_dvd_right _ _
  generalize Nat.gcd (a + 2 * b) (2 * a + b) = d at h1 h2 ⊢
  have h3 : d ∣ 3 * b := by
    have h : d ∣ (2 * a + b) + 3 * b := by
      have e : (2 * a + b) + 3 * b = 2 * (a + 2 * b) := by ring
      rw [e]
      exact Dvd.dvd.mul_left h1 2
    exact (Nat.dvd_add_right h2).mp h
  have h4 : d ∣ 3 * a := by
    have h : d ∣ (a + 2 * b) + 3 * a := by
      have e : (a + 2 * b) + 3 * a = 2 * (2 * a + b) := by ring
      rw [e]
      exact Dvd.dvd.mul_left h2 2
    exact (Nat.dvd_add_right h1).mp h
  have h5 := Nat.dvd_gcd h4 h3
  rw [Nat.gcd_mul_left] at h5
  have h6 : Nat.gcd a b = 1 := h
  rw [h6, mul_one] at h5
  exact h5

theorem sq_ne_sq_add_one_nat (n k : ℕ) (hn : 0 < n) : k ^ 2 ≠ n ^ 2 + 1 := by
  intro h
  by_cases hk : k ≤ n
  · have : k ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hk 2
    omega
  · have hk' : n + 1 ≤ k := by omega
    have : (n + 1) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hk' 2
    nlinarith

theorem sum_divisors_thirty_six : ∑ d ∈ Nat.divisors 36, d = 91 := by
  first
  | decide
  | rfl
  | (have h : Nat.divisors 36 = {1, 2, 3, 4, 6, 9, 12, 18, 36} := by decide
     rw [h]
     rfl)
  | simp (config := {decide := true}) [Nat.divisors]
  | norm_num [Nat.divisors]

theorem sq_add_sq_add_prod_sq (n : ℤ) : n ^ 2 + (n + 1) ^ 2 + (n * (n + 1)) ^ 2 = (n ^ 2 + n + 1) ^ 2 := by
  ring

theorem no_sq_eq_neg_one_zmod_eleven : ¬ ∃ x : ZMod 11, x ^ 2 = -1 := by
  rintro ⟨x, hx⟩
  revert x
  decide

theorem not_prime_forty_one_poly : ¬ Nat.Prime (41 ^ 2 + 41 + 41) := by
  first
  | norm_num
  | (intro hp
     have hd : 41 ∣ 41 ^ 2 + 41 + 41 := ⟨43, by norm_num⟩
     rcases hp.eq_one_or_self_of_dvd 41 hd with h | h <;> norm_num at h)

theorem mul_succ_ne_sq (n k : ℕ) (hn : 0 < n) : n * (n + 1) ≠ k ^ 2 := by
  intro h
  by_cases hk : k ≤ n
  · have : k ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hk 2
    nlinarith
  · have hk' : n + 1 ≤ k := by omega
    have : (n + 1) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hk' 2
    nlinarith

end NumberTheory
