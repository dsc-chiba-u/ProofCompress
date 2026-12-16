import Mathlib

namespace NumberTheory

theorem sum_proper_divisors_28 : ∑ i ∈ Nat.properDivisors 28, i = 28 := by
  decide

theorem gcd_add_two_mul_dvd_three (a b : ℕ) (h : Nat.Coprime a b) : Nat.gcd (a + 2 * b) (2 * a + b) ∣ 3 := by
  have h1 : Nat.gcd (a + 2 * b) (2 * a + b) ∣ a + 2 * b := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (a + 2 * b) (2 * a + b) ∣ 2 * a + b := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (a + 2 * b) (2 * a + b) ∣ 3 * a := by
    have h5 : Nat.gcd (a + 2 * b) (2 * a + b) ∣ (a + 2 * b) + 3 * a := by
      have e : (a + 2 * b) + 3 * a = 2 * (2 * a + b) := by ring
      rw [e]
      exact Dvd.dvd.mul_left h2 2
    exact (Nat.dvd_add_right h1).mp h5
  have h4 : Nat.gcd (a + 2 * b) (2 * a + b) ∣ 3 * b := by
    have h5 : Nat.gcd (a + 2 * b) (2 * a + b) ∣ (2 * a + b) + 3 * b := by
      have e : (2 * a + b) + 3 * b = 2 * (a + 2 * b) := by ring
      rw [e]
      exact Dvd.dvd.mul_left h1 2
    exact (Nat.dvd_add_right h2).mp h5
  have h6 := Nat.dvd_gcd h3 h4
  rw [Nat.gcd_mul_left, h.gcd_eq_one, mul_one] at h6
  exact h6

lemma cube_mod_nine_aux (a : ℤ) : a ^ 3 % 9 = 0 ∨ a ^ 3 % 9 = 1 ∨ a ^ 3 % 9 = 8 := by
  have h : a % 9 = 0 ∨ a % 9 = 1 ∨ a % 9 = 2 ∨ a % 9 = 3 ∨ a % 9 = 4 ∨ a % 9 = 5 ∨ a % 9 = 6 ∨ a % 9 = 7 ∨ a % 9 = 8 := by omega
  rcases h with h | h | h | h | h | h | h | h | h <;> simp [pow_succ, Int.mul_emod, h]

theorem sum_three_cubes_mod_nine_ne_four_five (a b c : ℤ) : (a ^ 3 + b ^ 3 + c ^ 3) % 9 ≠ 4 ∧ (a ^ 3 + b ^ 3 + c ^ 3) % 9 ≠ 5 := by
  have ha := cube_mod_nine_aux a
  have hb := cube_mod_nine_aux b
  have hc := cube_mod_nine_aux c
  generalize a ^ 3 = x at *
  generalize b ^ 3 = y at *
  generalize c ^ 3 = z at *
  omega

theorem mul_succ_ne_sq (n k : ℕ) (hn : 0 < n) : n * (n + 1) ≠ k ^ 2 := by
  intro h
  by_cases hk : k ≤ n
  · have h2 : k ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hk 2
    nlinarith
  · have hk' : n + 1 ≤ k := by omega
    have h2 : (n + 1) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hk' 2
    nlinarith

theorem no_sq_eq_neg_one_zmod_eleven : ¬ ∃ x : ZMod 11, x ^ 2 = -1 := by
  rintro ⟨x, hx⟩
  fin_cases x <;> revert hx <;> decide

theorem not_three_dvd_sq_add_self_add_two (n : ℤ) : ¬ (3 : ℤ) ∣ n ^ 2 + n + 2 := by
  intro hd
  have h2 : (n ^ 2 + n + 2) % 3 = 0 := Int.emod_eq_zero_of_dvd hd
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [pow_two, Int.add_emod, Int.mul_emod, h] at h2

theorem prime_mod_four_one_or_three (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p % 4 = 1 ∨ p % 4 = 3 := by
  rcases hp.eq_two_or_odd with h2 | h2
  · exact absurd h2 h
  · omega

theorem fermat_number_five_dvd_641 : 641 ∣ 2 ^ (2 ^ 5) + 1 := by
  norm_num

theorem prime_seven_thousand_nine_hundred_nineteen : Nat.Prime 7919 := by
  norm_num

theorem six_dvd_cube_add_eleven_mul (n : ℤ) : 6 ∣ n ^ 3 + 11 * n := by
  apply Int.dvd_of_emod_eq_zero
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;> simp [pow_succ, Int.add_emod, Int.mul_emod, h]

theorem linear_congruence_seven_mul_mod_ten (x : ℤ) : 7 * x ≡ 1 [ZMOD 10] ↔ x ≡ 3 [ZMOD 10] := by
  unfold Int.ModEq
  omega

lemma sq_mod_eight_aux (a : ℤ) : a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := by
  have h : a % 8 = 0 ∨ a % 8 = 1 ∨ a % 8 = 2 ∨ a % 8 = 3 ∨ a % 8 = 4 ∨ a % 8 = 5 ∨ a % 8 = 6 ∨ a % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> simp [pow_two, Int.mul_emod, h]

theorem sum_three_squares_mod_eight_ne_seven (a b c : ℤ) : (a ^ 2 + b ^ 2 + c ^ 2) % 8 ≠ 7 := by
  have ha := sq_mod_eight_aux a
  have hb := sq_mod_eight_aux b
  have hc := sq_mod_eight_aux c
  generalize a ^ 2 = x at *
  generalize b ^ 2 = y at *
  generalize c ^ 2 = z at *
  omega

theorem thirteen_dvd_three_pow_three_mul_sub_one (n : ℕ) : (13 : ℤ) ∣ 3 ^ (3 * n) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    have h : (3:ℤ)^(3*(n+1)) = 3^(3*n) * 27 := by
      rw [show 3*(n+1) = 3*n+3 by ring, pow_add]
      norm_num
    refine ⟨27*k+2, ?_⟩
    rw [h]
    linarith

theorem sq_add_sq_add_prod_sq (n : ℤ) : n ^ 2 + (n + 1) ^ 2 + (n * (n + 1)) ^ 2 = (n ^ 2 + n + 1) ^ 2 := by
  ring

theorem card_filter_dvd_Icc (n d : ℕ) : (Finset.filter (fun k => d ∣ k) (Finset.Icc 1 n)).card = n / d := by
  have h : Finset.Icc 1 n = Finset.Ioc 0 n := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [h]
  exact Nat.Ioc_filter_dvd_card_eq_div n d

theorem sq_ne_five_mul_add_two : ¬ ∃ x y : ℤ, x ^ 2 = 5 * y + 2 := by
  rintro ⟨x, y, h⟩
  have h2 : x ^ 2 % 5 = 2 := by omega
  have hx : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  rcases hx with hx | hx | hx | hx | hx <;> simp [pow_two, Int.mul_emod, hx] at h2

theorem coprime_pow_pow_iff (a b m n : ℕ) (hm : 0 < m) (hn : 0 < n) : Nat.Coprime (a ^ m) (b ^ n) ↔ Nat.Coprime a b := by
  rw [Nat.coprime_pow_left_iff hm, Nat.coprime_pow_right_iff hn]

theorem sum_divisors_thirty_six : ∑ d ∈ Nat.divisors 36, d = 91 := by
  decide

theorem coprime_two_pow_add_one_sub_one (n : ℕ) (hn : 0 < n) : Nat.Coprime (2 ^ n + 1) (2 ^ n - 1) := by
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ n = m + 1 :=
    ⟨2 ^ n - 1, by have := Nat.one_le_two_pow (n := n); omega⟩
  have hdvd : 2 ∣ 2 ^ n := dvd_pow_self 2 (Nat.ne_of_gt hn)
  rw [hm] at hdvd
  have hodd : m % 2 = 1 := by omega
  rw [hm]
  have e0 : m + 1 + 1 - 1 = m + 1 := by omega
  have e1 : m + 1 - 1 = m := by omega
  rw [e1]
  show Nat.gcd (m + 1 + 1) m = 1
  have h1 := Nat.gcd_dvd_left (m + 1 + 1) m
  have h2 := Nat.gcd_dvd_right (m + 1 + 1) m
  generalize Nat.gcd (m + 1 + 1) m = d at *
  have e : m + 1 + 1 = m + 2 := by omega
  rw [e] at h1
  have h3 : d ∣ 2 := (Nat.dvd_add_right h2).mp h1
  rcases (Nat.dvd_prime Nat.prime_two).mp h3 with h | h
  · exact h
  · subst h
    omega

theorem card_divisors_thirty_six : (Nat.divisors 36).card = 9 := by
  decide

theorem four_pow_mod_three (n : ℕ) : 4 ^ n % 3 = 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    omega

theorem carmichael_561 : ¬ Nat.Prime 561 ∧ 5 ^ 560 % 561 = 1 := by
  refine ⟨by norm_num, ?_⟩
  have h : (5:ℕ) ^ 560 = (5 ^ 8) ^ 70 := pow_mul 5 8 70
  rw [h, Nat.pow_mod]
  norm_num

theorem coprime_two_pow_of_odd (k m : ℕ) (h : Odd m) : Nat.Coprime (2 ^ k) m := by
  have h2 : Nat.Coprime 2 m := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    obtain ⟨t, ht⟩ := h
    intro hd
    omega
  exact Nat.Coprime.pow_left k h2

theorem eleven_dvd_three_pow_five_mul_sub_one (n : ℕ) : (11 : ℤ) ∣ 3 ^ (5 * n) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    have h : (3:ℤ)^(5*(n+1)) = 3^(5*n) * 243 := by
      rw [show 5*(n+1) = 5*n+5 by ring, pow_add]
      norm_num
    refine ⟨243*k+22, ?_⟩
    rw [h]
    linarith

theorem sq_mod_three_zero_or_one (n : ℤ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [pow_two, Int.mul_emod, h]

theorem chicken_mcnugget_three_five (n : ℕ) (h : 8 ≤ n) : ∃ a b : ℕ, 3 * a + 5 * b = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h11 : n < 11
    · interval_cases n
      · exact ⟨1, 1, by norm_num⟩
      · exact ⟨3, 0, by norm_num⟩
      · exact ⟨0, 2, by norm_num⟩
    · obtain ⟨a, b, hab⟩ := ih (n - 3) (by omega) (by omega)
      exact ⟨a + 1, b, by omega⟩

theorem prime_dvd_sq_add_sq_of_mod_four_eq_three (p : ℕ) (hp : p.Prime) (h4 : p % 4 = 3) (a b : ℤ) (h : (p : ℤ) ∣ a ^ 2 + b ^ 2) : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  haveI := Fact.mk hp
  have hz : (((a ^ 2 + b ^ 2 : ℤ)) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  push_cast at hz
  have eq : (a : ZMod p) ^ 2 = -(b : ZMod p) ^ 2 := eq_neg_of_add_eq_zero_left hz
  constructor
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    by_contra ha
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq ha eq h4
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    by_contra hb
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hb eq h4

theorem sq_ne_sq_add_one_nat (n k : ℕ) (hn : 0 < n) : k ^ 2 ≠ n ^ 2 + 1 := by
  intro h
  by_cases hk : k ≤ n
  · have h2 : k ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hk 2
    omega
  · have hk' : n + 1 ≤ k := by omega
    have h2 : (n + 1) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hk' 2
    nlinarith

theorem square_last_digit_excluded (n : ℕ) : n ^ 2 % 10 ≠ 2 ∧ n ^ 2 % 10 ≠ 3 ∧ n ^ 2 % 10 ≠ 7 ∧ n ^ 2 % 10 ≠ 8 := by
  have e : n ^ 2 % 10 = (n % 10) * (n % 10) % 10 := by rw [pow_two, Nat.mul_mod]
  rw [e]
  have h : n % 10 < 10 := Nat.mod_lt _ (by norm_num)
  generalize n % 10 = r at *
  interval_cases r <;> simp

theorem not_prime_forty_one_poly : ¬ Nat.Prime (41 ^ 2 + 41 + 41) := by
  norm_num

lemma sq_mod_four_aux (x : ℤ) : (x % 2 = 0 ∧ x ^ 2 % 4 = 0) ∨ (x % 2 = 1 ∧ x ^ 2 % 4 = 1) := by
  have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  have e : x ^ 2 % 4 = (x % 4) * (x % 4) % 4 := by rw [pow_two, Int.mul_emod]
  rcases h with h | h | h | h <;> rw [h] at e <;> omega

theorem four_dvd_sq_add_sq_imp_even (a b : ℤ) (h : (4 : ℤ) ∣ a ^ 2 + b ^ 2) : Even a ∧ Even b := by
  have h4 : (a ^ 2 + b ^ 2) % 4 = 0 := Int.emod_eq_zero_of_dvd h
  have ha := sq_mod_four_aux a
  have hb := sq_mod_four_aux b
  constructor
  · exact Int.even_iff.mpr (by omega)
  · exact Int.even_iff.mpr (by omega)

theorem minFac_ninety_one : Nat.minFac 91 = 7 := by
  norm_num

end NumberTheory
