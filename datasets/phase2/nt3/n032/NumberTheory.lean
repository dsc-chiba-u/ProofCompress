import Mathlib

namespace NumberTheory

theorem four_pow_mod_three (n : ℕ) : 4 ^ n % 3 = 1 := by
  rw [Nat.pow_mod]
  norm_num

theorem sq_mod_three_zero_or_one (n : ℤ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;> rw [pow_two, Int.mul_emod, h] <;> norm_num

theorem sum_proper_divisors_28 : ∑ i ∈ Nat.properDivisors 28, i = 28 := by
  first
    | decide
    | rfl
    | simp [Nat.properDivisors, Finset.sum_filter, Finset.sum_range_succ]

theorem not_three_dvd_sq_add_self_add_two (n : ℤ) : ¬ (3 : ℤ) ∣ n ^ 2 + n + 2 := by
  intro h
  have h3 : (n^2 + n + 2) % 3 = 0 := Int.emod_eq_zero_of_dvd h
  have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases this with h0 | h1 | h2
  · simp [pow_two, Int.add_emod, Int.mul_emod, h0] at h3
  · simp [pow_two, Int.add_emod, Int.mul_emod, h1] at h3
  · simp [pow_two, Int.add_emod, Int.mul_emod, h2] at h3

theorem sum_three_squares_mod_eight_ne_seven (a b c : ℤ) : (a ^ 2 + b ^ 2 + c ^ 2) % 8 ≠ 7 := by
  have key : ∀ x : ℤ, x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4 := by
    intro x
    have h : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
    rcases h with h | h | h | h | h | h | h | h <;>
      simp [pow_two, Int.mul_emod, h]
  have ha := key a
  have hb := key b
  have hc := key c
  generalize a^2 = p at *
  generalize b^2 = q at *
  generalize c^2 = r at *
  omega

theorem sum_three_cubes_mod_nine_ne_four_five (a b c : ℤ) : (a ^ 3 + b ^ 3 + c ^ 3) % 9 ≠ 4 ∧ (a ^ 3 + b ^ 3 + c ^ 3) % 9 ≠ 5 := by
  have h : ∀ x : ℤ, x^3 % 9 = 0 ∨ x^3 % 9 = 1 ∨ x^3 % 9 = 8 := by
    intro x
    have hx : x % 9 = 0 ∨ x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 3 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨ x % 9 = 6 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
    have e : ∃ m : ℤ, x^3 = 9*m + (x%9)^3 := by
      refine ⟨81*(x/9)^3 + 27*(x/9)^2*(x%9) + 3*(x/9)*(x%9)^2, ?_⟩
      have h9 : x = 9*(x/9) + x%9 := by omega
      conv_lhs => rw [h9]
      ring
    obtain ⟨m, hm⟩ := e
    generalize x^3 = y at hm ⊢
    rcases hx with hx | hx | hx | hx | hx | hx | hx | hx | hx <;>
    · rw [hx] at hm
      norm_num at hm
      omega
  have ha := h a
  have hb := h b
  have hc := h c
  generalize a^3 = p at ha ⊢
  generalize b^3 = q at hb ⊢
  generalize c^3 = r at hc ⊢
  constructor <;> omega

theorem square_last_digit_excluded (n : ℕ) : n ^ 2 % 10 ≠ 2 ∧ n ^ 2 % 10 ≠ 3 ∧ n ^ 2 % 10 ≠ 7 ∧ n ^ 2 % 10 ≠ 8 := by
  have h := Nat.pow_mod n 2 10
  have hr : n % 10 < 10 := Nat.mod_lt _ (by norm_num)
  rw [h]
  generalize n % 10 = r at hr ⊢
  interval_cases r <;> simp

theorem thirteen_dvd_three_pow_three_mul_sub_one (n : ℕ) : (13 : ℤ) ∣ 3 ^ (3 * n) - 1 := by
  have h : (27:ℤ) - 1 ∣ 27 ^ n - 1 ^ n := sub_dvd_pow_sub_pow _ _ _
  rw [one_pow] at h
  have h2 : (3:ℤ) ^ (3 * n) = 27 ^ n := by
    rw [pow_mul]; norm_num
  rw [h2]
  have h3 : (13:ℤ) ∣ 27 - 1 := ⟨2, by norm_num⟩
  exact dvd_trans h3 h

theorem prime_mod_four_one_or_three (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p % 4 = 1 ∨ p % 4 = 3 := by
  have h2 : p % 2 = 1 := by
    by_contra hne
    have h0 : p % 2 = 0 := by omega
    have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0)
    omega
  omega

theorem fermat_number_five_dvd_641 : 641 ∣ 2 ^ (2 ^ 5) + 1 := by norm_num

theorem not_prime_forty_one_poly : ¬ Nat.Prime (41 ^ 2 + 41 + 41) := by
  norm_num

theorem coprime_two_pow_of_odd (k m : ℕ) (h : Odd m) : Nat.Coprime (2 ^ k) m := by
  obtain ⟨t, ht⟩ := h
  apply Nat.Coprime.pow_left
  apply (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
  intro hd
  omega

theorem carmichael_561 : ¬ Nat.Prime 561 ∧ 5 ^ 560 % 561 = 1 := by
  constructor
  · norm_num
  · have h : (5:ℕ) ^ 560 = (5 ^ 35) ^ 16 := pow_mul 5 35 16
    rw [h, Nat.pow_mod]
    norm_num

theorem gcd_add_two_mul_dvd_three (a b : ℕ) (h : Nat.Coprime a b) : Nat.gcd (a + 2 * b) (2 * a + b) ∣ 3 := by
  have h1 : Nat.gcd (a + 2 * b) (2 * a + b) ∣ a + 2 * b := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (a + 2 * b) (2 * a + b) ∣ 2 * a + b := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (a + 2 * b) (2 * a + b) ∣ 3 * b := by
    have h4 : Nat.gcd (a + 2 * b) (2 * a + b) ∣ 2 * (a + 2 * b) := Dvd.dvd.mul_left h1 2
    have e : 2 * (a + 2 * b) = (2 * a + b) + 3 * b := by ring
    rw [e] at h4
    first
      | exact (Nat.dvd_add_right h2).mp h4
      | exact (Nat.dvd_add_iff_right h2).mpr h4
  have h5 : Nat.gcd (a + 2 * b) (2 * a + b) ∣ 3 * a := by
    have h4 : Nat.gcd (a + 2 * b) (2 * a + b) ∣ 2 * (2 * a + b) := Dvd.dvd.mul_left h2 2
    have e : 2 * (2 * a + b) = (a + 2 * b) + 3 * a := by ring
    rw [e] at h4
    first
      | exact (Nat.dvd_add_right h1).mp h4
      | exact (Nat.dvd_add_iff_right h1).mpr h4
  have h6 := Nat.dvd_gcd h5 h3
  rw [Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one h] at h6
  simpa using h6

theorem eleven_dvd_three_pow_five_mul_sub_one (n : ℕ) : (11 : ℤ) ∣ 3 ^ (5 * n) - 1 := by
  rw [pow_mul]
  have h := sub_dvd_pow_sub_pow ((3:ℤ)^5) 1 n
  rw [one_pow] at h
  exact dvd_trans ⟨22, by norm_num⟩ h

theorem sq_add_sq_add_prod_sq (n : ℤ) : n ^ 2 + (n + 1) ^ 2 + (n * (n + 1)) ^ 2 = (n ^ 2 + n + 1) ^ 2 := by
  ring

theorem card_divisors_thirty_six : (Nat.divisors 36).card = 9 := by
  first
    | rfl
    | decide
    | simp
    | norm_num [Nat.divisors]

theorem coprime_two_pow_add_one_sub_one (n : ℕ) (hn : 0 < n) : Nat.Coprime (2 ^ n + 1) (2 ^ n - 1) := by
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ n = m + 1 := ⟨2 ^ n - 1, by omega⟩
  have h2 : 2 ∣ 2 ^ n := dvd_pow_self 2 hn.ne'
  have hsub : 2 ^ n - 1 = m := by omega
  rw [hsub, hm]
  rw [hm] at h2
  have hodd : ¬ 2 ∣ m := by omega
  have h1 := Nat.gcd_dvd_left (m + 1 + 1) m
  have h3 := Nat.gcd_dvd_right (m + 1 + 1) m
  have hd : Nat.gcd (m + 1 + 1) m ∣ 2 := by
    have h1' : Nat.gcd (m + 1 + 1) m ∣ m + 2 := h1
    exact (Nat.dvd_add_right h3).mp h1'
  have := (Nat.dvd_prime Nat.prime_two).1 hd
  rcases this with h | h
  · exact h
  · rw [h] at h3
    exact absurd h3 hodd

theorem coprime_pow_pow_iff (a b m n : ℕ) (hm : 0 < m) (hn : 0 < n) : Nat.Coprime (a ^ m) (b ^ n) ↔ Nat.Coprime a b := by
  rw [Nat.coprime_pow_left_iff hm, Nat.coprime_pow_right_iff hn]

theorem sq_ne_sq_add_one_nat (n k : ℕ) (hn : 0 < n) : k ^ 2 ≠ n ^ 2 + 1 := by
  intro h
  rcases Nat.lt_or_ge n k with hk | hk
  · have h1 : (n+1)^2 ≤ k^2 := Nat.pow_le_pow_left hk 2
    have h2 : (n+1)^2 = n^2 + 2*n + 1 := by ring
    omega
  · have h1 : k^2 ≤ n^2 := Nat.pow_le_pow_left hk 2
    omega

theorem mul_succ_ne_sq (n k : ℕ) (hn : 0 < n) : n * (n + 1) ≠ k ^ 2 := by
  intro h
  have h1 : n < k := by
    by_contra hk
    push_neg at hk
    have : k ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hk 2
    nlinarith
  have h2 : k < n + 1 := by
    by_contra hk
    push_neg at hk
    have : (n + 1) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hk 2
    nlinarith
  omega

theorem prime_dvd_sq_add_sq_of_mod_four_eq_three (p : ℕ) (hp : p.Prime) (h4 : p % 4 = 3) (a b : ℤ) (h : (p : ℤ) ∣ a ^ 2 + b ^ 2) : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  haveI := Fact.mk hp
  have h0 : ((a : ZMod p))^2 + (b : ZMod p)^2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a^2+b^2) p).mpr h
    push_cast at this
    exact this
  have ha : (a : ZMod p) = 0 := by
    by_contra hne
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (x := (b : ZMod p)) (y := (a : ZMod p)) hne
      (by linear_combination h0) h4
  have hb : (b : ZMod p) = 0 := by
    by_contra hne
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (x := (a : ZMod p)) (y := (b : ZMod p)) hne
      (by linear_combination h0) h4
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb⟩

theorem card_filter_dvd_Icc (n d : ℕ) : (Finset.filter (fun k => d ∣ k) (Finset.Icc 1 n)).card = n / d := by
  have h : Finset.Icc 1 n = Finset.Ioc 0 n := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [h]
  exact Nat.Ioc_filter_dvd_card_eq_div n d

theorem sq_ne_five_mul_add_two : ¬ ∃ x y : ℤ, x ^ 2 = 5 * y + 2 := by
  rintro ⟨x, y, h⟩
  have h1 : (x ^ 2) % 5 = 2 := by omega
  have h2 : (x ^ 2) % 5 = ((x % 5) * (x % 5)) % 5 := by
    rw [pow_two, Int.mul_emod]
  have h3 : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  rcases h3 with h3 | h3 | h3 | h3 | h3 <;> rw [h3] at h2 <;> omega

theorem no_sq_eq_neg_one_zmod_eleven : ¬ ∃ x : ZMod 11, x ^ 2 = -1 := by
  rintro ⟨x, hx⟩
  revert x
  decide

theorem chicken_mcnugget_three_five (n : ℕ) (h : 8 ≤ n) : ∃ a b : ℕ, 3 * a + 5 * b = n := by
  have key : ∀ k : ℕ, ∃ a b : ℕ, 3 * a + 5 * b = k + 8 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 3
      · interval_cases k
        · exact ⟨1, 1, by norm_num⟩
        · exact ⟨3, 0, by norm_num⟩
        · exact ⟨0, 2, by norm_num⟩
      · obtain ⟨a, b, hab⟩ := ih (k - 3) (by omega)
        exact ⟨a + 1, b, by omega⟩
  obtain ⟨a, b, hab⟩ := key (n - 8)
  exact ⟨a, b, by omega⟩

theorem four_dvd_sq_add_sq_imp_even (a b : ℤ) (h : (4 : ℤ) ∣ a ^ 2 + b ^ 2) : Even a ∧ Even b := by
  have h' : (a ^ 2 + b ^ 2) % 4 = 0 := by omega
  rw [Int.add_emod, pow_two, pow_two, Int.mul_emod a a, Int.mul_emod b b] at h'
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rw [Int.even_iff, Int.even_iff]
  rcases ha with h1 | h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2 | h2 <;>
    rw [h1, h2] at h' <;> first | omega | (exfalso; norm_num at h')

theorem linear_congruence_seven_mul_mod_ten (x : ℤ) : 7 * x ≡ 1 [ZMOD 10] ↔ x ≡ 3 [ZMOD 10] := by
  unfold Int.ModEq
  omega

theorem six_dvd_cube_add_eleven_mul (n : ℤ) : 6 ∣ n ^ 3 + 11 * n := by
  apply Int.dvd_of_emod_eq_zero
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;>
  simp [pow_succ, Int.add_emod, Int.mul_emod, h]

theorem minFac_ninety_one : Nat.minFac 91 = 7 := by
  first
  | norm_num
  | decide
  | rfl

theorem prime_seven_thousand_nine_hundred_nineteen : Nat.Prime 7919 := by
  norm_num

theorem sum_divisors_thirty_six : ∑ d ∈ Nat.divisors 36, d = 91 := by
  first
    | decide
    | rfl
    | simp (config := {decide := true}) [Nat.divisors, Finset.sum_filter, Finset.sum_Ico_succ_top]

end NumberTheory
