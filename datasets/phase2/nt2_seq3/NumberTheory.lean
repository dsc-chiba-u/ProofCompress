import Mathlib

namespace NumberTheory

theorem prime_triple_eq_three (p : ℕ) (h1 : Nat.Prime p) (h2 : Nat.Prime (p + 2)) (h3 : Nat.Prime (p + 4)) : p = 3 := by
  have hp := h1.two_le
  have : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases this with h | h | h
  · have hd : 3 ∣ p := by omega
    rcases h1.eq_one_or_self_of_dvd 3 hd with h' | h'
    · omega
    · omega
  · have hd : 3 ∣ p + 2 := by omega
    rcases h2.eq_one_or_self_of_dvd 3 hd with h' | h'
    · omega
    · omega
  · have hd : 3 ∣ p + 4 := by omega
    rcases h3.eq_one_or_self_of_dvd 3 hd with h' | h'
    · omega
    · omega

theorem not_prime_cube_add_one (n : ℕ) (h : 2 ≤ n) : ¬ Nat.Prime (n ^ 3 + 1) := by
  intro hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hd : (m + 3) ∣ (m + 2) ^ 3 + 1 := ⟨m ^ 2 + 3 * m + 3, by ring⟩
  rcases hp.eq_one_or_self_of_dvd _ hd with h | h
  · omega
  · have e : (m + 2) ^ 3 = m ^ 3 + 6 * m ^ 2 + 12 * m + 8 := by ring
    rw [e] at h
    nlinarith [Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2)]

theorem prime_dvd_two_pow_sub_two (p : ℕ) (hp : Nat.Prime p) : (p : ℤ) ∣ 2 ^ p - 2 := by
  haveI := Fact.mk hp
  have h : (((2:ℤ)^p - 2 : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [ZMod.pow_card, sub_self]
  exact (CharP.intCast_eq_zero_iff (ZMod p) p _).1 h

theorem zmod_exists_sq_neg_one_iff (p : ℕ) [Fact (Nat.Prime p)] : (∃ x : ZMod p, x ^ 2 = -1) ↔ p % 4 ≠ 3 := by
  constructor
  · rintro ⟨x, hx⟩
    exact ZMod.exists_sq_eq_neg_one_iff.1 ⟨x, by linear_combination -hx⟩
  · intro h
    obtain ⟨r, hr⟩ := ZMod.exists_sq_eq_neg_one_iff.2 h
    exact ⟨r, by linear_combination -hr⟩

theorem not_prime_two_pow_twentythree_sub_one : ¬ Nat.Prime (2 ^ 23 - 1) := by
  intro h
  have hd : 47 ∣ 2 ^ 23 - 1 := ⟨178481, by norm_num⟩
  rcases h.eq_one_or_self_of_dvd 47 hd with h' | h'
  · norm_num at h'
  · norm_num at h'

theorem prime_dvd_choose_self_of_pos_lt (p k : ℕ) (hp : Nat.Prime p) (h0 : 0 < k) (hk : k < p) : p ∣ Nat.choose p k := by
  first
  | exact hp.dvd_choose_self h0.ne' hk
  | exact Nat.Prime.dvd_choose hp hk (by omega) le_rfl

theorem exists_int_linear_combination_iff_gcd_dvd (a b c : ℤ) : (∃ x y : ℤ, a * x + b * y = c) ↔ (Int.gcd a b : ℤ) ∣ c := by
  constructor
  · rintro ⟨x, y, h⟩
    rw [← h]
    exact dvd_add (Dvd.dvd.mul_right (Int.gcd_dvd_left ..) x) (Dvd.dvd.mul_right (Int.gcd_dvd_right ..) y)
  · rintro ⟨k, hk⟩
    refine ⟨Int.gcdA a b * k, Int.gcdB a b * k, ?_⟩
    rw [hk]
    have := Int.gcd_eq_gcd_ab a b
    calc a * (Int.gcdA a b * k) + b * (Int.gcdB a b * k)
        = (a * Int.gcdA a b + b * Int.gcdB a b) * k := by ring
      _ = (Int.gcd a b : ℤ) * k := by rw [← this]

theorem prime_one_thousand_nine : Nat.Prime 1009 := by
  norm_num

theorem exists_nat_prime_sum_two_squares (p : ℕ) (hp : Nat.Prime p) (h : p % 4 = 1) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := by
  haveI := Fact.mk hp
  exact Nat.Prime.sq_add_sq (by omega)

theorem not_prime_euler_polynomial_forty : ¬ Nat.Prime (40 ^ 2 + 40 + 41) := by
  intro h
  have hd : 41 ∣ 40 ^ 2 + 40 + 41 := ⟨41, by norm_num⟩
  rcases h.eq_one_or_self_of_dvd 41 hd with h' | h'
  · norm_num at h'
  · norm_num at h'

theorem two_dvd_mul_mul_add_int (a b : ℤ) : (2 : ℤ) ∣ a * b * (a + b) := by
  have ha := Int.emod_two_eq_zero_or_one a
  have hb := Int.emod_two_eq_zero_or_one b
  rcases ha with ha | ha
  · have h : (2:ℤ) ∣ a := by omega
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h b) (a + b)
  · rcases hb with hb | hb
    · have h : (2:ℤ) ∣ b := by omega
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left h a) (a + b)
    · have h : (2:ℤ) ∣ a + b := by omega
      exact Dvd.dvd.mul_left h (a * b)

theorem euler_theorem_modEq_nat (a n : ℕ) (h : Nat.Coprime a n) : a ^ Nat.totient n ≡ 1 [MOD n] := by
  exact Nat.ModEq.pow_totient h

theorem exists_prime_gt_modEq_one_nat (n k : ℕ) (hk : k ≠ 0) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≡ 1 [MOD k] := by
  exact Nat.exists_prime_gt_modEq_one n hk

theorem prime_sq_mod_eight (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : p ^ 2 % 8 = 1 := by
  have h2 : p % 2 = 1 := by
    by_contra hne
    have hd : 2 ∣ p := by omega
    rcases hp.eq_one_or_self_of_dvd 2 hd with h' | h'
    · omega
    · exact h h'.symm
  have hr : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rw [Nat.pow_mod]
  rcases hr with h' | h' | h' | h' <;> rw [h']

theorem no_rat_sq_eq_prime (p : ℕ) (hp : Nat.Prime p) : ¬ ∃ q : ℚ, q ^ 2 = (p : ℚ) := by
  rintro ⟨q, hq⟩
  have h : ((q : ℝ)) ^ 2 = (p : ℝ) := by exact_mod_cast hq
  have h2 : Real.sqrt (p : ℝ) = |(q : ℝ)| := by
    rw [← h, Real.sqrt_sq_eq_abs]
  exact hp.irrational_sqrt ⟨|q|, by rw [h2, Rat.cast_abs]⟩

theorem exists_nat_four_seven_sum (n : ℕ) (h : 18 ≤ n) : ∃ a b : ℕ, 4 * a + 7 * b = n := by
  have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases this with h' | h' | h' | h'
  · exact ⟨n / 4, 0, by omega⟩
  · exact ⟨(n - 21) / 4, 3, by omega⟩
  · exact ⟨(n - 14) / 4, 2, by omega⟩
  · exact ⟨(n - 7) / 4, 1, by omega⟩

theorem int_twentyfour_dvd_sq_sub_one_of_coprime_six (n : ℤ) (h2 : ¬ (2 : ℤ) ∣ n) (h3 : ¬ (3 : ℤ) ∣ n) : (24 : ℤ) ∣ n ^ 2 - 1 := by
  have h : n % 24 = 1 ∨ n % 24 = 5 ∨ n % 24 = 7 ∨ n % 24 = 11 ∨ n % 24 = 13 ∨ n % 24 = 17 ∨ n % 24 = 19 ∨ n % 24 = 23 := by
    omega
  have h4 : n ^ 2 % 24 = 1 := by
    rw [pow_two, Int.mul_emod]
    rcases h with h | h | h | h | h | h | h | h <;> simp [h]
  omega

theorem prime_dvd_mul_prime_cases (p q r : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r) (h : p ∣ q * r) : p = q ∨ p = r := by
  rcases (Nat.Prime.dvd_mul hp).1 h with h' | h'
  · left
    rcases hq.eq_one_or_self_of_dvd p h' with h'' | h''
    · exact absurd h'' hp.one_lt.ne'
    · exact h''
  · right
    rcases hr.eq_one_or_self_of_dvd p h' with h'' | h''
    · exact absurd h'' hp.one_lt.ne'
    · exact h''

theorem six_dvd_mul_succ_two_mul_add_one (n : ℕ) : 6 ∣ n * (n + 1) * (2 * n + 1) := by
  apply Nat.dvd_of_mod_eq_zero
  have h : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : n % 6 <;> simp [Nat.mul_mod, Nat.add_mod, hr]

theorem prime_of_two_pow_sub_one_prime (n : ℕ) (h : Nat.Prime (2 ^ n - 1)) : Nat.Prime n := by
  have hn : n ≠ 1 := by
    rintro rfl
    norm_num at h
  exact (Nat.prime_of_pow_sub_one_prime hn h).2

theorem primeFactors_threeSixty : Nat.primeFactors 360 = {2, 3, 5} := by
  have h : (360:ℕ) = (2^3 * 3^2) * 5 := by norm_num
  rw [h, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three,
    Nat.Prime.primeFactors (by norm_num : Nat.Prime 5)]
  first
  | decide
  | rfl
  | simp
  | (ext x; simp; tauto)

theorem coprime_mul_add_one_left_nat (a b : ℕ) : Nat.Coprime (a * b + 1) a := by
  have h1 : Nat.gcd (a * b + 1) a ∣ a * b + 1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (a * b + 1) a ∣ a * b :=
    Dvd.dvd.mul_right (Nat.gcd_dvd_right _ _) b
  have h3 : Nat.gcd (a * b + 1) a ∣ 1 := by
    first
    | exact (Nat.dvd_add_right h2).mp h1
    | (have := Nat.dvd_sub' h1 h2; simpa using this)
    | (have := (Nat.dvd_add_iff_right h2).2 h1; exact this)
  exact Nat.dvd_one.mp h3

theorem factorial_ten_mod_eleven : Nat.factorial 10 % 11 = 10 := by
  first
  | rfl
  | decide
  | norm_num [Nat.factorial]

theorem dvd_133_eleven_twelve (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨11 * k + 12 ^ (2 * n + 1), ?_⟩
    have e1 : (11:ℕ) ^ (n + 1 + 2) = 11 * 11 ^ (n + 2) := by ring
    have e2 : (12:ℕ) ^ (2 * (n + 1) + 1) = 144 * 12 ^ (2 * n + 1) := by ring
    rw [e1, e2]
    generalize (11:ℕ) ^ (n + 2) = A at *
    generalize (12:ℕ) ^ (2 * n + 1) = B at *
    nlinarith

theorem prime_triple_ten_fourteen (p : ℕ) (h1 : Nat.Prime p) (h2 : Nat.Prime (p + 10)) (h3 : Nat.Prime (p + 14)) : p = 3 := by
  have hp := h1.two_le
  have : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases this with h | h | h
  · have hd : 3 ∣ p := by omega
    rcases h1.eq_one_or_self_of_dvd 3 hd with h' | h'
    · omega
    · omega
  · have hd : 3 ∣ p + 14 := by omega
    rcases h3.eq_one_or_self_of_dvd 3 hd with h' | h'
    · omega
    · omega
  · have hd : 3 ∣ p + 10 := by omega
    rcases h2.eq_one_or_self_of_dvd 3 hd with h' | h'
    · omega
    · omega

theorem zmod_pow_eq_pow_mod_pred (p : ℕ) [Fact (Nat.Prime p)] (x : ZMod p) (hx : x ≠ 0) (n : ℕ) : x ^ n = x ^ (n % (p - 1)) := by
  conv_lhs => rw [← Nat.div_add_mod n (p - 1), pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul]

theorem perfect_six : Nat.Perfect 6 := by
  refine ⟨?_, by norm_num⟩
  first
  | decide
  | rfl
  | simp [show Nat.properDivisors 6 = {1, 2, 3} from by decide]
  | (have : Nat.properDivisors 6 = {1, 2, 3} := by decide
     rw [this]; rfl)

theorem card_divisors_prime_pow_eq (p k : ℕ) (hp : Nat.Prime p) : (Nat.divisors (p ^ k)).card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

theorem gcd_self_add_dvd_right_nat (n k : ℕ) : Nat.gcd n (n + k) ∣ k := by
  have h1 : Nat.gcd n (n + k) ∣ n := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd n (n + k) ∣ n + k := Nat.gcd_dvd_right _ _
  first
  | exact (Nat.dvd_add_right h1).mp h2
  | exact (Nat.dvd_add_iff_right h1).mpr h2
  | (have := Nat.dvd_sub' h2 h1; simpa using this)

theorem prime_of_sum_properDivisors_eq_one (n : ℕ) (h : ∑ d ∈ Nat.properDivisors n, d = 1) : Nat.Prime n := by
  by_cases h0 : n = 0
  · subst h0
    simp at h
  by_cases h1 : n = 1
  · subst h1
    simp at h
  by_contra hnp
  have hpm : Nat.Prime n.minFac := Nat.minFac_prime h1
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hne : n.minFac ≠ n := by
    intro e
    apply hnp
    rw [← e]
    exact hpm
  have hlt : n.minFac < n :=
    lt_of_le_of_ne (Nat.minFac_le (by omega)) hne
  have h2 := hpm.two_le
  have hsub : ({1, n.minFac} : Finset ℕ) ⊆ Nat.properDivisors n := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Nat.mem_properDivisors]
    rcases hx with hx | hx
    · rw [hx]
      exact ⟨one_dvd _, by omega⟩
    · rw [hx]
      exact ⟨hdvd, hlt⟩
  have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
  rw [Finset.sum_pair (by omega)] at hle
  omega

theorem euler_one_sum_multiples_three_five : ∑ k ∈ (Finset.range 1000).filter (fun k => 3 ∣ k ∨ 5 ∣ k), k = 233168 := by
  decide +kernel

end NumberTheory
