import Mathlib

namespace NumberTheory

theorem perfect_six : Nat.Perfect 6 := by
  unfold Nat.Perfect
  refine ⟨?_, by norm_num⟩
  first
    | decide
    | rfl
    | (have h : Nat.properDivisors 6 = {1, 2, 3} := by decide
       rw [h]; simp)

theorem euler_theorem_modEq_nat (a n : ℕ) (h : Nat.Coprime a n) : a ^ Nat.totient n ≡ 1 [MOD n] := by
  exact Nat.ModEq.pow_totient h

theorem card_divisors_prime_pow_eq (p k : ℕ) (hp : Nat.Prime p) : (Nat.divisors (p ^ k)).card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

theorem exists_nat_prime_sum_two_squares (p : ℕ) (hp : Nat.Prime p) (h : p % 4 = 1) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := by
  haveI : Fact p.Prime := ⟨hp⟩
  exact Nat.Prime.sq_add_sq (by omega)

theorem prime_sq_mod_eight (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : p ^ 2 % 8 = 1 := by
  rcases hp.eq_two_or_odd with h2 | h2
  · exact absurd h2 h
  · have h8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    rw [Nat.pow_mod]
    rcases h8 with h8 | h8 | h8 | h8 <;> simp [h8]

theorem six_dvd_mul_succ_two_mul_add_one (n : ℕ) : 6 ∣ n * (n + 1) * (2 * n + 1) := by
  apply Nat.dvd_of_mod_eq_zero
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem zmod_pow_eq_pow_mod_pred (p : ℕ) [Fact (Nat.Prime p)] (x : ZMod p) (hx : x ≠ 0) (n : ℕ) : x ^ n = x ^ (n % (p - 1)) := by
  calc x ^ n = x ^ ((p-1) * (n/(p-1)) + n % (p-1)) := by rw [Nat.div_add_mod]
    _ = x ^ (n % (p-1)) := by
      rw [pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul]

theorem prime_one_thousand_nine : Nat.Prime 1009 := by
  norm_num

theorem not_prime_euler_polynomial_forty : ¬ Nat.Prime (40 ^ 2 + 40 + 41) := by
  first
    | norm_num
    | (intro h
       have h2 : (40 ^ 2 + 40 + 41 : ℕ) = 41 * 41 := by norm_num
       rw [h2] at h
       exact (Nat.not_prime_mul (by norm_num) (by norm_num)) h)

theorem prime_triple_eq_three (p : ℕ) (h1 : Nat.Prime p) (h2 : Nat.Prime (p + 2)) (h3 : Nat.Prime (p + 4)) : p = 3 := by
  have h : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h with h | h | h
  · have hd : 3 ∣ p := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h1).mp hd
    omega
  · have hd : 3 ∣ p + 2 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h2).mp hd
    have hp1 : p = 1 := by omega
    rw [hp1] at h1
    exact absurd h1 Nat.not_prime_one
  · have hd : 3 ∣ p + 4 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h3).mp hd
    omega

theorem factorial_ten_mod_eleven : Nat.factorial 10 % 11 = 10 := by
  first
    | rfl
    | decide
    | norm_num [Nat.factorial]

theorem primeFactors_threeSixty : Nat.primeFactors 360 = {2, 3, 5} := by
  have h : (360 : ℕ) = 2 ^ 3 * 3 ^ 2 * 5 := by norm_num
  rw [h, Nat.primeFactors_mul (by norm_num : (2 ^ 3 * 3 ^ 2 : ℕ) ≠ 0) (by norm_num : (5 : ℕ) ≠ 0),
    Nat.primeFactors_mul (by norm_num : (2 ^ 3 : ℕ) ≠ 0) (by norm_num : (3 ^ 2 : ℕ) ≠ 0),
    Nat.primeFactors_prime_pow (by norm_num : (3 : ℕ) ≠ 0) Nat.prime_two,
    Nat.primeFactors_prime_pow (by norm_num : (2 : ℕ) ≠ 0) Nat.prime_three,
    Nat.Prime.primeFactors (by norm_num : Nat.Prime 5)]
  decide

theorem gcd_self_add_dvd_right_nat (n k : ℕ) : Nat.gcd n (n + k) ∣ k := by
  have h1 : Nat.gcd n (n + k) ∣ n := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd n (n + k) ∣ n + k := Nat.gcd_dvd_right _ _
  exact (Nat.dvd_add_right h1).mp h2

theorem int_twentyfour_dvd_sq_sub_one_of_coprime_six (n : ℤ) (h2 : ¬ (2 : ℤ) ∣ n) (h3 : ¬ (3 : ℤ) ∣ n) : (24 : ℤ) ∣ n ^ 2 - 1 := by
  apply Int.dvd_of_emod_eq_zero
  have h : n % 24 = 0 ∨ n % 24 = 1 ∨ n % 24 = 2 ∨ n % 24 = 3 ∨ n % 24 = 4 ∨ n % 24 = 5 ∨ n % 24 = 6 ∨ n % 24 = 7 ∨ n % 24 = 8 ∨ n % 24 = 9 ∨ n % 24 = 10 ∨ n % 24 = 11 ∨ n % 24 = 12 ∨ n % 24 = 13 ∨ n % 24 = 14 ∨ n % 24 = 15 ∨ n % 24 = 16 ∨ n % 24 = 17 ∨ n % 24 = 18 ∨ n % 24 = 19 ∨ n % 24 = 20 ∨ n % 24 = 21 ∨ n % 24 = 22 ∨ n % 24 = 23 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
  first
    | (exfalso; omega)
    | simp [pow_two, Int.sub_emod, Int.mul_emod, h]

theorem exists_prime_gt_modEq_one_nat (n k : ℕ) (hk : k ≠ 0) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≡ 1 [MOD k] := by
  exact Nat.exists_prime_gt_modEq_one n hk

theorem exists_int_linear_combination_iff_gcd_dvd (a b c : ℤ) : (∃ x y : ℤ, a * x + b * y = c) ↔ (Int.gcd a b : ℤ) ∣ c := by
  constructor
  · rintro ⟨x, y, rfl⟩
    have h1 : (Int.gcd a b : ℤ) ∣ a := Int.gcd_dvd_left ..
    have h2 : (Int.gcd a b : ℤ) ∣ b := Int.gcd_dvd_right ..
    exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
  · rintro ⟨k, rfl⟩
    refine ⟨Int.gcdA a b * k, Int.gcdB a b * k, ?_⟩
    have h := Int.gcd_eq_gcd_ab a b
    linear_combination (-k) * h

theorem dvd_133_eleven_twelve (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨11 * k + 12 ^ (2 * n + 1), ?_⟩
    have h : 11 ^ (n + 1 + 2) + 12 ^ (2 * (n + 1) + 1) = 11 * (11 ^ (n + 2) + 12 ^ (2 * n + 1)) + 133 * 12 ^ (2 * n + 1) := by
      ring
    rw [h, hk]
    ring

theorem not_prime_two_pow_twentythree_sub_one : ¬ Nat.Prime (2 ^ 23 - 1) := by
  intro h
  have h47 : 47 ∣ 2 ^ 23 - 1 := by norm_num
  rcases h.eq_one_or_self_of_dvd 47 h47 with h1 | h1 <;> norm_num at h1

theorem prime_of_two_pow_sub_one_prime (n : ℕ) (h : Nat.Prime (2 ^ n - 1)) : Nat.Prime n := by
  have hn : n ≠ 1 := by
    rintro rfl
    norm_num at h
  first
    | exact (Nat.prime_of_pow_sub_one_prime hn h).2
    | exact (Nat.prime_of_pow_sub_one_prime h hn).2

theorem exists_nat_four_seven_sum (n : ℕ) (h : 18 ≤ n) : ∃ a b : ℕ, 4 * a + 7 * b = n := by
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h
  · exact ⟨n / 4, 0, by omega⟩
  · exact ⟨(n - 21) / 4, 3, by omega⟩
  · exact ⟨(n - 14) / 4, 2, by omega⟩
  · exact ⟨(n - 7) / 4, 1, by omega⟩

theorem prime_dvd_choose_self_of_pos_lt (p k : ℕ) (hp : Nat.Prime p) (h0 : 0 < k) (hk : k < p) : p ∣ Nat.choose p k := by
  first
    | exact hp.dvd_choose_self (by omega) hk
    | exact hp.dvd_choose_self hk (by omega)
    | exact hp.dvd_choose hk (by omega) (le_refl p)

theorem prime_triple_ten_fourteen (p : ℕ) (h1 : Nat.Prime p) (h2 : Nat.Prime (p + 10)) (h3 : Nat.Prime (p + 14)) : p = 3 := by
  have h : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h with h | h | h
  · have hd : 3 ∣ p := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h1).mp hd
    omega
  · have hd : 3 ∣ p + 14 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h3).mp hd
    omega
  · have hd : 3 ∣ p + 10 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h2).mp hd
    omega

theorem two_dvd_mul_mul_add_int (a b : ℤ) : (2 : ℤ) ∣ a * b * (a + b) := by
  rcases Int.even_or_odd a with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact ⟨r * b * (a + b), by subst hr; ring⟩
  · rcases Int.even_or_odd b with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact ⟨a * s * (a + b), by subst hs; ring⟩
    · exact ⟨a * b * (r + s + 1), by subst hr; subst hs; ring⟩

theorem no_rat_sq_eq_prime (p : ℕ) (hp : Nat.Prime p) : ¬ ∃ q : ℚ, q ^ 2 = (p : ℚ) := by
  rintro ⟨q, hq⟩
  apply hp.irrational_sqrt
  refine ⟨|q|, ?_⟩
  have h : ((q : ℝ)) ^ 2 = (p : ℝ) := by exact_mod_cast hq
  rw [← h, Real.sqrt_sq_eq_abs]
  first
    | exact Rat.cast_abs
    | simp
    | push_cast; rfl

theorem euler_one_sum_multiples_three_five : ∑ k ∈ (Finset.range 1000).filter (fun k => 3 ∣ k ∨ 5 ∣ k), k = 233168 := by
  first
    | decide +kernel
    | rfl
    | (simp [Finset.sum_filter, Finset.sum_range_succ])

theorem zmod_exists_sq_neg_one_iff (p : ℕ) [Fact (Nat.Prime p)] : (∃ x : ZMod p, x ^ 2 = -1) ↔ p % 4 ≠ 3 := by
  constructor
  · rintro ⟨x, hx⟩
    exact ZMod.exists_sq_eq_neg_one_iff.mp ⟨x, by linear_combination -hx⟩
  · intro h
    obtain ⟨r, hr⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr h
    exact ⟨r, by linear_combination -hr⟩

theorem prime_of_sum_properDivisors_eq_one (n : ℕ) (h : ∑ d ∈ Nat.properDivisors n, d = 1) : Nat.Prime n := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp at h
  · by_contra hnp
    have hmp : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
    have hmd : n.minFac ∣ n := Nat.minFac_dvd n
    have hne : n.minFac ≠ n := by
      intro e
      rw [e] at hmp
      exact hnp hmp
    have hm_mem : n.minFac ∈ n.properDivisors :=
      Nat.mem_properDivisors.mpr ⟨hmd, lt_of_le_of_ne (Nat.le_of_dvd (by omega) hmd) hne⟩
    have h1_mem : 1 ∈ n.properDivisors :=
      Nat.one_mem_properDivisors_iff_one_lt.mpr (by omega)
    have hsub : ({1, n.minFac} : Finset ℕ) ⊆ n.properDivisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h1_mem
      · exact hm_mem
    have hle : ∑ x ∈ ({1, n.minFac} : Finset ℕ), x ≤ ∑ x ∈ n.properDivisors, x :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_pair hmp.one_lt.ne] at hle
    have := hmp.two_le
    omega

theorem gcd_three_mul_add_two_five_mul_add_three (n : ℕ) : Nat.gcd (3 * n + 2) (5 * n + 3) = 1 := by
  have h1 : Nat.gcd (3*n+2) (5*n+3) ∣ 3*n+2 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (3*n+2) (5*n+3) ∣ 5*n+3 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (3*n+2) (5*n+3) ∣ 5*(3*n+2) := Dvd.dvd.mul_left h1 5
  have h4 : Nat.gcd (3*n+2) (5*n+3) ∣ 3*(5*n+3) := Dvd.dvd.mul_left h2 3
  have h5 : 5*(3*n+2) = 3*(5*n+3) + 1 := by ring
  rw [h5] at h3
  have := (Nat.dvd_add_right h4).mp h3
  exact Nat.dvd_one.mp this

theorem not_prime_cube_add_one (n : ℕ) (h : 2 ≤ n) : ¬ Nat.Prime (n ^ 3 + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  intro h
  have hd : (m + 3) ∣ (m + 2) ^ 3 + 1 := ⟨m ^ 2 + 3 * m + 3, by ring⟩
  rcases h.eq_one_or_self_of_dvd (m + 3) hd with h1 | h1
  · omega
  · have : (m + 2) ^ 3 + 1 = m ^ 3 + 6 * m ^ 2 + 12 * m + 9 := by ring
    rw [this] at h1
    nlinarith [Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2)]

theorem prime_dvd_mul_prime_cases (p q r : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r) (h : p ∣ q * r) : p = q ∨ p = r := by
  rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h1
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq).mp h1)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp hr).mp h1)

theorem prime_dvd_two_pow_sub_two (p : ℕ) (hp : Nat.Prime p) : (p : ℤ) ∣ 2 ^ p - 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  rw [ZMod.pow_card]
  exact sub_self _

theorem coprime_mul_add_one_left_nat (a b : ℕ) : Nat.Coprime (a * b + 1) a := by
  show Nat.gcd (a*b+1) a = 1
  have h1 : Nat.gcd (a*b+1) a ∣ a*b+1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (a*b+1) a ∣ a := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (a*b+1) a ∣ a*b := Dvd.dvd.mul_right h2 b
  have := (Nat.dvd_add_right h3).mp h1
  exact Nat.dvd_one.mp this

end NumberTheory
