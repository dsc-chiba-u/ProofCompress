import Mathlib

namespace NumberTheory

theorem prime_of_two_pow_sub_one_prime (n : ℕ) (h : Nat.Prime (2 ^ n - 1)) : Nat.Prime n := by
  have hn : n ≠ 1 := by
    rintro rfl
    norm_num at h
  first
    | exact (Nat.prime_of_pow_sub_one_prime hn h).2
    | exact (Nat.prime_of_pow_sub_one_prime h hn).2

theorem dvd_133_eleven_twelve (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    have h1 : (11:ℕ)^(n+1+2) = 11 * 11^(n+2) := by ring
    have h2 : (12:ℕ)^(2*(n+1)+1) = 144 * 12^(2*n+1) := by ring
    rw [h1, h2]
    exact ⟨11*k + 12^(2*n+1), by linarith⟩

theorem prime_triple_eq_three (p : ℕ) (h1 : Nat.Prime p) (h2 : Nat.Prime (p + 2)) (h3 : Nat.Prime (p + 4)) : p = 3 := by
  have h : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h with h | h | h
  · have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h1).mp hd
    omega
  · have hd : 3 ∣ p + 2 := Nat.dvd_of_mod_eq_zero (by omega)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h2).mp hd
    have hp : p = 1 := by omega
    subst hp
    exact absurd h1 Nat.not_prime_one
  · have hd : 3 ∣ p + 4 := Nat.dvd_of_mod_eq_zero (by omega)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h3).mp hd
    omega

theorem prime_dvd_choose_self_of_pos_lt (p k : ℕ) (hp : Nat.Prime p) (h0 : 0 < k) (hk : k < p) : p ∣ Nat.choose p k := by
  first
  | exact Nat.Prime.dvd_choose_self hp (by omega) hk
  | (have h := Nat.choose_mul_factorial_mul_factorial hk.le
     have hd : p ∣ Nat.choose p k * Nat.factorial k * Nat.factorial (p - k) := by
       rw [h]
       exact (Nat.Prime.dvd_factorial hp).2 le_rfl
     rcases (Nat.Prime.dvd_mul hp).1 hd with h1 | h1
     · rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
       · exact h2
       · have := (Nat.Prime.dvd_factorial hp).1 h2
         omega
     · have := (Nat.Prime.dvd_factorial hp).1 h1
       omega)

theorem euler_theorem_modEq_nat (a n : ℕ) (h : Nat.Coprime a n) : a ^ Nat.totient n ≡ 1 [MOD n] := by
  exact Nat.ModEq.pow_totient h

theorem prime_dvd_two_pow_sub_two (p : ℕ) (hp : Nat.Prime p) : (p : ℤ) ∣ 2 ^ p - 2 := by
  haveI := Fact.mk hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card, sub_self]

theorem card_divisors_prime_pow_eq (p k : ℕ) (hp : Nat.Prime p) : (Nat.divisors (p ^ k)).card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

theorem exists_prime_gt_modEq_one_nat (n k : ℕ) (hk : k ≠ 0) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≡ 1 [MOD k] := by
  exact Nat.exists_prime_gt_modEq_one n hk

theorem exists_int_linear_combination_iff_gcd_dvd (a b c : ℤ) : (∃ x y : ℤ, a * x + b * y = c) ↔ (Int.gcd a b : ℤ) ∣ c := by
  constructor
  · rintro ⟨x, y, h⟩
    rw [← h]
    have ha : (Int.gcd a b : ℤ) ∣ a := Int.gcd_dvd_left ..
    have hb : (Int.gcd a b : ℤ) ∣ b := Int.gcd_dvd_right ..
    exact dvd_add (Dvd.dvd.mul_right ha x) (Dvd.dvd.mul_right hb y)
  · rintro ⟨k, hk⟩
    refine ⟨Int.gcdA a b * k, Int.gcdB a b * k, ?_⟩
    have h := Int.gcd_eq_gcd_ab a b
    rw [hk]
    linear_combination (-k) * h

theorem prime_one_thousand_nine : Nat.Prime 1009 := by norm_num

theorem gcd_self_add_dvd_right_nat (n k : ℕ) : Nat.gcd n (n + k) ∣ k := by
  have h1 : Nat.gcd n (n + k) ∣ n := Nat.gcd_dvd_left n (n + k)
  have h2 : Nat.gcd n (n + k) ∣ n + k := Nat.gcd_dvd_right n (n + k)
  first
    | exact (Nat.dvd_add_right h1).mp h2
    | exact (Nat.dvd_add_iff_right h1).mpr h2
    | simpa using Nat.dvd_sub' h2 h1

theorem coprime_mul_add_one_left_nat (a b : ℕ) : Nat.Coprime (a * b + 1) a := by
  have h1 : Nat.gcd (a * b + 1) a ∣ a * b + 1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (a * b + 1) a ∣ a * b :=
    Dvd.dvd.mul_right (Nat.gcd_dvd_right _ _) b
  have h3 : Nat.gcd (a * b + 1) a ∣ 1 := (Nat.dvd_add_right h2).mp h1
  exact Nat.dvd_one.mp h3

theorem primeFactors_threeSixty : Nat.primeFactors 360 = {2, 3, 5} := by
  have h2 : Nat.primeFactors (2^3) = {2} := by
    rw [Nat.primeFactors_pow _ (by norm_num)]
    exact Nat.Prime.primeFactors Nat.prime_two
  have h3 : Nat.primeFactors (3^2) = {3} := by
    rw [Nat.primeFactors_pow _ (by norm_num)]
    exact Nat.Prime.primeFactors Nat.prime_three
  have h5 : Nat.primeFactors 5 = {5} := Nat.Prime.primeFactors Nat.prime_five
  have h : Nat.primeFactors (2^3*3^2*5) = {2,3,5} := by
    rw [Nat.primeFactors_mul (by norm_num : (2^3*3^2 : ℕ) ≠ 0) (by norm_num : (5:ℕ) ≠ 0),
      Nat.primeFactors_mul (by norm_num : (2^3 : ℕ) ≠ 0) (by norm_num : (3^2 : ℕ) ≠ 0),
      h2, h3, h5]
    decide
  have e : (360:ℕ) = 2^3*3^2*5 := by norm_num
  rw [e]
  exact h

theorem factorial_ten_mod_eleven : Nat.factorial 10 % 11 = 10 := by
  norm_num [Nat.factorial]

theorem prime_sq_mod_eight (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : p ^ 2 % 8 = 1 := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | h2
    · exact absurd h2 h
    · exact h2
  have h8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rw [Nat.pow_mod]
  rcases h8 with h | h | h | h <;> simp [h]

theorem gcd_three_mul_add_two_five_mul_add_three (n : ℕ) : Nat.gcd (3 * n + 2) (5 * n + 3) = 1 := by
  have h1 : Nat.gcd (3 * n + 2) (5 * n + 3) ∣ 3 * n + 2 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (3 * n + 2) (5 * n + 3) ∣ 5 * n + 3 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (3 * n + 2) (5 * n + 3) ∣ 5 * (3 * n + 2) := Dvd.dvd.mul_left h1 5
  have h4 : Nat.gcd (3 * n + 2) (5 * n + 3) ∣ 3 * (5 * n + 3) := Dvd.dvd.mul_left h2 3
  have h5 : 5 * (3 * n + 2) = 3 * (5 * n + 3) + 1 := by ring
  rw [h5] at h3
  have h6 : Nat.gcd (3 * n + 2) (5 * n + 3) ∣ 1 := (Nat.dvd_add_right h4).mp h3
  exact Nat.dvd_one.mp h6

theorem six_dvd_mul_succ_two_mul_add_one (n : ℕ) : 6 ∣ n * (n + 1) * (2 * n + 1) := by
  apply Nat.dvd_of_mod_eq_zero
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem perfect_six : Nat.Perfect 6 := by
  show (∑ i ∈ Nat.properDivisors 6, i = 6) ∧ 0 < 6
  refine ⟨?_, by norm_num⟩
  first
    | decide
    | rfl
    | simp [Nat.properDivisors]

theorem zmod_exists_sq_neg_one_iff (p : ℕ) [Fact (Nat.Prime p)] : (∃ x : ZMod p, x ^ 2 = -1) ↔ p % 4 ≠ 3 := by
  have h := ZMod.exists_sq_eq_neg_one_iff (p := p)
  rw [← h]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, by rw [← hx]; ring⟩
  · rintro ⟨r, hr⟩
    exact ⟨r, by rw [hr]; ring⟩

theorem zmod_pow_eq_pow_mod_pred (p : ℕ) [Fact (Nat.Prime p)] (x : ZMod p) (hx : x ≠ 0) (n : ℕ) : x ^ n = x ^ (n % (p - 1)) := by
  have h := ZMod.pow_card_sub_one_eq_one hx
  calc x ^ n = x ^ ((p - 1) * (n / (p - 1)) + n % (p - 1)) := by
        rw [Nat.div_add_mod n (p - 1)]
    _ = x ^ (n % (p - 1)) := by
        rw [pow_add, pow_mul, h, one_pow, one_mul]

theorem exists_nat_four_seven_sum (n : ℕ) (h : 18 ≤ n) : ∃ a b : ℕ, 4 * a + 7 * b = n := by
  have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h4 with h1 | h1 | h1 | h1
  · exact ⟨n / 4, 0, by omega⟩
  · exact ⟨(n - 21) / 4, 3, by omega⟩
  · exact ⟨(n - 14) / 4, 2, by omega⟩
  · exact ⟨(n - 7) / 4, 1, by omega⟩

theorem no_rat_sq_eq_prime (p : ℕ) (hp : Nat.Prime p) : ¬ ∃ q : ℚ, q ^ 2 = (p : ℚ) := by
  rintro ⟨q, hq⟩
  have h := hp.irrational_sqrt
  apply h
  refine ⟨|q|, ?_⟩
  have h2 : (p : ℝ) = (q : ℝ) ^ 2 := by exact_mod_cast hq.symm
  rw [h2, Real.sqrt_sq_eq_abs]
  simp [Rat.cast_abs]

theorem prime_of_sum_properDivisors_eq_one (n : ℕ) (h : ∑ d ∈ Nat.properDivisors n, d = 1) : Nat.Prime n := by
  by_contra hp
  have hn : 2 ≤ n := by
    rcases n with _ | _ | n
    · simp at h
    · simp at h
    · omega
  have hmp : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
  have hdvd : Nat.minFac n ∣ n := Nat.minFac_dvd n
  have hlt : Nat.minFac n < n := by
    rcases lt_or_eq_of_le (Nat.le_of_dvd (by omega) hdvd) with h1 | h1
    · exact h1
    · exfalso
      apply hp
      rw [← h1]
      exact hmp
  have hsub : ({1, Nat.minFac n} : Finset ℕ) ⊆ n.properDivisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Nat.mem_properDivisors]
    rcases hx with rfl | rfl
    · exact ⟨one_dvd _, by omega⟩
    · exact ⟨hdvd, hlt⟩
  have hne : (1 : ℕ) ≠ Nat.minFac n := hmp.one_lt.ne
  have h2 : ∑ d ∈ ({1, Nat.minFac n} : Finset ℕ), d ≤ ∑ d ∈ n.properDivisors, d :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair hne] at h2
  have h3 := hmp.two_le
  omega

theorem two_dvd_mul_mul_add_int (a b : ℤ) : (2 : ℤ) ∣ a * b * (a + b) := by
  rcases Int.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk
    exact ⟨k * b * (k + k + b), by ring⟩
  · rcases Int.even_or_odd b with ⟨m, hm⟩ | ⟨m, hm⟩
    · subst hm
      exact ⟨a * m * (a + (m + m)), by ring⟩
    · subst hk
      subst hm
      exact ⟨(2*k+1)*(2*m+1)*(k+m+1), by ring⟩

theorem prime_triple_ten_fourteen (p : ℕ) (h1 : Nat.Prime p) (h2 : Nat.Prime (p + 10)) (h3 : Nat.Prime (p + 14)) : p = 3 := by
  have h : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h with h | h | h
  · have hd : 3 ∣ p := by omega
    have := h1.eq_one_or_self_of_dvd 3 hd
    omega
  · have hd : 3 ∣ p + 14 := by omega
    have := h3.eq_one_or_self_of_dvd 3 hd
    omega
  · have hd : 3 ∣ p + 10 := by omega
    have := h2.eq_one_or_self_of_dvd 3 hd
    omega

theorem not_prime_euler_polynomial_forty : ¬ Nat.Prime (40 ^ 2 + 40 + 41) := by
  first
    | norm_num
    | (intro h
       have h2 : (41:ℕ) ∣ 40 ^ 2 + 40 + 41 := by norm_num
       have := (Nat.prime_dvd_prime_iff_eq (by norm_num) h).mp h2
       norm_num at this)

theorem not_prime_two_pow_twentythree_sub_one : ¬ Nat.Prime (2 ^ 23 - 1) := by
  intro h
  have h47 : 47 ∣ 2 ^ 23 - 1 := by norm_num
  have := h.eq_one_or_self_of_dvd 47 h47
  norm_num at this

theorem euler_one_sum_multiples_three_five : ∑ k ∈ (Finset.range 1000).filter (fun k => 3 ∣ k ∨ 5 ∣ k), k = 233168 := by
  first
    | decide +kernel
    | rfl
    | decide

theorem exists_nat_prime_sum_two_squares (p : ℕ) (hp : Nat.Prime p) (h : p % 4 = 1) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := by
  haveI : Fact p.Prime := ⟨hp⟩
  exact Nat.Prime.sq_add_sq (by omega)

theorem prime_dvd_mul_prime_cases (p q r : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r) (h : p ∣ q * r) : p = q ∨ p = r := by
  rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h1
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq).mp h1)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp hr).mp h1)

end NumberTheory
