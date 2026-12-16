import Mathlib

namespace NumberTheory

theorem prime_triple_eq_three (p : ℕ) (h1 : Nat.Prime p) (h2 : Nat.Prime (p + 2)) (h3 : Nat.Prime (p + 4)) : p = 3 := by
  have := h1.two_le
  have := h1.eq_one_or_self_of_dvd 3
  have := h2.eq_one_or_self_of_dvd 3
  have := h3.eq_one_or_self_of_dvd 3
  omega

theorem not_prime_cube_add_one (n : ℕ) (h : 2 ≤ n) : ¬ Nat.Prime (n ^ 3 + 1) := by
  intro hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rcases hp.eq_one_or_self_of_dvd _ (⟨m ^ 2 + 3 * m + 3, by ring⟩ : m + 3 ∣ _) with h | h <;>
    nlinarith [Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2)]

theorem prime_dvd_two_pow_sub_two (p : ℕ) (hp : Nat.Prime p) : (p : ℤ) ∣ 2 ^ p - 2 := by
  haveI := Fact.mk hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card, sub_self]

theorem zmod_exists_sq_neg_one_iff (p : ℕ) [Fact (Nat.Prime p)] : (∃ x : ZMod p, x ^ 2 = -1) ↔ p % 4 ≠ 3 := by
  rw [← ZMod.exists_sq_eq_neg_one_iff, isSquare_iff_exists_sq]
  exact exists_congr fun _ => eq_comm

theorem not_prime_two_pow_twentythree_sub_one : ¬ Nat.Prime (2 ^ 23 - 1) := by norm_num

theorem prime_dvd_choose_self_of_pos_lt (p k : ℕ) (hp : Nat.Prime p) (h0 : 0 < k) (hk : k < p) : p ∣ Nat.choose p k := hp.dvd_choose_self h0.ne' hk

theorem exists_int_linear_combination_iff_gcd_dvd (a b c : ℤ) : (∃ x y : ℤ, a * x + b * y = c) ↔ (Int.gcd a b : ℤ) ∣ c := by
  constructor
  · rintro ⟨x, y, rfl⟩
    exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left ..) x) (dvd_mul_of_dvd_left (Int.gcd_dvd_right ..) y)
  · rintro ⟨k, rfl⟩
    exact ⟨Int.gcdA a b * k, Int.gcdB a b * k, by rw [Int.gcd_eq_gcd_ab]; ring⟩

theorem prime_one_thousand_nine : Nat.Prime 1009 := by
  norm_num

theorem exists_nat_prime_sum_two_squares (p : ℕ) (hp : Nat.Prime p) (h : p % 4 = 1) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := @Nat.Prime.sq_add_sq _ ⟨hp⟩ (by omega)

theorem not_prime_euler_polynomial_forty : ¬ Nat.Prime (40 ^ 2 + 40 + 41) := by norm_num

theorem two_dvd_mul_mul_add_int (a b : ℤ) : (2 : ℤ) ∣ a * b * (a + b) := by
  simp [← even_iff_two_dvd, parity_simps] <;> tauto

theorem euler_theorem_modEq_nat (a n : ℕ) (h : Nat.Coprime a n) : a ^ Nat.totient n ≡ 1 [MOD n] := Nat.ModEq.pow_totient h

theorem exists_prime_gt_modEq_one_nat (n k : ℕ) (hk : k ≠ 0) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≡ 1 [MOD k] := Nat.exists_prime_gt_modEq_one n hk

theorem odd_sq_mod_twentyfour (n : ℤ) (h2 : ¬ (2 : ℤ) ∣ n) :
    n ^ 2 % 24 = 1 ∨ (n ^ 2 % 24 = 9 ∧ (3 : ℤ) ∣ n) := by
  obtain ⟨r, hr⟩ : ∃ r, n % 24 = r := ⟨_, rfl⟩
  rw [pow_two, Int.mul_emod, hr]
  have : 0 ≤ r := by omega
  have : r < 24 := by omega
  interval_cases r <;> omega

theorem prime_sq_mod_eight (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : p ^ 2 % 8 = 1 := by
  have := Nat.odd_iff.mp (hp.odd_of_ne_two h)
  have key := odd_sq_mod_twentyfour (p : ℤ) (by omega)
  rw [← Nat.cast_pow] at key
  omega

theorem no_rat_sq_eq_prime (p : ℕ) (hp : Nat.Prime p) : ¬ ∃ q : ℚ, q ^ 2 = (p : ℚ) := by
  rintro ⟨q, hq⟩
  exact hp.irrational_sqrt ⟨|q|, by
    rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
    congr 1
    exact_mod_cast hq⟩

theorem exists_nat_four_seven_sum (n : ℕ) (h : 18 ≤ n) : ∃ a b : ℕ, 4 * a + 7 * b = n := ⟨(n - 7 * (3 * n % 4)) / 4, 3 * n % 4, by omega⟩

theorem int_twentyfour_dvd_sq_sub_one_of_coprime_six (n : ℤ) (h2 : ¬ (2 : ℤ) ∣ n) (h3 : ¬ (3 : ℤ) ∣ n) : (24 : ℤ) ∣ n ^ 2 - 1 := by
  have := odd_sq_mod_twentyfour n h2
  omega

theorem prime_dvd_mul_prime_cases (p q r : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r) (h : p ∣ q * r) : p = q ∨ p = r := (hp.dvd_mul.1 h).imp (Nat.prime_dvd_prime_iff_eq hp hq).1 (Nat.prime_dvd_prime_iff_eq hp hr).1

theorem six_dvd_mul_succ_two_mul_add_one (n : ℕ) : 6 ∣ n * (n + 1) * (2 * n + 1) := by
  apply Nat.dvd_of_mod_eq_zero
  have := n.mod_lt (by decide : 6 > 0)
  interval_cases hr : n % 6 <;> simp [Nat.mul_mod, Nat.add_mod, hr]

theorem prime_of_two_pow_sub_one_prime (n : ℕ) (h : Nat.Prime (2 ^ n - 1)) : Nat.Prime n := (Nat.prime_of_pow_sub_one_prime (by rintro rfl; norm_num at h) h).2

theorem primeFactors_threeSixty : Nat.primeFactors 360 = {2, 3, 5} := by
  rw [show (360:ℕ) = 2^3 * 3^2 * 5 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three,
    Nat.Prime.primeFactors (by norm_num : Nat.Prime 5)]
  first
  | decide
  | rfl
  | simp

theorem coprime_mul_add_one_left_nat (a b : ℕ) : Nat.Coprime (a * b + 1) a := by simp

theorem factorial_ten_mod_eleven : Nat.factorial 10 % 11 = 10 := by rfl

theorem dvd_133_eleven_twelve (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 11 ^ (n+1+2) + 12^(2*(n+1)+1) = 11*(11^(n+2)+12^(2*n+1)) + 133*12^(2*n+1) by ring]
    exact (ih.mul_left 11).add (dvd_mul_right _ _)

theorem prime_triple_ten_fourteen (p : ℕ) (h1 : Nat.Prime p) (h2 : Nat.Prime (p + 10)) (h3 : Nat.Prime (p + 14)) : p = 3 := by
  have := h1.eq_one_or_self_of_dvd 3
  have := h2.eq_one_or_self_of_dvd 3
  have := h3.eq_one_or_self_of_dvd 3
  omega

theorem zmod_pow_eq_pow_mod_pred (p : ℕ) [Fact (Nat.Prime p)] (x : ZMod p) (hx : x ≠ 0) (n : ℕ) : x ^ n = x ^ (n % (p - 1)) := pow_eq_pow_mod n (ZMod.pow_card_sub_one_eq_one hx)

theorem perfect_six : Nat.Perfect 6 := ⟨by decide, by decide⟩

theorem card_divisors_prime_pow_eq (p k : ℕ) (hp : Nat.Prime p) : (Nat.divisors (p ^ k)).card = k + 1 := by
  simp [Nat.divisors_prime_pow hp]

theorem gcd_self_add_dvd_right_nat (n k : ℕ) : Nat.gcd n (n + k) ∣ k := (Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _)

theorem prime_of_sum_properDivisors_eq_one (n : ℕ) (h : ∑ d ∈ Nat.properDivisors n, d = 1) : Nat.Prime n := Nat.sum_properDivisors_eq_one_iff_prime.mp h

theorem euler_one_sum_multiples_three_five : ∑ k ∈ (Finset.range 1000).filter (fun k => 3 ∣ k ∨ 5 ∣ k), k = 233168 := by
  decide +kernel

end NumberTheory
