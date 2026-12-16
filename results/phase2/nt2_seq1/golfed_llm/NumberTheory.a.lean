import Mathlib

namespace NumberTheory

theorem six_dvd_mul_succ_two_mul_add_one (n : ℕ) : 6 ∣ n * (n + 1) * (2 * n + 1) := by
  apply Nat.dvd_of_mod_eq_zero
  have : n % 6 < 6 := by omega
  interval_cases h : n % 6 <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem prime_of_sum_properDivisors_eq_one (n : ℕ) (h : ∑ d ∈ Nat.properDivisors n, d = 1) : Nat.Prime n := Nat.sum_properDivisors_eq_one_iff_prime.1 h

theorem euler_one_sum_multiples_three_five : ∑ k ∈ (Finset.range 1000).filter (fun k => 3 ∣ k ∨ 5 ∣ k), k = 233168 := by
  decide +kernel

theorem prime_one_thousand_nine : Nat.Prime 1009 := by
  norm_num

theorem zmod_pow_eq_pow_mod_pred (p : ℕ) [Fact (Nat.Prime p)] (x : ZMod p) (hx : x ≠ 0) (n : ℕ) : x ^ n = x ^ (n % (p - 1)) := by
  conv_lhs => rw [← Nat.div_add_mod n (p - 1), pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul]

theorem prime_of_two_pow_sub_one_prime (n : ℕ) (h : Nat.Prime (2 ^ n - 1)) : Nat.Prime n := (Nat.prime_of_pow_sub_one_prime (by rintro rfl; norm_num at h) h).2

theorem not_prime_euler_polynomial_forty : ¬ Nat.Prime (40 ^ 2 + 40 + 41) := by
  norm_num

theorem gcd_dvd_of_lin {m n k : ℕ} (p q : ℕ) (h : p * m = q * n + k) : Nat.gcd m n ∣ k :=
  (Nat.dvd_add_right ((Nat.gcd_dvd_right _ _).mul_left q)).mp (by rw [← h]; exact (Nat.gcd_dvd_left _ _).mul_left p)

theorem coprime_mul_add_one_left_nat (a b : ℕ) : Nat.Coprime (a * b + 1) a := Nat.dvd_one.mp (gcd_dvd_of_lin 1 b (by ring))

theorem factorial_ten_mod_eleven : Nat.factorial 10 % 11 = 10 := rfl

theorem exists_nat_prime_sum_two_squares (p : ℕ) (hp : Nat.Prime p) (h : p % 4 = 1) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := @Nat.Prime.sq_add_sq _ ⟨hp⟩ (by omega)

theorem card_divisors_prime_pow_eq (p k : ℕ) (hp : Nat.Prime p) : (Nat.divisors (p ^ k)).card = k + 1 := by
  simp [Nat.divisors_prime_pow hp]

theorem exists_nat_four_seven_sum (n : ℕ) (h : 18 ≤ n) : ∃ a b : ℕ, 4 * a + 7 * b = n := ⟨(n - 7 * (3 * n % 4)) / 4, 3 * n % 4, by omega⟩

theorem int_twentyfour_dvd_sq_sub_one_of_coprime_six (n : ℤ) (h2 : ¬ (2 : ℤ) ∣ n) (h3 : ¬ (3 : ℤ) ∣ n) : (24 : ℤ) ∣ n ^ 2 - 1 := by
  rw [Int.dvd_iff_emod_eq_zero, pow_two, Int.sub_emod, Int.mul_emod]
  have : 0 ≤ n % 24 := by omega
  have : n % 24 < 24 := by omega
  interval_cases h : n % 24 <;> omega

theorem two_dvd_mul_mul_add_int (a b : ℤ) : (2 : ℤ) ∣ a * b * (a + b) := by
  rw [← even_iff_two_dvd]
  simp only [Int.even_mul, Int.even_add]
  tauto

theorem no_rat_sq_eq_prime (p : ℕ) (hp : Nat.Prime p) : ¬ ∃ q : ℚ, q ^ 2 = (p : ℚ) := by
  rintro ⟨q, hq⟩
  have h : ((q:ℝ))^2 = p := by exact_mod_cast hq
  exact hp.irrational_sqrt ⟨|q|, by rw [Rat.cast_abs, ← h, Real.sqrt_sq_eq_abs]⟩

theorem prime_triple_eq_three (p : ℕ) (h1 : Nat.Prime p) (h2 : Nat.Prime (p + 2)) (h3 : Nat.Prime (p + 4)) : p = 3 := by
  have := h1.eq_one_or_self_of_dvd 3
  have := h2.eq_one_or_self_of_dvd 3
  have := h3.eq_one_or_self_of_dvd 3
  have := h1.two_le
  omega

theorem euler_theorem_modEq_nat (a n : ℕ) (h : Nat.Coprime a n) : a ^ Nat.totient n ≡ 1 [MOD n] := Nat.ModEq.pow_totient h

theorem prime_dvd_two_pow_sub_two (p : ℕ) (hp : Nat.Prime p) : (p : ℤ) ∣ 2 ^ p - 2 := by
  haveI := Fact.mk hp
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by simp [ZMod.pow_card])

theorem primeFactors_threeSixty : Nat.primeFactors 360 = {2, 3, 5} := by
  rw [show (360:ℕ) = 2^3*3^2*5 by norm_num, Nat.primeFactors_mul, Nat.primeFactors_mul,
    Nat.primeFactors_prime_pow, Nat.primeFactors_prime_pow, Nat.prime_five.primeFactors]
  all_goals first | decide | norm_num

theorem prime_dvd_choose_self_of_pos_lt (p k : ℕ) (hp : Nat.Prime p) (h0 : 0 < k) (hk : k < p) : p ∣ Nat.choose p k := hp.dvd_choose_self h0.ne' hk

theorem dvd_133_eleven_twelve (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 11 ^ (n + 1 + 2) + 12 ^ (2 * (n + 1) + 1) = 11 * 11 ^ (n + 2) + 144 * 12 ^ (2 * n + 1) by ring]
    omega

theorem exists_prime_gt_modEq_one_nat (n k : ℕ) (hk : k ≠ 0) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≡ 1 [MOD k] := Nat.exists_prime_gt_modEq_one n hk

theorem prime_triple_ten_fourteen (p : ℕ) (h1 : Nat.Prime p) (h2 : Nat.Prime (p + 10)) (h3 : Nat.Prime (p + 14)) : p = 3 := by
  have := h1.eq_one_or_self_of_dvd 3
  have := h2.eq_one_or_self_of_dvd 3
  have := h3.eq_one_or_self_of_dvd 3
  omega

theorem gcd_three_mul_add_two_five_mul_add_three (n : ℕ) : Nat.gcd (3 * n + 2) (5 * n + 3) = 1 := Nat.dvd_one.mp (gcd_dvd_of_lin 5 3 (by ring))

theorem not_prime_cube_add_one (n : ℕ) (h : 2 ≤ n) : ¬ Nat.Prime (n ^ 3 + 1) := by
  intro hp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rcases hp.eq_one_or_self_of_dvd (m + 3) ⟨m ^ 2 + 3 * m + 3, by ring⟩ with h' | h' <;>
    nlinarith [sq_nonneg m, Nat.zero_le (m ^ 3)]

theorem perfect_six : Nat.Perfect 6 := ⟨by first | decide | rfl | simp [Nat.properDivisors], by norm_num⟩

theorem prime_dvd_mul_prime_cases (p q r : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r) (h : p ∣ q * r) : p = q ∨ p = r := (hp.dvd_mul.1 h).imp (Nat.prime_dvd_prime_iff_eq hp hq).1 (Nat.prime_dvd_prime_iff_eq hp hr).1

theorem prime_sq_mod_eight (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : p ^ 2 % 8 = 1 := by
  have ho : p % 2 = 1 := by
    by_contra hc
    rcases hp.eq_one_or_self_of_dvd 2 (by omega) with h' | h' <;> omega
  have : p % 8 < 8 := Nat.mod_lt _ (by norm_num)
  rw [Nat.pow_mod]
  interval_cases hr : p % 8 <;> first | omega | simp_all

theorem not_prime_two_pow_twentythree_sub_one : ¬ Nat.Prime (2 ^ 23 - 1) := by norm_num

theorem gcd_self_add_dvd_right_nat (n k : ℕ) : Nat.gcd n (n + k) ∣ k := by rw [Nat.gcd_comm]; exact gcd_dvd_of_lin 1 1 (by ring)

theorem zmod_exists_sq_neg_one_iff (p : ℕ) [Fact (Nat.Prime p)] : (∃ x : ZMod p, x ^ 2 = -1) ↔ p % 4 ≠ 3 := by rw [← ZMod.exists_sq_eq_neg_one_iff, isSquare_iff_exists_sq]; exact exists_congr fun _ => eq_comm

end NumberTheory
