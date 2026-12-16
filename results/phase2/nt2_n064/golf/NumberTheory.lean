import Mathlib

namespace NumberTheory

theorem six_dvd_cube_sub_self (n : ℤ) : 6 ∣ n ^ 3 - n := by
  apply Int.dvd_of_emod_eq_zero
  rcases (by omega : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5) with h | h | h | h | h | h <;>
    simp [h, pow_succ, Int.sub_emod, Int.mul_emod]

theorem two_dvd_mul_succ (n : ℕ) : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd

theorem six_dvd_three_consecutive_product (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  apply Nat.dvd_of_mod_eq_zero
  have : n % 6 < 6 := by omega
  interval_cases h : n % 6 <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem int_gcd_add_sub_dvd_two (a b : ℤ) (h : IsCoprime a b) : ((Int.gcd (a + b) (a - b) : ℕ) : ℤ) ∣ 2 := by
  obtain ⟨u, v, huv⟩ := h
  rw [show (2:ℤ) = (u+v)*(a+b) + (u-v)*(a-b) by linear_combination (-2)*huv]
  exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left ..) _) (dvd_mul_of_dvd_right (Int.gcd_dvd_right ..) _)

theorem prime_of_two_pow_sub_one_prime (n : ℕ) (h : Nat.Prime (2 ^ n - 1)) : Nat.Prime n := (Nat.prime_of_pow_sub_one_prime (by rintro rfl; norm_num at h) h).2

theorem dvd_133_eleven_twelve (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨11*k + 12^(2*n+1), by linear_combination 11 * hk⟩

theorem prime_triple_eq_three (p : ℕ) (h1 : Nat.Prime p) (h2 : Nat.Prime (p + 2)) (h3 : Nat.Prime (p + 4)) : p = 3 := by
  have := h1.two_le
  rcases (by omega : 3 ∣ p ∨ 3 ∣ p + 2 ∨ 3 ∣ p + 4) with h | h | h
  · have := h1.eq_one_or_self_of_dvd 3 h; omega
  · have := h2.eq_one_or_self_of_dvd 3 h; omega
  · have := h3.eq_one_or_self_of_dvd 3 h; omega

theorem gcd_add_self_right_nat (a b : ℕ) : Nat.gcd (a + b) b = Nat.gcd a b := by simp

theorem prime_dvd_choose_self_of_pos_lt (p k : ℕ) (hp : Nat.Prime p) (h0 : 0 < k) (hk : k < p) : p ∣ Nat.choose p k := hp.dvd_choose_self (by omega) hk

theorem euler_theorem_modEq_nat (a n : ℕ) (h : Nat.Coprime a n) : a ^ Nat.totient n ≡ 1 [MOD n] := Nat.ModEq.pow_totient h

theorem prime_dvd_two_pow_sub_two (p : ℕ) (hp : Nat.Prime p) : (p : ℤ) ∣ 2 ^ p - 2 := by
  haveI := Fact.mk hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [ZMod.pow_card]

theorem card_divisors_prime_pow_eq (p k : ℕ) (hp : Nat.Prime p) : (Nat.divisors (p ^ k)).card = k + 1 := by
  simp [Nat.divisors_prime_pow hp]

theorem exists_prime_gt_modEq_one_nat (n k : ℕ) (hk : k ≠ 0) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≡ 1 [MOD k] := Nat.exists_prime_gt_modEq_one n hk

theorem card_divisors_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) : (Nat.divisors (p * q)).card = 4 := by rw [Nat.Coprime.card_divisors_mul ((Nat.coprime_primes hp hq).mpr hne), hp.divisors, hq.divisors, Finset.card_pair hp.one_lt.ne, Finset.card_pair hq.one_lt.ne]

theorem coprime_factorial_add_one_of_le (n k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ n) : Nat.Coprime (Nat.factorial n + 1) k := Nat.dvd_one.mp ((Nat.dvd_add_right ((Nat.gcd_dvd_right _ _).trans (Nat.dvd_factorial h1 h2))).mp (Nat.gcd_dvd_left _ _))

theorem wilson_factorial_zmod (p : ℕ) [Fact (Nat.Prime p)] : ((Nat.factorial (p - 1) : ℕ) : ZMod p) = -1 := ZMod.wilsons_lemma p

theorem linear_congruence_solvable_of_coprime (a n : ℕ) (h : Nat.Coprime a n) (b : ℕ) : ∃ x : ℕ, a * x ≡ b [MOD n] := ⟨a ^ (n.totient - 1) * b, by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp_all [Nat.ModEq]
  · rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.totient_pos.2 hn)]
    simpa using (Nat.ModEq.pow_totient h).mul_right b⟩

theorem exists_int_linear_combination_iff_gcd_dvd (a b c : ℤ) : (∃ x y : ℤ, a * x + b * y = c) ↔ (Int.gcd a b : ℤ) ∣ c := by
  constructor
  · rintro ⟨x, y, rfl⟩
    exact dvd_add ((Int.gcd_dvd_left ..).mul_right x) ((Int.gcd_dvd_right ..).mul_right y)
  · rintro ⟨k, rfl⟩
    exact ⟨Int.gcdA a b * k, Int.gcdB a b * k, by linear_combination (-k) * Int.gcd_eq_gcd_ab a b⟩

theorem int_eq_pm_sq_of_coprime_mul_eq_sq (a b c : ℤ) (h : IsCoprime a b) (heq : a * b = c ^ 2) : ∃ a0 : ℤ, a = a0 ^ 2 ∨ a = -a0 ^ 2 := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.1 h) heq

theorem not_prime_pow_four_add_sq_add_one (n : ℕ) (h : 2 ≤ n) : ¬ Nat.Prime (n ^ 4 + n ^ 2 + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show (m+2)^4 + (m+2)^2 + 1 = (m^2+3*m+3) * (m^2+5*m+7) by ring]
  exact Nat.not_prime_mul (by intro h; nlinarith) (by intro h; nlinarith)

theorem exists_two_pow_of_pow_add_one_prime (a n : ℕ) (ha : 1 < a) (hn : n ≠ 0) (h : Nat.Prime (a ^ n + 1)) : ∃ m : ℕ, n = 2 ^ m := Nat.pow_of_pow_add_prime ha hn h

theorem coprime_add_mul_self_of_coprime (a b k : ℕ) (h : Nat.Coprime a b) : Nat.Coprime a (b + k * a) := by simpa using h

theorem prime_one_thousand_nine : Nat.Prime 1009 := by norm_num

theorem int_cube_emod_seven_cases (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  have : 0 ≤ n % 7 := by omega
  have : n % 7 < 7 := by omega
  interval_cases h : n % 7 <;> simp [pow_succ, Int.mul_emod, h]

theorem int_sum_two_cubes_emod_nine_ne_four (x y : ℤ) : (x ^ 3 + y ^ 3) % 9 ≠ 4 := by
  intro h
  have h2 := ZMod.intCast_mod (x^3+y^3) 9
  rw [show ((9:ℕ):ℤ) = 9 from rfl, h] at h2
  push_cast at h2
  exact (by decide : ∀ a b : ZMod 9, a^3 + b^3 ≠ 4) _ _ h2.symm

theorem exists_nat_three_five_sum (n : ℕ) (h : 8 ≤ n) : ∃ a b : ℕ, 3 * a + 5 * b = n := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨1, 1, rfl⟩
  | succ n hn ih =>
    obtain ⟨a, _ | b, hab⟩ := ih
    exacts [⟨a - 3, 2, by omega⟩, ⟨a + 2, b, by omega⟩]

theorem gcd_self_add_dvd_right_nat (n k : ℕ) : Nat.gcd n (n + k) ∣ k := (Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _)

theorem coprime_mul_add_one_left_nat (a b : ℕ) : Nat.Coprime (a * b + 1) a := by simp

theorem prime_succ_prime_eq_two (p : ℕ) (hp : Nat.Prime p) (h : Nat.Prime (p + 1)) : p = 2 := by
  rcases hp.eq_two_or_odd with h2 | h1
  · exact h2
  rcases h.eq_two_or_odd with h3 | h4
  · obtain rfl : p = 1 := by omega
    exact absurd hp Nat.not_prime_one
  omega

theorem sum_divisors_two_pow_eq (n : ℕ) : ∑ d ∈ Nat.divisors (2 ^ n), d = 2 ^ (n + 1) - 1 := by
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ 2 (k+1)]; omega

theorem primeFactors_threeSixty : Nat.primeFactors 360 = {2, 3, 5} := by
  rw [show (360:ℕ) = 2^3*3^2*5 by norm_num, Nat.primeFactors_mul, Nat.primeFactors_mul,
    Nat.primeFactors_pow, Nat.primeFactors_pow, Nat.prime_two.primeFactors,
    Nat.prime_three.primeFactors, Nat.prime_five.primeFactors] <;> decide

theorem prime_dvd_prime_pow_eq (p q k : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ∣ q ^ k) : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow h)

theorem sum_divisors_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) : ∑ d ∈ Nat.divisors (p * q), d = (p + 1) * (q + 1) := by
  have h := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime ((Nat.coprime_primes hp hq).mpr hne)
  simp only [ArithmeticFunction.sigma_one_apply] at h
  rw [h, hp.sum_divisors, hq.sum_divisors]

theorem factorial_ten_mod_eleven : Nat.factorial 10 % 11 = 10 := rfl

theorem prime_sq_mod_eight (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : p ^ 2 % 8 = 1 := by
  rw [Nat.pow_mod]
  obtain h | h | h | h : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
    have := hp.eq_two_or_odd
    omega
  all_goals simp [h]

theorem prime_sq_sub_sq_eq_succ (a b : ℕ) (h : Nat.Prime (a ^ 2 - b ^ 2)) : a = b + 1 := by
  rw [Nat.sq_sub_sq] at h
  rcases Nat.prime_mul_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> have := h1.two_le <;> omega

theorem gcd_three_mul_add_two_five_mul_add_three (n : ℕ) : Nat.gcd (3 * n + 2) (5 * n + 3) = 1 := by
  have h := (Nat.gcd_dvd_left (3*n+2) (5*n+3)).mul_left 5
  rw [show 5 * (3 * n + 2) = 3 * (5 * n + 3) + 1 by ring] at h
  exact Nat.dvd_one.mp ((Nat.dvd_add_right ((Nat.gcd_dvd_right (3*n+2) (5*n+3)).mul_left 3)).mp h)

theorem six_dvd_mul_succ_two_mul_add_one (n : ℕ) : 6 ∣ n * (n + 1) * (2 * n + 1) := by
  apply Nat.dvd_of_mod_eq_zero
  have := Nat.mod_lt n (show 6 > 0 by norm_num)
  interval_cases h : n % 6 <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem five_dvd_fifth_power_sub_self (n : ℤ) : (5 : ℤ) ∣ n ^ 5 - n := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).1 (by
    push_cast
    generalize (n : ZMod 5) = x
    revert x
    decide)

theorem perfect_six : Nat.Perfect 6 := by
  show _ ∧ _
  exact ⟨by first | decide | rfl | simp [Nat.properDivisors], by decide⟩

theorem zmod_exists_sq_neg_one_iff (p : ℕ) [Fact (Nat.Prime p)] : (∃ x : ZMod p, x ^ 2 = -1) ↔ p % 4 ≠ 3 := by rw [← ZMod.exists_sq_eq_neg_one_iff, isSquare_iff_exists_sq]; exact exists_congr fun _ => eq_comm

theorem int_modEq_two_of_seven_mul_modEq_three (x : ℤ) (h : 7 * x ≡ 3 [ZMOD 11]) : x ≡ 2 [ZMOD 11] := by
  unfold Int.ModEq at *
  omega

theorem no_int_cube_modEq_three_mod_seven : ¬ ∃ x : ℤ, x ^ 3 ≡ 3 [ZMOD 7] := by
  rintro ⟨x, h⟩
  have := (ZMod.intCast_eq_intCast_iff _ _ 7).2 h
  push_cast at this
  generalize (x : ZMod 7) = y at this
  revert y
  decide

theorem zmod_pow_eq_pow_mod_pred (p : ℕ) [Fact (Nat.Prime p)] (x : ZMod p) (hx : x ≠ 0) (n : ℕ) : x ^ n = x ^ (n % (p - 1)) := by
  conv_lhs => rw [← Nat.div_add_mod n (p - 1), pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul]

theorem exists_prime_gt_lt_two_mul (n : ℕ) (h : 2 ≤ n) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p < 2 * n := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  refine ⟨p, hp, h1, h2.lt_of_ne ?_⟩
  rintro rfl
  simp [Nat.prime_mul_iff] at hp
  omega

theorem exists_nat_four_seven_sum (n : ℕ) (h : 18 ≤ n) : ∃ a b : ℕ, 4 * a + 7 * b = n := ⟨(n - 7 * (3 * n % 4)) / 4, 3 * n % 4, by omega⟩

theorem sum_totient_divisors_twelve : ∑ d ∈ Nat.divisors 12, Nat.totient d = 12 := Nat.sum_totient 12

theorem no_rat_sq_eq_prime (p : ℕ) (hp : Nat.Prime p) : ¬ ∃ q : ℚ, q ^ 2 = (p : ℚ) := by
  rintro ⟨q, hq⟩
  have h2 : (p : ℝ) = (q : ℝ) ^ 2 := by exact_mod_cast hq.symm
  exact hp.irrational_sqrt ⟨|q|, by simp [h2, Real.sqrt_sq_eq_abs, Rat.cast_abs]⟩

theorem lcm_12_18 : Nat.lcm 12 18 = 36 := rfl

theorem coprime_odd_two_pow (n k : ℕ) (h : Odd n) : Nat.Coprime n (2 ^ k) := by first | exact (Nat.coprime_two_right.2 h).pow_right k | exact (Nat.coprime_two_right_iff_odd.2 h).pow_right k

theorem prime_mod_ten_cases (p : ℕ) (hp : Nat.Prime p) : p = 2 ∨ p = 5 ∨ p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9 := by
  have := hp.eq_one_or_self_of_dvd 2
  have := hp.eq_one_or_self_of_dvd 5
  omega

theorem prime_of_sum_properDivisors_eq_one (n : ℕ) (h : ∑ d ∈ Nat.properDivisors n, d = 1) : Nat.Prime n := Nat.sum_properDivisors_eq_one_iff_prime.mp h

theorem two_dvd_mul_mul_add_int (a b : ℤ) : (2 : ℤ) ∣ a * b * (a + b) := by simp [← even_iff_two_dvd, Int.even_mul, Int.even_add] <;> tauto

theorem no_int_sq_eq_four_mul_add_three (k x : ℤ) : x ^ 2 ≠ 4 * k + 3 := by
  intro h
  rcases Int.even_or_odd' x with ⟨m, rfl | rfl⟩ <;> ring_nf at h <;> omega

theorem three_dvd_cube_sum_iff (a b c : ℤ) : (3 : ℤ) ∣ a ^ 3 + b ^ 3 + c ^ 3 ↔ (3 : ℤ) ∣ a + b + c := by
  have h : ∀ x : ℤ, (3:ℤ) ∣ x^3 - x := fun x => by
    rw [Int.dvd_iff_emod_eq_zero]
    rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with h|h|h <;> simp [pow_succ, Int.sub_emod, Int.mul_emod, h]
  have := h a
  have := h b
  have := h c
  omega

theorem prime_triple_ten_fourteen (p : ℕ) (h1 : Nat.Prime p) (h2 : Nat.Prime (p + 10)) (h3 : Nat.Prime (p + 14)) : p = 3 := by
  have := h1.eq_one_or_self_of_dvd 3
  have := h2.eq_one_or_self_of_dvd 3
  have := h3.eq_one_or_self_of_dvd 3
  omega

theorem hundred_twenty_dvd_quintic_product (n : ℤ) : (120 : ℤ) ∣ n ^ 5 - 5 * n ^ 3 + 4 * n := by
  rw [Int.dvd_iff_emod_eq_zero]
  have : 0 ≤ n % 120 := by omega
  have : n % 120 < 120 := by omega
  interval_cases h : n % 120 <;> simp [pow_succ, Int.add_emod, Int.sub_emod, Int.mul_emod, h]

theorem not_prime_euler_polynomial_forty : ¬ Nat.Prime (40 ^ 2 + 40 + 41) := by norm_num

theorem not_prime_two_pow_twentythree_sub_one : ¬ Nat.Prime (2 ^ 23 - 1) := by norm_num

theorem euler_one_sum_multiples_three_five : ∑ k ∈ (Finset.range 1000).filter (fun k => 3 ∣ k ∨ 5 ∣ k), k = 233168 := by
  decide +kernel

theorem exists_nat_prime_sum_two_squares (p : ℕ) (hp : Nat.Prime p) (h : p % 4 = 1) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := @Nat.Prime.sq_add_sq p ⟨hp⟩ (by omega)

theorem prime_dvd_mul_prime_cases (p q r : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r) (h : p ∣ q * r) : p = q ∨ p = r := (hp.dvd_mul.1 h).imp (Nat.prime_dvd_prime_iff_eq hp hq).1 (Nat.prime_dvd_prime_iff_eq hp hr).1

end NumberTheory
