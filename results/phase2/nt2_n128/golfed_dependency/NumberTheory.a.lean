import Mathlib

namespace NumberTheory

theorem dvd_cube_sub_self_of_dvd_six (n m : ℤ) (hm : m ∣ 6) : m ∣ n ^ 3 - n := by
  refine dvd_trans hm (Int.dvd_of_emod_eq_zero ?_)
  rcases (by omega : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5) with h | h | h | h | h | h <;>
    simp [h, pow_succ, Int.sub_emod, Int.mul_emod]

theorem six_dvd_cube_sub_self (n : ℤ) : 6 ∣ n ^ 3 - n := dvd_cube_sub_self_of_dvd_six n 6 dvd_rfl

theorem odd_sq_sub_one_dvd_eight (n : ℤ) (h : Odd n) : 8 ∣ n ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := h
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · exact ⟨m*(2*m+1), by ring⟩
  · exact ⟨(2*m+1)*(m+1), by ring⟩

theorem G {a b k : ℕ} (h : k ∣ a) : Nat.gcd (a + b) k ∣ b :=
  (Nat.dvd_add_right <| (Nat.gcd_dvd_right ..).trans h).1 <| Nat.gcd_dvd_left ..

theorem gcd_two_mul_add_one_self (n : ℕ) : Nat.gcd (2 * n + 1) n = 1 := Nat.dvd_one.1 <| G (dvd_mul_left n 2)

theorem prime_dvd_of_dvd_sq (p a : ℕ) (hp : Nat.Prime p) (h : p ∣ a ^ 2) : p ∣ a := hp.dvd_of_dvd_pow h

theorem prime_gt_three_mod_six (p : ℕ) (hp : Nat.Prime p) (h : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have a := hp.eq_one_or_self_of_dvd 2
  have b := hp.eq_one_or_self_of_dvd 3
  omega

theorem exists_nat_chinese_remainder (a b m n : ℕ) (h : Nat.Coprime m n) : ∃ x : ℕ, x ≡ a [MOD m] ∧ x ≡ b [MOD n] := ⟨_, (Nat.chineseRemainder h a b).2⟩

theorem two_dvd_mul_succ (n : ℕ) : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd

theorem six_dvd_three_consecutive_product (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  apply Nat.dvd_of_mod_eq_zero
  have : n % 6 < 6 := by omega
  interval_cases h : n % 6 <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem coprime_add_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a + b) (a * b) := Nat.Coprime.mul_right (by simpa using h.symm) (by simpa using h)

theorem int_gcd_add_sub_dvd_two (a b : ℤ) (h : IsCoprime a b) : ((Int.gcd (a + b) (a - b) : ℕ) : ℤ) ∣ 2 := by
  obtain ⟨u, v, huv⟩ := h
  rw [show (2:ℤ) = (u+v)*(a+b) + (u-v)*(a-b) by linear_combination (-2)*huv]
  exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left ..) _) (dvd_mul_of_dvd_right (Int.gcd_dvd_right ..) _)

theorem prime_of_two_pow_sub_one_prime (n : ℕ) (h : Nat.Prime (2 ^ n - 1)) : Nat.Prime n := (Nat.prime_of_pow_sub_one_prime (by rintro rfl; norm_num at h) h).2

theorem sq_add_sq_emod_four_ne_three (a b : ℤ) : (a ^ 2 + b ^ 2) % 4 ≠ 3 := by
  rw [pow_two, pow_two, Int.add_emod, Int.mul_emod a a, Int.mul_emod b b]
  rcases (by omega : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3) with h | h | h | h <;>
  rcases (by omega : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3) with g | g | g | g <;>
  rw [h, g] <;> norm_num

theorem no_sq_modEq_two_mod_three : ¬ ∃ x : ℤ, x ^ 2 ≡ 2 [ZMOD 3] := by
  rintro ⟨x, hx⟩
  rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with h | h | h <;>
    rw [Int.ModEq, pow_two, Int.mul_emod, h] at hx <;> omega

theorem dvd_of_eq_lin_comb {R : Type*} [CommSemiring R] {d x y z : R} (a b : R)
    (hx : d ∣ x) (hy : d ∣ y) (h : z = a * x + b * y) : d ∣ z := by
  rw [h]; exact (hx.mul_left a).add (hy.mul_left b)

theorem dvd_133_eleven_twelve (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih => exact dvd_of_eq_lin_comb 11 (12 ^ (2 * n + 1)) ih (dvd_refl 133) (by ring)

theorem twin_prime_six_dvd_succ (p : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime (p + 2)) (h : 3 < p) : 6 ∣ p + 1 := by
  have h2 : p % 2 ≠ 0 := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (Nat.dvd_of_mod_eq_zero hd)
    omega
  have h3 : p % 3 ≠ 0 := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero hd)
    omega
  have h3' : (p + 2) % 3 ≠ 0 := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 (Nat.dvd_of_mod_eq_zero hd)
    omega
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 6 ∧ p = 6 * k + r :=
    ⟨p / 6, p % 6, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod p 6).symm⟩
  interval_cases r <;> omega

theorem prime_triple_eq_three (p : ℕ) (h1 : Nat.Prime p) (h2 : Nat.Prime (p + 2)) (h3 : Nat.Prime (p + 4)) : p = 3 := by
  have := h1.two_le
  rcases (by omega : 3 ∣ p ∨ 3 ∣ p + 2 ∨ 3 ∣ p + 4) with h | h | h
  · have := h1.eq_one_or_self_of_dvd 3 h; omega
  · have := h2.eq_one_or_self_of_dvd 3 h; omega
  · have := h3.eq_one_or_self_of_dvd 3 h; omega

theorem exists_prime_gt_dvd_factorial_add_one (n : ℕ) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ∣ Nat.factorial n + 1 := by
  have hp : (n.factorial + 1).minFac.Prime := Nat.minFac_prime (by have := n.factorial_pos; omega)
  refine ⟨_, hp, ?_, Nat.minFac_dvd _⟩
  by_contra h
  exact hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right (Nat.dvd_factorial hp.pos (not_lt.mp h))).mp (Nat.minFac_dvd _)))

theorem lcm_eq_mul_of_coprime_nat (a b : ℕ) (h : Nat.Coprime a b) : Nat.lcm a b = a * b := h.lcm_eq_mul

theorem fermat_little_int_modEq (p : ℕ) (hp : Nat.Prime p) (a : ℤ) : a ^ p ≡ a [ZMOD (p : ℤ)] := by
  haveI := Fact.mk hp
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simp [ZMod.pow_card])

theorem pow_emod_eq_emod_pow_emod (n m : ℤ) (k : ℕ) : n ^ k % m = (n % m) ^ k % m :=
  ((Int.mod_modEq n m).pow k).symm

theorem three_dvd_sq_add_sq (a b : ℤ) (h : (3 : ℤ) ∣ a ^ 2 + b ^ 2) : (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b := by
  have h1 := Int.emod_eq_zero_of_dvd h
  rw [Int.add_emod, pow_emod_eq_emod_pow_emod a, pow_emod_eq_emod_pow_emod b] at h1
  rcases (by omega : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2) with ha | ha | ha <;> rcases (by omega : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2) with hb | hb | hb <;> simp [ha, hb] at h1 <;> omega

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

theorem gcd_self_add_mul_self_nat (a b k : ℕ) : Nat.gcd a (b + k * a) = Nat.gcd a b := by simp

theorem coprime_factorial_add_one_of_le (n k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ n) : Nat.Coprime (Nat.factorial n + 1) k := Nat.dvd_one.1 <| G (Nat.dvd_factorial h1 h2)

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

theorem lcm_self_succ_nat (n : ℕ) : Nat.lcm n (n + 1) = n * (n + 1) := Nat.Coprime.lcm_eq_mul (by
    first
      | exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
      | simp [Nat.Coprime]
      | exact (Nat.coprime_succ_self n).symm)

theorem int_eq_pm_sq_of_coprime_mul_eq_sq (a b c : ℤ) (h : IsCoprime a b) (heq : a * b = c ^ 2) : ∃ a0 : ℤ, a = a0 ^ 2 ∨ a = -a0 ^ 2 := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.1 h) heq

theorem pythagorean_three_dvd_mul (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : (3 : ℤ) ∣ a * b := by
  have := congrArg (Int.cast : ℤ → ZMod 3) h
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 ?_
  push_cast at *
  revert this
  generalize (a : ZMod 3) = x
  generalize (b : ZMod 3) = y
  generalize (c : ZMod 3) = z
  revert x y z
  decide

theorem not_prime_pow_four_add_sq_add_one (n : ℕ) (h : 2 ≤ n) : ¬ Nat.Prime (n ^ 4 + n ^ 2 + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show (m+2)^4 + (m+2)^2 + 1 = (m^2+3*m+3) * (m^2+5*m+7) by ring]
  exact Nat.not_prime_mul (by intro h; nlinarith) (by intro h; nlinarith)

theorem odd_pow_add_dvd_int (a b : ℤ) (n : ℕ) (h : Odd n) : a + b ∣ a ^ n + b ^ n := h.add_dvd_pow_add_pow a b

theorem exists_two_pow_of_pow_add_one_prime (a n : ℕ) (ha : 1 < a) (hn : n ≠ 0) (h : Nat.Prime (a ^ n + 1)) : ∃ m : ℕ, n = 2 ^ m := Nat.pow_of_pow_add_prime ha hn h

theorem nat_sq_emod_ten_cases (n : ℕ) : n ^ 2 % 10 = 0 ∨ n ^ 2 % 10 = 1 ∨ n ^ 2 % 10 = 4 ∨ n ^ 2 % 10 = 5 ∨ n ^ 2 % 10 = 6 ∨ n ^ 2 % 10 = 9 := by
  rw [Nat.pow_mod]
  have : n % 10 < 10 := by omega
  interval_cases n % 10 <;> simp

theorem coprime_add_mul_self_of_coprime (a b k : ℕ) (h : Nat.Coprime a b) : Nat.Coprime a (b + k * a) := by simpa using h

theorem prime_one_thousand_nine : Nat.Prime 1009 := by norm_num

theorem mersenne_eleven_not_prime : ¬ Nat.Prime (2 ^ 11 - 1) := by norm_num

theorem int_cube_emod_seven_cases (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  rw [pow_emod_eq_emod_pow_emod]
  have : 0 ≤ n % 7 := by omega
  have : n % 7 < 7 := by omega
  interval_cases n % 7 <;> simp

theorem int_sq_emod_five_cases (n : ℤ) : n ^ 2 % 5 = 0 ∨ n ^ 2 % 5 = 1 ∨ n ^ 2 % 5 = 4 := by
  rw [pow_emod_eq_emod_pow_emod]
  have : 0 ≤ n % 5 := by omega
  have : n % 5 < 5 := by omega
  interval_cases n % 5 <;> simp

theorem seven_dvd_three_pow_add_two_pow (n : ℕ) : 7 ∣ 3 ^ (2 * n + 1) + 2 ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih => exact dvd_of_eq_lin_comb 2 (3 ^ (2 * n + 1)) ih (dvd_refl 7) (by ring)

theorem nine_dvd_four_pow_sub_three_mul_sub_one (n : ℕ) : (9 : ℤ) ∣ 4 ^ n - 3 * n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨4 * k + n, by push_cast [pow_succ]; linarith⟩

theorem no_int_sq_eq_three_sq_add_two : ¬ ∃ x y : ℤ, x ^ 2 = 3 * y ^ 2 + 2 := by
  rintro ⟨x, y, h⟩
  have h6 := dvd_cube_sub_self_of_dvd_six x 6 dvd_rfl
  have h3 : x ^ 3 = 3 * (x * y ^ 2) + 2 * x := by
    rw [show x ^ 3 = x * x ^ 2 by ring, h]; ring
  obtain ⟨k, rfl⟩ : (3 : ℤ) ∣ x := by omega
  have : (3 * k) ^ 2 = 3 * (3 * k ^ 2) := by ring
  omega

theorem int_sum_two_cubes_emod_nine_ne_four (x y : ℤ) : (x ^ 3 + y ^ 3) % 9 ≠ 4 := by
  intro h
  have h2 := ZMod.intCast_mod (x^3+y^3) 9
  rw [show ((9:ℕ):ℤ) = 9 from rfl, h] at h2
  push_cast at h2
  exact (by decide : ∀ a b : ZMod 9, a^3 + b^3 ≠ 4) _ _ h2.symm

theorem exists_sq_add_sq_mul_sq_add_sq (a b c d : ℤ) : ∃ x y : ℤ, (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = x ^ 2 + y ^ 2 := ⟨a * c - b * d, a * d + b * c, by ring⟩

theorem nat_coprime_mul_eq_sq (a b c : ℕ) (h : Nat.Coprime a b) (heq : a * b = c ^ 2) : ∃ k : ℕ, a = k ^ 2 := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.2 h) heq

theorem exists_nat_three_five_sum (n : ℕ) (h : 8 ≤ n) : ∃ a b : ℕ, 3 * a + 5 * b = n := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨1, 1, rfl⟩
  | succ n hn ih =>
    obtain ⟨a, _ | b, hab⟩ := ih
    exacts [⟨a - 3, 2, by omega⟩, ⟨a + 2, b, by omega⟩]

theorem gcd_self_add_dvd_right_nat (n k : ℕ) : Nat.gcd n (n + k) ∣ k := by rw [Nat.gcd_comm]; exact G dvd_rfl

theorem coprime_mul_add_one_left_nat (a b : ℕ) : Nat.Coprime (a * b + 1) a := by simp

theorem prime_succ_prime_eq_two (p : ℕ) (hp : Nat.Prime p) (h : Nat.Prime (p + 1)) : p = 2 := by
  rcases hp.eq_two_or_odd with h2 | h1
  · exact h2
  rcases h.eq_two_or_odd with h3 | h4
  · obtain rfl : p = 1 := by omega
    exact absurd hp Nat.not_prime_one
  omega

theorem sum_divisors_prime_eq_succ (p : ℕ) (hp : Nat.Prime p) : ∑ d ∈ Nat.divisors p, d = p + 1 := hp.sum_divisors

theorem sum_divisors_two_pow_eq (n : ℕ) : ∑ d ∈ Nat.divisors (2 ^ n), d = 2 ^ (n + 1) - 1 := by
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ 2 (k+1)]; omega

theorem primeFactors_threeSixty : Nat.primeFactors 360 = {2, 3, 5} := by
  rw [show (360:ℕ) = 2^3*3^2*5 by norm_num, Nat.primeFactors_mul, Nat.primeFactors_mul,
    Nat.primeFactors_pow, Nat.primeFactors_pow, Nat.prime_two.primeFactors,
    Nat.prime_three.primeFactors, Nat.prime_five.primeFactors] <;> decide

theorem two_pow_sub_one_odd (n : ℕ) (h : 0 < n) : Odd (2 ^ n - 1) := Nat.Even.sub_odd Nat.one_le_two_pow (Nat.even_pow.2 ⟨even_two, h.ne'⟩) odd_one

theorem zmod_prime_exists_inverse (p : ℕ) [Fact (Nat.Prime p)] (a : ZMod p) (ha : a ≠ 0) : ∃ b : ZMod p, a * b = 1 := ⟨_, mul_inv_cancel₀ ha⟩

theorem prime_dvd_prime_pow_eq (p q k : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ∣ q ^ k) : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow h)

theorem lcm_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) : Nat.lcm p q = p * q := ((Nat.coprime_primes hp hq).2 hne).lcm_eq_mul

theorem totient_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) : Nat.totient (p * q) = (p - 1) * (q - 1) := by
  simp [Nat.totient_mul ((Nat.coprime_primes hp hq).2 hne), Nat.totient_prime, *]

theorem sum_divisors_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) : ∑ d ∈ Nat.divisors (p * q), d = (p + 1) * (q + 1) := by
  have h := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime ((Nat.coprime_primes hp hq).mpr hne)
  simp only [ArithmeticFunction.sigma_one_apply] at h
  rw [h, hp.sum_divisors, hq.sum_divisors]

theorem crt_unique_mod_105 (x : ℕ) (h3 : x % 3 = 2) (h5 : x % 5 = 3) (h7 : x % 7 = 2) : x % 105 = 23 := by
  omega

theorem int_gcd_add_self_left (a b : ℤ) : Int.gcd (a + b) b = Int.gcd a b := by
  apply Nat.dvd_antisymm
  · have h : ((Int.gcd (a+b) b : ℕ) : ℤ) ∣ b := Int.gcd_dvd_right ..
    exact Int.dvd_gcd (by simpa using dvd_sub (Int.gcd_dvd_left .. : ((Int.gcd (a+b) b : ℕ) : ℤ) ∣ a + b) h) h
  · exact Int.dvd_gcd (dvd_add (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..)) (Int.gcd_dvd_right ..)

theorem factorial_ten_mod_eleven : Nat.factorial 10 % 11 = 10 := rfl

theorem divisors_thirty : Nat.divisors 30 = {1, 2, 3, 5, 6, 10, 15, 30} := by
  first
  | decide
  | rfl

theorem nat_cast_pred_zmod_eq_neg_one (p : ℕ) (hp : 0 < p) : ((p - 1 : ℕ) : ZMod p) = -1 := by
  rw [Nat.cast_sub hp]
  simp

theorem minFac_ninety_one : Nat.minFac 91 = 7 := by norm_num

theorem two_dvd_choose_two_mul_add_two (n : ℕ) : 2 ∣ Nat.choose (2 * n + 2) (n + 1) := by
  rw [Nat.choose_succ_succ (2*n+1) n, Nat.choose_symm_half]
  exact ⟨_, (two_mul _).symm⟩

theorem prime_sq_mod_eight (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : p ^ 2 % 8 = 1 := by
  rw [Nat.pow_mod]
  obtain h | h | h | h : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
    have := hp.eq_two_or_odd
    omega
  all_goals simp [h]

theorem coprime_mul_succ_two_mul_add_one (n : ℕ) : Nat.Coprime (n * (n + 1)) (2 * n + 1) := Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (dvd_of_eq_lin_comb (-4) (2 * (n:ℤ) + 1)
    (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))
    (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) (by push_cast; ring)))

theorem six_dvd_cube_add_five_mul (n : ℤ) : (6 : ℤ) ∣ n ^ 3 + 5 * n := by
  have := dvd_cube_sub_self_of_dvd_six n 6 dvd_rfl
  omega

theorem not_prime_sq_sub_one (n : ℕ) (h : 3 ≤ n) : ¬ Nat.Prime (n ^ 2 - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [show (m+3)^2 - 1 = (m+2)*(m+4) from Nat.sub_eq_of_eq_add (by ring), Nat.prime_mul_iff]
  rintro (⟨_, h⟩ | ⟨_, h⟩) <;> omega

theorem prime_sq_sub_sq_eq_succ (a b : ℕ) (h : Nat.Prime (a ^ 2 - b ^ 2)) : a = b + 1 := by
  rw [Nat.sq_sub_sq] at h
  rcases Nat.prime_mul_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> have := h1.two_le <;> omega

theorem not_prime_four_pow_sub_one (n : ℕ) (h : 2 ≤ n) : ¬ Nat.Prime (4 ^ n - 1) := by
  intro hp
  have ha : 4 ≤ 2^n := by
    calc 4 = 2^2 := by norm_num
      _ ≤ 2^n := Nat.pow_le_pow_right (by norm_num) h
  obtain ⟨b, hb⟩ : ∃ b, 2^n = b+1 := ⟨2^n-1, by omega⟩
  have h6 : 4^n - 1 = b*(b+2) := by
    rw [show 4^n = 2^n*2^n by rw [← mul_pow]; norm_num, hb]
    exact Nat.sub_eq_of_eq_add (by ring)
  rw [h6] at hp
  rcases Nat.prime_mul_iff.mp hp with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

theorem gcd_three_mul_add_two_five_mul_add_three (n : ℕ) : Nat.gcd (3 * n + 2) (5 * n + 3) = 1 := Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (dvd_of_eq_lin_comb 5 (-3)
    (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))
    (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) (by push_cast; ring)))

theorem no_nat_five_seven_twentythree : ¬ ∃ a b : ℕ, 5 * a + 7 * b = 23 := by
  rintro ⟨a, b, h⟩
  omega

theorem int_sq_emod_seven_cases (n : ℤ) : n ^ 2 % 7 = 0 ∨ n ^ 2 % 7 = 1 ∨ n ^ 2 % 7 = 2 ∨ n ^ 2 % 7 = 4 := by
  rw [pow_two, Int.mul_emod]
  have : 0 ≤ n % 7 := by omega
  have : n % 7 < 7 := by omega
  interval_cases n % 7 <;> omega

theorem odd_int_sq_emod_sixteen (n : ℤ) (h : Odd n) : n ^ 2 % 16 = 1 ∨ n ^ 2 % 16 = 9 := by
  obtain ⟨k, rfl⟩ := h
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> ring_nf <;> omega

theorem six_dvd_mul_succ_two_mul_add_one (n : ℕ) : 6 ∣ n * (n + 1) * (2 * n + 1) := by
  apply Nat.dvd_of_mod_eq_zero
  have := Nat.mod_lt n (show 6 > 0 by norm_num)
  interval_cases h : n % 6 <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem five_dvd_fifth_power_sub_self (n : ℤ) : (5 : ℤ) ∣ n ^ 5 - n := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).1 (by
    push_cast
    generalize (n : ZMod 5) = x
    revert x
    decide)

theorem sum_properDivisors_prime_eq_one (p : ℕ) (hp : Nat.Prime p) : ∑ d ∈ Nat.properDivisors p, d = 1 := hp.sum_properDivisors

theorem sum_divisors_twentyeight : ∑ d ∈ Nat.divisors 28, d = 56 := by decide

theorem card_divisors_hundred : (Nat.divisors 100).card = 9 := by decide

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

theorem wilson_factorial_pred_pred_zmod (p : ℕ) [Fact (Nat.Prime p)] : ((Nat.factorial (p - 2) : ℕ) : ZMod p) = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 2 :=
    ⟨p - 2, by have := (Fact.out : Nat.Prime p).two_le; omega⟩
  have h := ZMod.wilsons_lemma (p := n + 2)
  have h3 : ((n + 2 : ℕ) : ZMod (n + 2)) = 0 := ZMod.natCast_self _
  simp only [Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega, Nat.factorial_succ] at h ⊢
  push_cast at h h3
  linear_combination (-1) * h + (n.factorial : ZMod (n + 2)) * h3

theorem sum_divisors_mul_of_coprime (m n : ℕ) (h : Nat.Coprime m n) : ∑ d ∈ Nat.divisors (m * n), d = (∑ d ∈ Nat.divisors m, d) * ∑ d ∈ Nat.divisors n, d := by
  simpa [ArithmeticFunction.sigma_apply] using (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h

theorem sum_totient_divisors_twelve : ∑ d ∈ Nat.divisors 12, Nat.totient d = 12 := Nat.sum_totient 12

theorem no_rat_sq_eq_prime (p : ℕ) (hp : Nat.Prime p) : ¬ ∃ q : ℚ, q ^ 2 = (p : ℚ) := by
  rintro ⟨q, hq⟩
  have h2 : (p : ℝ) = (q : ℝ) ^ 2 := by exact_mod_cast hq.symm
  exact hp.irrational_sqrt ⟨|q|, by simp [h2, Real.sqrt_sq_eq_abs, Rat.cast_abs]⟩

theorem lcm_12_18 : Nat.lcm 12 18 = 36 := rfl

theorem prime_7919 : Nat.Prime 7919 := by
  norm_num

theorem two_pow_2025_modEq_one_seven : 2 ^ 2025 ≡ 1 [MOD 7] := by
  have := (show 2 ^ 3 ≡ 1 [MOD 7] by decide).pow 675
  rwa [one_pow, ← pow_mul] at this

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
  have := dvd_cube_sub_self_of_dvd_six a 6 dvd_rfl
  have := dvd_cube_sub_self_of_dvd_six b 6 dvd_rfl
  have := dvd_cube_sub_self_of_dvd_six c 6 dvd_rfl
  omega

theorem not_prime_pow_of_two_le (a k : ℕ) (hk : 2 ≤ k) : ¬ Nat.Prime (a ^ k) := by first | exact Nat.not_prime_pow hk | exact fun h => absurd (Nat.Prime.eq_one_of_pow h) (by omega)

theorem prime_triple_ten_fourteen (p : ℕ) (h1 : Nat.Prime p) (h2 : Nat.Prime (p + 10)) (h3 : Nat.Prime (p + 14)) : p = 3 := by
  have := h1.eq_one_or_self_of_dvd 3
  have := h2.eq_one_or_self_of_dvd 3
  have := h3.eq_one_or_self_of_dvd 3
  omega

theorem eleven_dvd_ten_pow_odd_add_one (n : ℕ) : (11 : ℤ) ∣ 10 ^ (2 * n + 1) + 1 := by simpa using Odd.add_dvd_pow_add_pow (10:ℤ) 1 (odd_two_mul_add_one n)

theorem hundred_twenty_dvd_quintic_product (n : ℤ) : (120 : ℤ) ∣ n ^ 5 - 5 * n ^ 3 + 4 * n := by
  rw [Int.dvd_iff_emod_eq_zero]
  have : 0 ≤ n % 120 := by omega
  have : n % 120 < 120 := by omega
  interval_cases h : n % 120 <;> simp [pow_succ, Int.add_emod, Int.sub_emod, Int.mul_emod, h]

theorem sum_properDivisors_two_pow (n : ℕ) : ∑ d ∈ Nat.properDivisors (2 ^ n), d = 2 ^ n - 1 := by
  have h1 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := 2 ^ n)
  have h2 : ∑ x ∈ (2 ^ n).divisors, x = ∑ x ∈ Finset.range (n + 1), 2 ^ x :=
    Nat.sum_divisors_prime_pow (f := fun x => x) Nat.prime_two
  have key : ∀ m : ℕ, ∑ x ∈ Finset.range m, 2 ^ x = 2 ^ m - 1 := fun m => by
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; have := Nat.one_le_two_pow (n := k); omega
  have h3 := key (n + 1)
  rw [pow_succ] at h3
  have h5 := Nat.one_le_two_pow (n := n)
  omega

theorem totient_two_pow_succ (n : ℕ) : Nat.totient (2 ^ (n + 1)) = 2 ^ n := by simp [Nat.totient_prime_pow_succ Nat.prime_two]

theorem zmod_neg_one_ne_one_of_ne_two (p : ℕ) [Fact (Nat.Prime p)] (h : p ≠ 2) : (-1 : ZMod p) ≠ 1 := Ring.neg_one_ne_one_of_char_ne_two (by rwa [ZMod.ringChar_zmod_n])

theorem orderOf_neg_one_zmod (p : ℕ) [Fact (Nat.Prime p)] (h : p ≠ 2) : orderOf (-1 : ZMod p) = 2 := by simp [orderOf_neg_one, ZMod.ringChar_zmod_n, h]

theorem int_sum_three_cubes_emod_nine_ne_four_five (x y z : ℤ) : (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 4 ∧ (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 5 := by
  have h : ∀ a : ℤ, a^3 % 9 = 0 ∨ a^3 % 9 = 1 ∨ a^3 % 9 = 8 := by
    intro a
    rw [pow_emod_eq_emod_pow_emod]
    have : 0 ≤ a % 9 := by omega
    have : a % 9 < 9 := by omega
    interval_cases a % 9 <;> simp
  have := h x
  have := h y
  have := h z
  omega

theorem not_prime_euler_polynomial_forty : ¬ Nat.Prime (40 ^ 2 + 40 + 41) := by norm_num

theorem prime_two_pow_sixteen_add_one : Nat.Prime (2 ^ 16 + 1) := by
  norm_num

theorem not_prime_two_pow_twentythree_sub_one : ¬ Nat.Prime (2 ^ 23 - 1) := by norm_num

theorem card_one_to_hundred_dvd_two_or_three : ((Finset.Icc 1 100).filter (fun k => 2 ∣ k ∨ 3 ∣ k)).card = 67 := by rfl

theorem euler_one_sum_multiples_three_five : ∑ k ∈ (Finset.range 1000).filter (fun k => 3 ∣ k ∨ 5 ∣ k), k = 233168 := by
  decide +kernel

theorem exists_nat_prime_sum_two_squares (p : ℕ) (hp : Nat.Prime p) (h : p % 4 = 1) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := @Nat.Prime.sq_add_sq p ⟨hp⟩ (by omega)

theorem prime_dvd_mul_prime_cases (p q r : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r) (h : p ∣ q * r) : p = q ∨ p = r := (hp.dvd_mul.1 h).imp (Nat.prime_dvd_prime_iff_eq hp hq).1 (Nat.prime_dvd_prime_iff_eq hp hr).1

theorem two_pow_mul_six_modEq_one_nine (n : ℕ) : 2 ^ (6 * n) ≡ 1 [MOD 9] := by simpa [pow_mul] using (show (2:ℕ)^6 ≡ 1 [MOD 9] from rfl).pow n

end NumberTheory
