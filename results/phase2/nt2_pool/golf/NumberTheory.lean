import Mathlib

namespace NumberTheory

theorem six_dvd_cube_sub_self (n : ℤ) : 6 ∣ n ^ 3 - n := by
  apply Int.dvd_of_emod_eq_zero
  rcases (by omega : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5) with h | h | h | h | h | h <;>
    simp [h, pow_succ, Int.sub_emod, Int.mul_emod]

theorem thirty_dvd_fifth_power_sub_self (n : ℤ) : 30 ∣ n ^ 5 - n := by
  rw [Int.dvd_iff_emod_eq_zero]
  have h1 : 0 ≤ n % 30 := by omega
  have h2 : n % 30 < 30 := by omega
  interval_cases h : n % 30 <;> simp [pow_succ, Int.sub_emod, Int.mul_emod, h]

theorem sq_emod_four_zero_or_one (n : ℤ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]

theorem odd_sq_sub_one_dvd_eight (n : ℤ) (h : Odd n) : 8 ∣ n ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := h
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · exact ⟨m*(2*m+1), by ring⟩
  · exact ⟨(2*m+1)*(m+1), by ring⟩

theorem coprime_self_succ (n : ℕ) : Nat.Coprime n (n + 1) := by simp

theorem gcd_two_mul_add_one_self (n : ℕ) : Nat.gcd (2 * n + 1) n = 1 := Nat.dvd_one.mp ((Nat.dvd_add_right ((Nat.gcd_dvd_right _ _).mul_left 2)).mp (Nat.gcd_dvd_left _ _))

theorem prime_dvd_of_dvd_sq (p a : ℕ) (hp : Nat.Prime p) (h : p ∣ a ^ 2) : p ∣ a := hp.dvd_of_dvd_pow h

theorem prime_ne_two_odd (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h

theorem prime_gt_three_mod_six (p : ℕ) (hp : Nat.Prime p) (h : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have a := hp.eq_one_or_self_of_dvd 2
  have b := hp.eq_one_or_self_of_dvd 3
  omega

theorem exists_nat_chinese_remainder (a b m n : ℕ) (h : Nat.Coprime m n) : ∃ x : ℕ, x ≡ a [MOD m] ∧ x ≡ b [MOD n] := ⟨_, (Nat.chineseRemainder h a b).2⟩

theorem exists_inverse_mod_of_coprime (a n : ℕ) (h : Nat.Coprime a n) : ∃ x : ℕ, a * x ≡ 1 [MOD n] := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨1, by simp_all [Nat.ModEq]⟩
  · haveI := NeZero.of_pos hn
    exact ⟨(a⁻¹ : ZMod n).val, (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa using ZMod.coe_mul_inv_eq_one a h)⟩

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

theorem not_prime_pow_four_add_four (n : ℕ) (h : 1 < n) : ¬ Nat.Prime (n ^ 4 + 4) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [show (k + 1) ^ 4 + 4 = (k ^ 2 + 4 * k + 5) * (k ^ 2 + 1) by ring]
  exact Nat.not_prime_mul (by intro; nlinarith) (by intro; nlinarith)

theorem sum_properDivisors_28 : ∑ i ∈ Nat.properDivisors 28, i = 28 := by decide

theorem card_divisors_12 : (Nat.divisors 12).card = 6 := rfl

theorem sq_add_sq_emod_four_ne_three (a b : ℤ) : (a ^ 2 + b ^ 2) % 4 ≠ 3 := by
  rw [pow_two, pow_two, Int.add_emod, Int.mul_emod a a, Int.mul_emod b b]
  rcases (by omega : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3) with h | h | h | h <;>
  rcases (by omega : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3) with g | g | g | g <;>
  rw [h, g] <;> norm_num

theorem no_sq_modEq_two_mod_three : ¬ ∃ x : ℤ, x ^ 2 ≡ 2 [ZMOD 3] := by
  rintro ⟨x, hx⟩
  rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with h | h | h <;>
    rw [Int.ModEq, pow_two, Int.mul_emod, h] at hx <;> omega

theorem seven_dvd_sq_add_sq (x y : ℤ) (h : (7 : ℤ) ∣ x ^ 2 + y ^ 2) : (7 : ℤ) ∣ x ∧ (7 : ℤ) ∣ y := by
  have h1 : (x^2+y^2) % 7 = 0 := Int.emod_eq_zero_of_dvd h
  rw [Int.add_emod, pow_two, pow_two, Int.mul_emod x x, Int.mul_emod y y] at h1
  have hx : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
  have hy : y % 7 = 0 ∨ y % 7 = 1 ∨ y % 7 = 2 ∨ y % 7 = 3 ∨ y % 7 = 4 ∨ y % 7 = 5 ∨ y % 7 = 6 := by omega
  rcases hx with hx | hx | hx | hx | hx | hx | hx <;>
  rcases hy with hy | hy | hy | hy | hy | hy | hy <;>
  rw [hx, hy] at h1 <;> omega

theorem three_pow_mod_four (n : ℕ) : 3 ^ n % 4 = 1 ∨ 3 ^ n % 4 = 3 := by
  induction n with
  | zero => norm_num
  | succ k ih => rcases ih with h | h <;> simp [pow_succ, Nat.mul_mod, h]

theorem seven_dvd_eight_pow_sub_one (n : ℕ) : (7 : ℤ) ∣ 8 ^ n - 1 := by simpa using sub_dvd_pow_sub_pow (8:ℤ) 1 n

theorem dvd_133_eleven_twelve (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨11*k + 12^(2*n+1), by linear_combination 11 * hk⟩

theorem exists_bezout_int_gcd (a b : ℤ) : ∃ x y : ℤ, a * x + b * y = (Int.gcd a b : ℤ) := ⟨_, _, (Int.gcd_eq_gcd_ab a b).symm⟩

theorem coprime_exists_bezout_one (a b : ℕ) (h : Nat.Coprime a b) : ∃ x y : ℤ, (a : ℤ) * x + (b : ℤ) * y = 1 := ⟨_, _, (Nat.gcd_eq_gcd_ab a b).symm.trans (by simp [h.gcd_eq_one])⟩

theorem gcd_dvd_lcm_nat (a b : ℕ) : Nat.gcd a b ∣ Nat.lcm a b := (a.gcd_dvd_left b).trans (a.dvd_lcm_left b)

theorem coprime_mul_dvd_of_dvd_of_dvd_nat (a b c : ℕ) (h : Nat.Coprime a b) (ha : a ∣ c) (hb : b ∣ c) : a * b ∣ c := h.mul_dvd_of_dvd_of_dvd ha hb

theorem freshman_dream_modEq_prime (p : ℕ) (hp : Nat.Prime p) (a b : ℕ) : (a + b) ^ p ≡ a ^ p + b ^ p [MOD p] := by
  have := Fact.mk hp
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact add_pow_char ..

theorem prime_dvd_prime_eq (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ∣ q) : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp h

theorem prime_sq_mod_24 (p : ℕ) (hp : Nat.Prime p) (h : 5 ≤ p) : p ^ 2 % 24 = 1 := by
  have h2 := hp.eq_one_or_self_of_dvd 2
  have h3 := hp.eq_one_or_self_of_dvd 3
  rw [Nat.pow_mod]
  have hlt : p % 24 < 24 := Nat.mod_lt _ (by norm_num)
  interval_cases hx : p % 24 <;> first | omega | norm_num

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

theorem odd_dvd_sum_range (n : ℕ) (h : Odd n) : n ∣ ∑ i ∈ Finset.range n, i := by
  rw [Finset.sum_range_id, Nat.mul_div_assoc _ (Nat.Odd.sub_odd h odd_one).two_dvd]
  exact dvd_mul_right _ _

theorem sq_modEq_prime_cases (p : ℕ) (hp : Nat.Prime p) (a b : ℤ) (h : a ^ 2 ≡ b ^ 2 [ZMOD (p : ℤ)]) : a ≡ b [ZMOD (p : ℤ)] ∨ a ≡ -b [ZMOD (p : ℤ)] := by
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd (show (p:ℤ) ∣ (b - a) * (b + a) from (Int.modEq_iff_dvd.mp h).trans (Dvd.intro 1 (by ring))) with h3 | h3
  · exact .inl (Int.modEq_iff_dvd.mpr h3)
  · exact .inr (Int.modEq_iff_dvd.mpr (h3.trans (Dvd.intro (-1) (by ring))))

theorem zmod_sq_eq_one_cases (p : ℕ) [Fact (Nat.Prime p)] (x : ZMod p) (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := mul_self_eq_one_iff.mp (by rw [← sq]; exact h)

theorem exists_prime_gt_dvd_factorial_add_one (n : ℕ) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ∣ Nat.factorial n + 1 := by
  have hp : (n.factorial + 1).minFac.Prime := Nat.minFac_prime (by have := n.factorial_pos; omega)
  refine ⟨_, hp, ?_, Nat.minFac_dvd _⟩
  by_contra h
  exact hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right (Nat.dvd_factorial hp.pos (not_lt.mp h))).mp (Nat.minFac_dvd _)))

theorem factorial_add_not_prime (n k : ℕ) (h2 : 2 ≤ k) (hk : k ≤ n + 1) : ¬ Nat.Prime (Nat.factorial (n + 1) + k) := Nat.not_prime_of_dvd_of_lt (dvd_add (Nat.dvd_factorial (by omega) hk) dvd_rfl) h2 (lt_add_of_pos_left _ (Nat.factorial_pos _))

theorem gcd_mul_of_coprime_nat (k m n : ℕ) (h : Nat.Coprime m n) : Nat.gcd k (m * n) = Nat.gcd k m * Nat.gcd k n := h.gcd_mul k

theorem lcm_eq_mul_of_coprime_nat (a b : ℕ) (h : Nat.Coprime a b) : Nat.lcm a b = a * b := h.lcm_eq_mul

theorem gcd_mul_right_cancel_nat (a b c : ℕ) : Nat.gcd (a * c) (b * c) = Nat.gcd a b * c := Nat.gcd_mul_right a c b

theorem fermat_little_int_modEq (p : ℕ) (hp : Nat.Prime p) (a : ℤ) : a ^ p ≡ a [ZMOD (p : ℤ)] := by
  haveI := Fact.mk hp
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simp [ZMod.pow_card])

theorem nine_dvd_three_consecutive_cubes (n : ℤ) : 9 ∣ n ^ 3 + (n + 1) ^ 3 + (n + 2) ^ 3 := by
  apply Int.dvd_of_emod_eq_zero
  have : 0 ≤ n % 9 := by omega
  have : n % 9 < 9 := by omega
  interval_cases h : n % 9 <;>
    simp [pow_succ, Int.add_emod, Int.mul_emod, h]

theorem twentyfour_dvd_four_consecutive_product (n : ℕ) : 24 ∣ n * (n + 1) * (n + 2) * (n + 3) := by
  apply Nat.dvd_of_mod_eq_zero
  have h : n % 24 < 24 := Nat.mod_lt _ (by norm_num)
  interval_cases e : n % 24 <;> simp [Nat.mul_mod, Nat.add_mod, e]

theorem gcd_self_add_two_dvd_two (a : ℕ) : Nat.gcd a (a + 2) ∣ 2 := (Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _)

theorem gcd_eq_of_modEq_nat (a b n : ℕ) (h : a ≡ b [MOD n]) : Nat.gcd a n = Nat.gcd b n := h.gcd_eq

theorem prime_dvd_not_dvd_succ (p n : ℕ) (hp : Nat.Prime p) (h : p ∣ n) : ¬ p ∣ n + 1 := fun h2 => hp.not_dvd_one ((Nat.dvd_add_right h).mp h2)

theorem three_dvd_sq_add_sq (a b : ℤ) (h : (3 : ℤ) ∣ a ^ 2 + b ^ 2) : (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b := by
  have h1 := Int.emod_eq_zero_of_dvd h
  rw [Int.add_emod, pow_two, pow_two, Int.mul_emod a a, Int.mul_emod b b] at h1
  rcases (by omega : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2) with ha | ha | ha <;> rcases (by omega : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2) with hb | hb | hb <;> simp [ha, hb] at h1 <;> omega

theorem gcd_add_self_right_nat (a b : ℕ) : Nat.gcd (a + b) b = Nat.gcd a b := by simp

theorem gcd_two_pow_sub_one (m n : ℕ) : Nat.gcd (2 ^ m - 1) (2 ^ n - 1) = 2 ^ (Nat.gcd m n) - 1 := by rw [Nat.pow_sub_one_gcd_pow_sub_one]

theorem coprime_fib_succ (n : ℕ) : Nat.Coprime (Nat.fib n) (Nat.fib (n + 1)) := Nat.fib_coprime_fib_succ n

theorem int_sq_emod_three (n : ℤ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  rw [pow_two, Int.mul_emod]
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;> simp [h]

theorem odd_int_sq_emod_eight (n : ℤ) (h : Odd n) : n ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := h
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩ <;> ring_nf <;> omega

theorem sq_sub_sq_emod_four_ne_two (x y : ℤ) : (x ^ 2 - y ^ 2) % 4 ≠ 2 := by
  have key : ∀ z : ℤ, z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := by
    intro z
    rw [pow_two, Int.mul_emod]
    rcases (by omega : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3) with h | h | h | h <;> rw [h] <;> norm_num
  have := key x
  have := key y
  omega

theorem coprime_pow_pow_of_coprime_nat (a b m n : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a ^ m) (b ^ n) := h.pow m n

theorem prime_dvd_choose_self_of_pos_lt (p k : ℕ) (hp : Nat.Prime p) (h0 : 0 < k) (hk : k < p) : p ∣ Nat.choose p k := hp.dvd_choose_self (by omega) hk

theorem totient_prime_sq (p : ℕ) (hp : Nat.Prime p) : Nat.totient (p ^ 2) = p * (p - 1) := by simp [Nat.totient_prime_pow hp]

theorem euler_theorem_modEq_nat (a n : ℕ) (h : Nat.Coprime a n) : a ^ Nat.totient n ≡ 1 [MOD n] := Nat.ModEq.pow_totient h

theorem prime_dvd_two_pow_sub_two (p : ℕ) (hp : Nat.Prime p) : (p : ℤ) ∣ 2 ^ p - 2 := by
  haveI := Fact.mk hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [ZMod.pow_card]

theorem card_divisors_prime_pow_eq (p k : ℕ) (hp : Nat.Prime p) : (Nat.divisors (p ^ k)).card = k + 1 := by
  simp [Nat.divisors_prime_pow hp]

theorem sum_divisors_prime_sq (p : ℕ) (hp : Nat.Prime p) : ∑ d ∈ Nat.divisors (p ^ 2), d = 1 + p + p ^ 2 := by
  simp [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ] <;> ring

theorem perfect_496 : Nat.Perfect 496 := ⟨by decide +kernel, by decide⟩

theorem modEq_mul_of_coprime_of_modEq_both (a b m n : ℕ) (h : Nat.Coprime m n) (h1 : a ≡ b [MOD m]) (h2 : a ≡ b [MOD n]) : a ≡ b [MOD m * n] := (Nat.modEq_and_modEq_iff_modEq_mul h).1 ⟨h1, h2⟩

theorem prime_dvd_sq_add_one_cases (p : ℕ) (hp : Nat.Prime p) (n : ℤ) (h : (p : ℤ) ∣ n ^ 2 + 1) : p = 2 ∨ p % 4 = 1 := by
  rcases hp.eq_two_or_odd with h2 | h2
  · exact .inl h2
  haveI := Fact.mk hp
  have h0 : ((n^2+1 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  push_cast at h0
  have := ZMod.exists_sq_eq_neg_one_iff.mp ⟨(n : ZMod p), by linear_combination -h0⟩
  omega

theorem exists_prime_gt_modEq_one_nat (n k : ℕ) (hk : k ≠ 0) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≡ 1 [MOD k] := Nat.exists_prime_gt_modEq_one n hk

theorem no_rat_sq_eq_two : ¬ ∃ q : ℚ, q ^ 2 = 2 := fun ⟨q, hq⟩ => irrational_sqrt_two ⟨|q|, by rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, ← Rat.cast_pow, hq]; norm_num⟩

theorem card_divisors_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) : (Nat.divisors (p * q)).card = 4 := by rw [Nat.Coprime.card_divisors_mul ((Nat.coprime_primes hp hq).mpr hne), hp.divisors, hq.divisors, Finset.card_pair hp.one_lt.ne, Finset.card_pair hq.one_lt.ne]

theorem gcd_self_add_mul_self_nat (a b k : ℕ) : Nat.gcd a (b + k * a) = Nat.gcd a b := by simp

theorem coprime_factorial_add_one_of_le (n k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ n) : Nat.Coprime (Nat.factorial n + 1) k := Nat.dvd_one.mp ((Nat.dvd_add_right ((Nat.gcd_dvd_right _ _).trans (Nat.dvd_factorial h1 h2))).mp (Nat.gcd_dvd_left _ _))

theorem factorial_mul_factorial_dvd_factorial_add_nat (m n : ℕ) : Nat.factorial m * Nat.factorial n ∣ Nat.factorial (m + n) := Nat.factorial_mul_factorial_dvd_factorial_add m n

theorem sixteen_dvd_odd_fourth_pow_sub_one (n : ℤ) (h : Odd n) : 16 ∣ n ^ 4 - 1 := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self k
  exact ⟨m*(2*k^2+2*k+1), by linear_combination 8*(2*k^2+2*k+1)*hm⟩

theorem seven_dvd_seventh_power_sub_self (n : ℤ) : (7 : ℤ) ∣ n ^ 7 - n := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ (7 : ℕ) - n) 7).mp (by push_cast; simp [ZMod.pow_card (n : ZMod 7)])

theorem fermat_little_pow_sub_one_modEq (p : ℕ) (hp : Nat.Prime p) (a : ℤ) (h : ¬ (p : ℤ) ∣ a) : a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ)] := Int.ModEq.pow_card_sub_one_eq_one hp ((Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd.mpr h).symm

theorem wilson_factorial_zmod (p : ℕ) [Fact (Nat.Prime p)] : ((Nat.factorial (p - 1) : ℕ) : ZMod p) = -1 := ZMod.wilsons_lemma p

theorem orderOf_zmod_dvd_prime_sub_one (p : ℕ) [Fact (Nat.Prime p)] (a : ZMod p) (ha : a ≠ 0) : orderOf a ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one ha

theorem primeFactors_thirty : Nat.primeFactors 30 = {2, 3, 5} := by
  rw [show 30 = 2*3*5 by rfl, Nat.primeFactors_mul, Nat.primeFactors_mul, Nat.prime_two.primeFactors, Nat.prime_three.primeFactors, Nat.prime_five.primeFactors] <;> decide

theorem totient_thirty_six : Nat.totient 36 = 12 := by decide +kernel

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

theorem prime_dvd_two_pow_eq_two (p n : ℕ) (hp : Nat.Prime p) (h : p ∣ 2 ^ n) : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)

theorem not_prime_pow_four_add_sq_add_one (n : ℕ) (h : 2 ≤ n) : ¬ Nat.Prime (n ^ 4 + n ^ 2 + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show (m+2)^4 + (m+2)^2 + 1 = (m^2+3*m+3) * (m^2+5*m+7) by ring]
  exact Nat.not_prime_mul (by intro h; nlinarith) (by intro h; nlinarith)

theorem odd_pow_add_dvd_int (a b : ℤ) (n : ℕ) (h : Odd n) : a + b ∣ a ^ n + b ^ n := h.add_dvd_pow_add_pow a b

theorem ten_pow_modEq_one_nine (n : ℕ) : (10 : ℤ) ^ n ≡ 1 [ZMOD 9] := by simpa using (show (10 : ℤ) ≡ 1 [ZMOD 9] by decide).pow n

theorem coprime_add_self_right_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a + b) b := Nat.coprime_add_self_left.2 h

theorem int_sub_one_dvd_pow_sub_one (a : ℤ) (k : ℕ) : a - 1 ∣ a ^ k - 1 := by simpa using sub_dvd_pow_sub_pow a 1 k

theorem exists_two_pow_of_pow_add_one_prime (a n : ℕ) (ha : 1 < a) (hn : n ≠ 0) (h : Nat.Prime (a ^ n + 1)) : ∃ m : ℕ, n = 2 ^ m := Nat.pow_of_pow_add_prime ha hn h

theorem nat_sq_emod_ten_cases (n : ℕ) : n ^ 2 % 10 = 0 ∨ n ^ 2 % 10 = 1 ∨ n ^ 2 % 10 = 4 ∨ n ^ 2 % 10 = 5 ∨ n ^ 2 % 10 = 6 ∨ n ^ 2 % 10 = 9 := by
  rw [Nat.pow_mod]
  have : n % 10 < 10 := by omega
  interval_cases n % 10 <;> simp

theorem coprime_add_mul_self_of_coprime (a b k : ℕ) (h : Nat.Coprime a b) : Nat.Coprime a (b + k * a) := by simpa using h

theorem prime_one_thousand_nine : Nat.Prime 1009 := by norm_num

theorem mersenne_eleven_not_prime : ¬ Nat.Prime (2 ^ 11 - 1) := by norm_num

theorem odd_prime_dvd_two_pow_pred_sub_one (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : p ∣ 2 ^ (p - 1) - 1 := by
  rw [← Nat.totient_prime hp]
  exact (Nat.modEq_iff_dvd' Nat.one_le_two_pow).1 (Nat.ModEq.pow_totient ((Nat.coprime_primes Nat.prime_two hp).2 h.symm)).symm

theorem nat_sq_mod_three_cases (n : ℕ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  have := Nat.mod_lt n (by norm_num : 3 > 0)
  rw [Nat.pow_mod]
  interval_cases n % 3 <;> simp

theorem nat_pow_five_mod_ten (n : ℕ) : n ^ 5 % 10 = n % 10 := by
  rw [Nat.pow_mod]
  have h : n % 10 < 10 := by omega
  interval_cases n % 10 <;> rfl

theorem int_cube_emod_seven_cases (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  have : 0 ≤ n % 7 := by omega
  have : n % 7 < 7 := by omega
  interval_cases h : n % 7 <;> simp [pow_succ, Int.mul_emod, h]

theorem int_sq_emod_five_cases (n : ℤ) : n ^ 2 % 5 = 0 ∨ n ^ 2 % 5 = 1 ∨ n ^ 2 % 5 = 4 := by
  rw [pow_two, Int.mul_emod]
  rcases (by omega : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4) with h | h | h | h | h <;> simp [h]

theorem int_fourth_pow_emod_five_of_not_dvd (n : ℤ) (h : ¬ (5 : ℤ) ∣ n) : n ^ 4 % 5 = 1 := by
  rcases (by omega : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4) with h1 | h1 | h1 | h1 <;>
    simp [pow_succ, Int.mul_emod, h1]

theorem two_pow_mod_seven_cases (n : ℕ) : 2 ^ n % 7 = 1 ∨ 2 ^ n % 7 = 2 ∨ 2 ^ n % 7 = 4 := by induction n <;> simp [pow_succ] <;> omega

theorem three_dvd_two_pow_add_one_of_odd (n : ℕ) (h : Odd n) : 3 ∣ 2 ^ n + 1 := by simpa using Odd.nat_add_dvd_pow_add_pow 2 1 h

theorem seven_dvd_three_pow_add_two_pow (n : ℕ) : 7 ∣ 3 ^ (2 * n + 1) + 2 ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 3 ^ (2 * (n + 1) + 1) + 2 ^ (n + 1 + 2)
        = 2 * (3 ^ (2 * n + 1) + 2 ^ (n + 2)) + 7 * 3 ^ (2 * n + 1) by ring]
    exact (ih.mul_left 2).add (dvd_mul_right 7 _)

theorem nine_dvd_four_pow_sub_three_mul_sub_one (n : ℕ) : (9 : ℤ) ∣ 4 ^ n - 3 * n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨4 * k + n, by push_cast [pow_succ]; linarith⟩

theorem sixtyfour_dvd_nine_pow_sub_eight_mul_sub_one (n : ℕ) : (64 : ℤ) ∣ 9 ^ n - 8 * n - 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨9 * k + n, by push_cast; linear_combination 9 * hk⟩

theorem ten_pow_modEq_neg_one_pow_eleven (n : ℕ) : (10 : ℤ) ^ n ≡ (-1) ^ n [ZMOD 11] := (show (10 : ℤ) ≡ -1 [ZMOD 11] by decide).pow n

theorem no_int_sq_eq_three_sq_add_two : ¬ ∃ x y : ℤ, x ^ 2 = 3 * y ^ 2 + 2 := by
  rintro ⟨x, y, h⟩
  have h1 : x^2 % 3 = 2 := by omega
  rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with hx | hx | hx <;>
    simp [pow_two, Int.mul_emod, hx] at h1

theorem int_sum_two_cubes_emod_nine_ne_four (x y : ℤ) : (x ^ 3 + y ^ 3) % 9 ≠ 4 := by
  intro h
  have h2 := ZMod.intCast_mod (x^3+y^3) 9
  rw [show ((9:ℕ):ℤ) = 9 from rfl, h] at h2
  push_cast at h2
  exact (by decide : ∀ a b : ZMod 9, a^3 + b^3 ≠ 4) _ _ h2.symm

theorem int_sum_three_squares_emod_eight_ne_seven (a b c : ℤ) : (a ^ 2 + b ^ 2 + c ^ 2) % 8 ≠ 7 := by
  have h : ∀ x : ℤ, x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4 := by
    intro x
    have : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
    rcases this with h | h | h | h | h | h | h | h <;> simp [pow_two, Int.mul_emod, h]
  have := h a
  have := h b
  have := h c
  omega

theorem no_int_solution_six_nine_hundred : ¬ ∃ x y : ℤ, 6 * x + 9 * y = 100 := by
  rintro ⟨x, y, h⟩
  omega

theorem exists_sq_add_sq_mul_sq_add_sq (a b c d : ℤ) : ∃ x y : ℤ, (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = x ^ 2 + y ^ 2 := ⟨a * c - b * d, a * d + b * c, by ring⟩

theorem odd_sq_add_self_add_one (n : ℤ) : Odd (n ^ 2 + n + 1) := by simp [parity_simps]

theorem not_three_dvd_sq_add_one (n : ℤ) : ¬ (3 : ℤ) ∣ n ^ 2 + 1 := by
  intro h
  have h1 := Int.emod_eq_zero_of_dvd h
  rw [Int.add_emod, pow_two, Int.mul_emod] at h1
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h3 | h3 | h3 <;> simp [h3] at h1

theorem not_five_dvd_sq_add_self_add_one (n : ℤ) : ¬ (5 : ℤ) ∣ n ^ 2 + n + 1 := by
  rw [Int.dvd_iff_emod_eq_zero]
  rcases (by omega : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4) with h|h|h|h|h <;> simp [pow_two, Int.add_emod, Int.mul_emod, h]

theorem six_dvd_cube_sum_of_six_dvd_sum (a b c : ℤ) (h : (6 : ℤ) ∣ a + b + c) : (6 : ℤ) ∣ a ^ 3 + b ^ 3 + c ^ 3 := by
  have key : ∀ x : ℤ, (6 : ℤ) ∣ x ^ 3 - x := by
    intro x
    rw [Int.dvd_iff_emod_eq_zero]
    have h : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5 := by omega
    rcases h with h | h | h | h | h | h <;>
      simp [h, pow_succ, Int.mul_emod, Int.sub_emod]
  convert dvd_add (dvd_add (dvd_add (key a) (key b)) (key c)) h using 1
  ring

theorem pythagorean_four_dvd_mul (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : (4 : ℤ) ∣ a * b := by
  have e : ∀ x : ℤ, x^2 % 8 = (x%8)^2 % 8 := fun x => by rw [pow_two, pow_two, Int.mul_emod]
  have r : ∀ x : ℤ, x%8=0 ∨ x%8=1 ∨ x%8=2 ∨ x%8=3 ∨ x%8=4 ∨ x%8=5 ∨ x%8=6 ∨ x%8=7 := by omega
  have := e a
  have := e b
  have := e c
  have := Int.mul_emod a b 8
  rcases r a with h1|h1|h1|h1|h1|h1|h1|h1 <;> rcases r b with h2|h2|h2|h2|h2|h2|h2|h2 <;> rcases r c with h3|h3|h3|h3|h3|h3|h3|h3 <;> simp only [h1, h2, h3] at * <;> omega

theorem pythagorean_five_dvd_mul_mul (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : (5 : ℤ) ∣ a * b * c := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).1
  have := congrArg (Int.cast : ℤ → ZMod 5) h
  push_cast at *
  generalize (a : ZMod 5) = x, (b : ZMod 5) = y, (c : ZMod 5) = z at *
  revert x y z; decide

theorem nat_coprime_mul_eq_sq (a b c : ℕ) (h : Nat.Coprime a b) (heq : a * b = c ^ 2) : ∃ k : ℕ, a = k ^ 2 := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.2 h) heq

theorem exists_nat_three_five_sum (n : ℕ) (h : 8 ≤ n) : ∃ a b : ℕ, 3 * a + 5 * b = n := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨1, 1, rfl⟩
  | succ n hn ih =>
    obtain ⟨a, _ | b, hab⟩ := ih
    exacts [⟨a - 3, 2, by omega⟩, ⟨a + 2, b, by omega⟩]

theorem no_rat_sq_eq_three : ¬ ∃ q : ℚ, q ^ 2 = 3 := by
  rintro ⟨q, hq⟩
  have this : ((q:ℝ))^2 = 3 := by exact_mod_cast hq
  refine Nat.prime_three.irrational_sqrt ⟨|q|, ?_⟩
  push_cast
  rw [← this, Real.sqrt_sq_eq_abs]

theorem gcd_self_add_dvd_right_nat (n k : ℕ) : Nat.gcd n (n + k) ∣ k := (Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _)

theorem odd_gcd_self_add_two (n : ℕ) (h : Odd n) : Nat.gcd n (n + 2) = 1 := by
  rw [Nat.gcd_self_add_right]
  exact Nat.coprime_two_right.2 h

theorem coprime_mul_add_one_left_nat (a b : ℕ) : Nat.Coprime (a * b + 1) a := by simp

theorem coprime_self_sq_add_one (n : ℕ) : Nat.Coprime n (n ^ 2 + 1) := Nat.dvd_one.mp ((Nat.dvd_add_right ((Nat.gcd_dvd_left _ _).pow two_ne_zero)).mp (Nat.gcd_dvd_right _ _))

theorem coprime_two_pow_sub_one_of_coprime (m n : ℕ) (h : Nat.Coprime m n) : Nat.Coprime (2 ^ m - 1) (2 ^ n - 1) := by
  set d := Nat.gcd (2^m - 1) (2^n - 1)
  have hm : ((2^m - 1 : ℕ) : ZMod d) = 0 :=
    (CharP.cast_eq_zero_iff (ZMod d) d _).2 (Nat.gcd_dvd_left _ _)
  have hn : ((2^n - 1 : ℕ) : ZMod d) = 0 :=
    (CharP.cast_eq_zero_iff (ZMod d) d _).2 (Nat.gcd_dvd_right _ _)
  rw [Nat.cast_sub Nat.one_le_two_pow] at hm hn
  push_cast at hm hn
  have hg : (2:ZMod d)^(Nat.gcd m n) = 1 := by
    first
      | exact pow_gcd_eq_one _ (sub_eq_zero.1 hm) (sub_eq_zero.1 hn)
      | exact pow_gcd_eq_one.2 ⟨sub_eq_zero.1 hm, sub_eq_zero.1 hn⟩
  rw [h.gcd_eq_one, pow_one] at hg
  exact Nat.dvd_one.1 ((CharP.cast_eq_zero_iff (ZMod d) d 1).1
    (by rw [Nat.cast_one]; linear_combination hg))

theorem prime_sq_sub_one_dvd_twentyfour (p : ℕ) (hp : Nat.Prime p) (h : 5 ≤ p) : 24 ∣ p ^ 2 - 1 := by
  have h2 : p % 2 ≠ 0 := by
    intro h0
    have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have h3 : p % 3 ≠ 0 := by
    intro h0
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have key : p ^ 2 % 24 = 1 := by
    rw [Nat.pow_mod]
    have hr : p % 24 < 24 := Nat.mod_lt _ (by norm_num)
    interval_cases h : p % 24 <;> first | omega | simp_all
  omega

theorem prime_succ_prime_eq_two (p : ℕ) (hp : Nat.Prime p) (h : Nat.Prime (p + 1)) : p = 2 := by
  rcases hp.eq_two_or_odd with h2 | h1
  · exact h2
  rcases h.eq_two_or_odd with h3 | h4
  · obtain rfl : p = 1 := by omega
    exact absurd hp Nat.not_prime_one
  omega

theorem exists_prime_sq_le_of_not_prime (n : ℕ) (h2 : 2 ≤ n) (h : ¬ Nat.Prime n) : ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ p ^ 2 ≤ n := ⟨n.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd n, Nat.minFac_sq_le_self (by omega) h⟩

theorem sum_divisors_prime_eq_succ (p : ℕ) (hp : Nat.Prime p) : ∑ d ∈ Nat.divisors p, d = p + 1 := hp.sum_divisors

theorem sum_divisors_two_pow_eq (n : ℕ) : ∑ d ∈ Nat.divisors (2 ^ n), d = 2 ^ (n + 1) - 1 := by
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ 2 (k+1)]; omega

theorem totient_two_mul_of_odd (n : ℕ) (h : Odd n) : Nat.totient (2 * n) = Nat.totient n := by
  rw [Nat.totient_mul (Nat.coprime_two_left.mpr h), Nat.totient_two, one_mul]

theorem euler_pow_add_totient_modEq (a n k : ℕ) (h : Nat.Coprime a n) : a ^ (k + Nat.totient n) ≡ a ^ k [MOD n] := by rw [pow_add]; simpa using (Nat.ModEq.pow_totient h).mul_left (a ^ k)

theorem sum_properDivisors_12 : ∑ i ∈ Nat.properDivisors 12, i = 16 := by decide

theorem totient_one_hundred : Nat.totient 100 = 40 := by decide

theorem primeFactors_threeSixty : Nat.primeFactors 360 = {2, 3, 5} := by
  rw [show (360:ℕ) = 2^3*3^2*5 by norm_num, Nat.primeFactors_mul, Nat.primeFactors_mul,
    Nat.primeFactors_pow, Nat.primeFactors_pow, Nat.prime_two.primeFactors,
    Nat.prime_three.primeFactors, Nat.prime_five.primeFactors] <;> decide

theorem fermat_five_dvd_641 : 641 ∣ 2 ^ 32 + 1 := by decide

theorem two_pow_sub_one_odd (n : ℕ) (h : 0 < n) : Odd (2 ^ n - 1) := Nat.Even.sub_odd Nat.one_le_two_pow (Nat.even_pow.2 ⟨even_two, h.ne'⟩) odd_one

theorem zmod_prime_exists_inverse (p : ℕ) [Fact (Nat.Prime p)] (a : ZMod p) (ha : a ≠ 0) : ∃ b : ZMod p, a * b = 1 := ⟨_, mul_inv_cancel₀ ha⟩

theorem prime_dvd_prime_pow_eq (p q k : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ∣ q ^ k) : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow h)

theorem lcm_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) : Nat.lcm p q = p * q := ((Nat.coprime_primes hp hq).2 hne).lcm_eq_mul

theorem gcd_prime_eq_one_or_self (p n : ℕ) (hp : Nat.Prime p) : Nat.gcd p n = 1 ∨ Nat.gcd p n = p := hp.eq_one_or_self_of_dvd _ (p.gcd_dvd_left n)

theorem sum_range_odd_eq_sq (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem int_gcd_add_mul_self (a b k : ℤ) : Int.gcd a (b + k * a) = Int.gcd a b := Int.gcd_add_mul_right_right a b k

theorem prime_dvd_sq_sub_one_int (p : ℕ) (hp : Nat.Prime p) (n : ℤ) (h : (p : ℤ) ∣ n ^ 2 - 1) : (p : ℤ) ∣ n - 1 ∨ (p : ℤ) ∣ n + 1 := (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd (by rwa [show n ^ 2 - 1 = (n - 1) * (n + 1) by ring] at h)

theorem coprime_sq_succ_nat (n : ℕ) : Nat.Coprime (n ^ 2) (n + 1) := (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)).pow_left 2

theorem two_pow_add_one_dvd_two_pow_mul_odd (n m : ℕ) (hm : Odd m) : 2 ^ n + 1 ∣ 2 ^ (n * m) + 1 := by simpa [← pow_mul] using Odd.nat_add_dvd_pow_add_pow (2^n) 1 hm

theorem prime_add_odd_eq_two (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : Odd (p + q)) : p = 2 ∨ q = 2 := by
  rcases hp.eq_two_or_odd' with h1 | h1
  · exact .inl h1
  rcases hq.eq_two_or_odd' with h2 | h2
  · exact .inr h2
  exact absurd (h1.add_odd h2) (Nat.not_even_iff_odd.mpr h)

theorem totient_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) : Nat.totient (p * q) = (p - 1) * (q - 1) := by
  simp [Nat.totient_mul ((Nat.coprime_primes hp hq).2 hne), Nat.totient_prime, *]

theorem sum_divisors_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) : ∑ d ∈ Nat.divisors (p * q), d = (p + 1) * (q + 1) := by
  have h := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime ((Nat.coprime_primes hp hq).mpr hne)
  simp only [ArithmeticFunction.sigma_one_apply] at h
  rw [h, hp.sum_divisors, hq.sum_divisors]

theorem sum_properDivisors_220 : ∑ i ∈ Nat.properDivisors 220, i = 284 := by decide

theorem gcd_1071_462 : Nat.gcd 1071 462 = 21 := rfl

theorem lcm_84_90 : Nat.lcm 84 90 = 1260 := rfl

theorem two_pow_hundred_modEq_one_101 : 2 ^ 100 ≡ 1 [MOD 101] := rfl

theorem seven_pow_2024_mod_ten : 7 ^ 2024 % 10 = 1 := by
  rw [show 2024 = 4 * 506 from rfl, pow_mul, Nat.pow_mod]
  norm_num

theorem crt_unique_mod_105 (x : ℕ) (h3 : x % 3 = 2) (h5 : x % 5 = 3) (h7 : x % 7 = 2) : x % 105 = 23 := by
  omega

theorem int_linear_diophantine_three_five (x y : ℤ) (h : 3 * x + 5 * y = 1) : ∃ t : ℤ, x = 2 + 5 * t ∧ y = -1 - 3 * t := by use (x - 2) / 5; omega

theorem int_gcd_add_self_left (a b : ℤ) : Int.gcd (a + b) b = Int.gcd a b := by
  apply Nat.dvd_antisymm
  · have h : ((Int.gcd (a+b) b : ℕ) : ℤ) ∣ b := Int.gcd_dvd_right ..
    exact Int.dvd_gcd (by simpa using dvd_sub (Int.gcd_dvd_left .. : ((Int.gcd (a+b) b : ℕ) : ℤ) ∣ a + b) h) h
  · exact Int.dvd_gcd (dvd_add (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..)) (Int.gcd_dvd_right ..)

theorem lcm_odd_add_two (n : ℕ) (h : Odd n) : Nat.lcm n (n + 2) = n * (n + 2) := (Nat.coprime_self_add_right.2 (Nat.coprime_two_right.2 h)).lcm_eq_mul

theorem factorial_ten_mod_eleven : Nat.factorial 10 % 11 = 10 := rfl

theorem divisors_thirty : Nat.divisors 30 = {1, 2, 3, 5, 6, 10, 15, 30} := by
  first
  | decide
  | rfl

theorem zmod_seven_pow_six : ∀ a : ZMod 7, a ≠ 0 → a ^ 6 = 1 := by decide

theorem zmod_thirteen_exists_sq_neg_one : ∃ x : ZMod 13, x ^ 2 = -1 := ⟨5, by decide⟩

theorem zmod_seven_no_sq_neg_one : ¬ ∃ x : ZMod 7, x ^ 2 = -1 := by decide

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

theorem ten_pow_pred_modEq_one_of_prime (p : ℕ) (hp : Nat.Prime p) (h2 : p ≠ 2) (h5 : p ≠ 5) : 10 ^ (p - 1) ≡ 1 [MOD p] := by
  have := Nat.ModEq.pow_totient (Nat.coprime_mul_iff_left.2 ⟨(Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm h2), (Nat.coprime_primes Nat.prime_five hp).2 (Ne.symm h5)⟩ : Nat.Coprime (2 * 5) p)
  rwa [Nat.totient_prime hp] at this

theorem coprime_mul_succ_two_mul_add_one (n : ℕ) : Nat.Coprime (n * (n + 1)) (2 * n + 1) := Nat.isCoprime_iff_coprime.mp ⟨-4, 2 * n + 1, by push_cast; ring⟩

theorem int_gcd_sq_add_one_succ_dvd_two (n : ℤ) : ((Int.gcd (n ^ 2 + 1) (n + 1) : ℕ) : ℤ) ∣ 2 := by
  rw [show (2:ℤ) = n ^ 2 + 1 - (n + 1) * (n - 1) by ring]
  exact dvd_sub (Int.gcd_dvd_left ..) ((Int.gcd_dvd_right ..).mul_right (n - 1))

theorem fifteen_dvd_two_pow_four_mul_sub_one (n : ℕ) : (15 : ℤ) ∣ 2 ^ (4 * n) - 1 := by simpa [pow_mul] using sub_one_dvd_pow_sub_one (16 : ℤ) n

theorem six_dvd_cube_add_five_mul (n : ℤ) : (6 : ℤ) ∣ n ^ 3 + 5 * n := by
  apply Int.dvd_of_emod_eq_zero
  rcases (by omega : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5) with h | h | h | h | h | h <;> simp [pow_succ, Int.add_emod, Int.mul_emod, h]

theorem five_pow_mod_four (n : ℕ) : 5 ^ n % 4 = 1 := by rw [Nat.pow_mod]; simp

theorem two_pow_odd_mod_three (n : ℕ) : 2 ^ (2 * n + 1) % 3 = 2 := by rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num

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

theorem modEq_zero_mul_prime_cases (p : ℕ) (hp : Nat.Prime p) (a b : ℤ) (h : a * b ≡ 0 [ZMOD (p : ℤ)]) : a ≡ 0 [ZMOD (p : ℤ)] ∨ b ≡ 0 [ZMOD (p : ℤ)] := by
  simp only [Int.modEq_zero_iff_dvd] at *
  exact (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h

theorem modEq_cancel_right_of_prime (p : ℕ) (hp : Nat.Prime p) (a b c : ℤ) (hc : ¬ (p : ℤ) ∣ c) (h : a * c ≡ b * c [ZMOD (p : ℤ)]) : a ≡ b [ZMOD (p : ℤ)] := Int.modEq_iff_dvd.mpr (((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd (by rw [sub_mul]; exact Int.modEq_iff_dvd.mp h)).resolve_right hc)

theorem gcd_three_mul_add_two_five_mul_add_three (n : ℕ) : Nat.gcd (3 * n + 2) (5 * n + 3) = 1 := by
  have h := (Nat.gcd_dvd_left (3*n+2) (5*n+3)).mul_left 5
  rw [show 5 * (3 * n + 2) = 3 * (5 * n + 3) + 1 by ring] at h
  exact Nat.dvd_one.mp ((Nat.dvd_add_right ((Nat.gcd_dvd_right (3*n+2) (5*n+3)).mul_left 3)).mp h)

theorem no_nat_five_seven_twentythree : ¬ ∃ a b : ℕ, 5 * a + 7 * b = 23 := by
  rintro ⟨a, b, h⟩
  omega

theorem int_fourth_add_fourth_emod_sixteen_ne_three (x y : ℤ) : (x ^ 4 + y ^ 4) % 16 ≠ 3 := by
  have h : ∀ z : ℤ, z ^ 4 % 16 = 0 ∨ z ^ 4 % 16 = 1 := by
    intro z
    have h1 : 0 ≤ z % 16 := by omega
    have h2 : z % 16 < 16 := by omega
    interval_cases hz : z % 16 <;> simp [pow_succ, Int.mul_emod, hz]
  have hx := h x
  have hy := h y
  omega

theorem int_sq_emod_seven_cases (n : ℤ) : n ^ 2 % 7 = 0 ∨ n ^ 2 % 7 = 1 ∨ n ^ 2 % 7 = 2 ∨ n ^ 2 % 7 = 4 := by
  rw [pow_two, Int.mul_emod]
  have : 0 ≤ n % 7 := by omega
  have : n % 7 < 7 := by omega
  interval_cases n % 7 <;> omega

theorem int_sq_emod_nine_cases (n : ℤ) : n ^ 2 % 9 = 0 ∨ n ^ 2 % 9 = 1 ∨ n ^ 2 % 9 = 4 ∨ n ^ 2 % 9 = 7 := by
  rw [sq, Int.mul_emod]
  have : 0 ≤ n % 9 := by omega
  have : n % 9 < 9 := by omega
  interval_cases n % 9 <;> simp

theorem int_sixth_pow_emod_seven_of_not_dvd (n : ℤ) (h : ¬ (7 : ℤ) ∣ n) : n ^ 6 % 7 = 1 := by
  have hr : (n % 7)^6 % 7 = n^6 % 7 := (Int.mod_modEq n 7).pow 6
  have h0 : n % 7 ≠ 0 := fun h' => h (Int.dvd_of_emod_eq_zero h')
  have h1 := Int.emod_nonneg n (by norm_num : (7:ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos n (by norm_num : (0:ℤ) < 7)
  rw [← hr]
  generalize n % 7 = r at *
  interval_cases r <;> first | omega | norm_num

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

theorem carmichael_561_pow (a : ℕ) (h : Nat.Coprime a 561) : a ^ 560 ≡ 1 [MOD 561] := by
  have key : ∀ p : ℕ, p.Prime → p ∣ 561 → (p - 1) ∣ 560 → a ^ 560 ≡ 1 [MOD p] := by
    intro p hp hd ⟨m, hm⟩
    rw [hm, pow_mul]
    simpa [Nat.totient_prime hp] using (Nat.ModEq.pow_totient (h.coprime_dvd_right hd)).pow m
  show a ^ 560 ≡ 1 [MOD 3 * (11 * 17)]
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num)).mp ⟨key 3 (by norm_num) (by norm_num) (by norm_num), (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num)).mp ⟨key 11 (by norm_num) (by norm_num) (by norm_num), key 17 (by norm_num) (by norm_num) (by norm_num)⟩⟩

theorem mersenne_seven_prime : Nat.Prime (2 ^ 7 - 1) := by
  norm_num

theorem sum_properDivisors_prime_eq_one (p : ℕ) (hp : Nat.Prime p) : ∑ d ∈ Nat.properDivisors p, d = 1 := hp.sum_properDivisors

theorem six_mul_sum_range_sq (n : ℕ) : 6 * ∑ i ∈ Finset.range (n + 1), i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> linarith

theorem int_sq_sub_sq_dvd_eight_of_odd (a b : ℤ) (ha : Odd a) (hb : Odd b) : 8 ∣ a ^ 2 - b ^ 2 := by
  obtain ⟨m, rfl⟩ := ha
  obtain ⟨n, rfl⟩ := hb
  obtain ⟨k, hk⟩ := Int.even_mul_succ_self m
  obtain ⟨l, hl⟩ := Int.even_mul_succ_self n
  exact ⟨k - l, by linear_combination 4 * hk - 4 * hl⟩

theorem not_prime_sq_add_two_of_ne_three (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 3) : ¬ Nat.Prime (p ^ 2 + 2) := by
  intro hq
  have h3 : ¬ 3 ∣ p := fun hd => h ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
  have h4 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (by
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h1 | h1 <;> simp [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, h1])
  nlinarith [hp.two_le]

theorem inverse_mod_unique_nat (a n x y : ℕ) (hx : a * x ≡ 1 [MOD n]) (hy : a * y ≡ 1 [MOD n]) : x ≡ y [MOD n] := by
  have h1 := hx.mul_right y
  have h2 := hy.mul_left x
  rw [one_mul] at h1
  rw [mul_one, mul_left_comm, ← mul_assoc] at h2
  exact h2.symm.trans h1

theorem forty_two_dvd_seventh_power_sub_self (n : ℤ) : (42 : ℤ) ∣ n ^ 7 - n := by
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 7 - n) 42).1 (by push_cast; exact (by decide : ∀ x : ZMod 42, x ^ 7 - x = 0) _)
  exact_mod_cast this

theorem sum_divisors_twentyeight : ∑ d ∈ Nat.divisors 28, d = 56 := by decide

theorem card_divisors_hundred : (Nat.divisors 100).card = 9 := by decide

theorem perfect_six : Nat.Perfect 6 := by
  show _ ∧ _
  exact ⟨by first | decide | rfl | simp [Nat.properDivisors], by decide⟩

theorem zmod_exists_sq_neg_one_iff (p : ℕ) [Fact (Nat.Prime p)] : (∃ x : ZMod p, x ^ 2 = -1) ↔ p % 4 ≠ 3 := by rw [← ZMod.exists_sq_eq_neg_one_iff, isSquare_iff_exists_sq]; exact exists_congr fun _ => eq_comm

theorem nat_mod_twelve_of_mod_four_mod_six (x : ℕ) (h4 : x % 4 = 3) (h6 : x % 6 = 5) : x % 12 = 11 := by
  omega

theorem int_modEq_two_of_seven_mul_modEq_three (x : ℤ) (h : 7 * x ≡ 3 [ZMOD 11]) : x ≡ 2 [ZMOD 11] := by
  unfold Int.ModEq at *
  omega

theorem no_int_sq_eq_seven_sq_add_three : ¬ ∃ x y : ℤ, x ^ 2 = 7 * y ^ 2 + 3 := by
  rintro ⟨x, y, h⟩
  have h1 : x ^ 2 % 7 = 3 := by omega
  have h2 : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by
    omega
  rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 <;>
  simp [pow_two, Int.mul_emod, h2] at h1

theorem no_int_cube_modEq_three_mod_seven : ¬ ∃ x : ℤ, x ^ 3 ≡ 3 [ZMOD 7] := by
  rintro ⟨x, h⟩
  have := (ZMod.intCast_eq_intCast_iff _ _ 7).2 h
  push_cast at this
  generalize (x : ZMod 7) = y at this
  revert y
  decide

theorem int_sq_add_succ_sq_emod_four (n : ℤ) : (n ^ 2 + (n + 1) ^ 2) % 4 = 1 := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n <;> ring_nf <;> omega

theorem nat_prod_four_consecutive_add_one_sq (n : ℕ) : ∃ k : ℕ, n * (n + 1) * (n + 2) * (n + 3) + 1 = k ^ 2 := ⟨n * (n + 3) + 1, by ring⟩

theorem zmod_pow_eq_pow_mod_pred (p : ℕ) [Fact (Nat.Prime p)] (x : ZMod p) (hx : x ≠ 0) (n : ℕ) : x ^ n = x ^ (n % (p - 1)) := by
  conv_lhs => rw [← Nat.div_add_mod n (p - 1), pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul]

theorem exists_prime_gt_le_factorial_add_one (n : ℕ) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ Nat.factorial n + 1 := by
  have hp := Nat.minFac_prime (by have := Nat.factorial_pos n; omega : Nat.factorial n + 1 ≠ 1)
  refine ⟨_, hp, ?_, Nat.minFac_le (Nat.succ_pos _)⟩
  by_contra h
  exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right (Nat.dvd_factorial hp.pos (not_lt.mp h))).mp (Nat.minFac_dvd _)))

theorem exists_prime_gt_lt_two_mul (n : ℕ) (h : 2 ≤ n) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p < 2 * n := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  refine ⟨p, hp, h1, h2.lt_of_ne ?_⟩
  rintro rfl
  simp [Nat.prime_mul_iff] at hp
  omega

theorem not_squarefree_sq (n : ℕ) (h : 2 ≤ n) : ¬ Squarefree (n ^ 2) := fun hsq => by have := Nat.isUnit_iff.1 (hsq n ⟨1, by ring⟩); omega

theorem exists_nat_four_seven_sum (n : ℕ) (h : 18 ≤ n) : ∃ a b : ℕ, 4 * a + 7 * b = n := ⟨(n - 7 * (3 * n % 4)) / 4, 3 * n % 4, by omega⟩

theorem no_nat_four_seven_seventeen : ¬ ∃ a b : ℕ, 4 * a + 7 * b = 17 := by
  simp
  omega

theorem card_multiples_three_range_hundred : ((Finset.range 100).filter (fun k => 3 ∣ k)).card = 34 := rfl

theorem prime_dvd_factorial_pred_add_one (p : ℕ) (hp : Nat.Prime p) : p ∣ Nat.factorial (p - 1) + 1 := by
  haveI := Fact.mk hp
  exact (ZMod.natCast_eq_zero_iff _ _).mp (by simp [ZMod.wilsons_lemma])

theorem wilson_factorial_pred_pred_zmod (p : ℕ) [Fact (Nat.Prime p)] : ((Nat.factorial (p - 2) : ℕ) : ZMod p) = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 2 :=
    ⟨p - 2, by have := (Fact.out : Nat.Prime p).two_le; omega⟩
  have h := ZMod.wilsons_lemma (p := n + 2)
  have h3 : ((n + 2 : ℕ) : ZMod (n + 2)) = 0 := ZMod.natCast_self _
  simp only [Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega, Nat.factorial_succ] at h ⊢
  push_cast at h h3
  linear_combination (-1) * h + (n.factorial : ZMod (n + 2)) * h3

theorem prime_dvd_add_of_dvd_pow_add_pow (p : ℕ) (hp : Nat.Prime p) (a b : ℤ) (h : (p : ℤ) ∣ a ^ p + b ^ p) : (p : ℤ) ∣ a + b := by
  haveI := Fact.mk hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
  push_cast at h ⊢
  rwa [ZMod.pow_card, ZMod.pow_card] at h

theorem orderOf_two_zmod_seven : orderOf (2 : ZMod 7) = 3 := orderOf_eq_prime (by first | decide | rfl) (by decide)

theorem sum_divisors_mul_of_coprime (m n : ℕ) (h : Nat.Coprime m n) : ∑ d ∈ Nat.divisors (m * n), d = (∑ d ∈ Nat.divisors m, d) * ∑ d ∈ Nat.divisors n, d := by
  simpa [ArithmeticFunction.sigma_apply] using (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h

theorem sum_totient_divisors_twelve : ∑ d ∈ Nat.divisors 12, Nat.totient d = 12 := Nat.sum_totient 12

theorem no_rat_sq_eq_prime (p : ℕ) (hp : Nat.Prime p) : ¬ ∃ q : ℚ, q ^ 2 = (p : ℚ) := by
  rintro ⟨q, hq⟩
  have h2 : (p : ℝ) = (q : ℝ) ^ 2 := by exact_mod_cast hq.symm
  exact hp.irrational_sqrt ⟨|q|, by simp [h2, Real.sqrt_sq_eq_abs, Rat.cast_abs]⟩

theorem gcd_2024_1024 : Nat.gcd 2024 1024 = 8 := rfl

theorem lcm_12_18 : Nat.lcm 12 18 = 36 := rfl

theorem prime_7919 : Nat.Prime 7919 := by
  norm_num

theorem not_prime_1001 : ¬ Nat.Prime 1001 := by norm_num

theorem two_pow_2025_modEq_one_seven : 2 ^ 2025 ≡ 1 [MOD 7] := by
  have := (show 2 ^ 3 ≡ 1 [MOD 7] by decide).pow 675
  rwa [one_pow, ← pow_mul] at this

theorem int_gcd_sub_self_right (a b : ℤ) : Int.gcd (a - b) b = Int.gcd a b := by
  apply Nat.dvd_antisymm <;> refine Int.dvd_gcd ?_ (Int.gcd_dvd_right ..)
  · simpa using dvd_add (Int.gcd_dvd_left (a-b) b) (Int.gcd_dvd_right (a-b) b)
  · exact dvd_sub (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..)

theorem coprime_odd_two_pow (n k : ℕ) (h : Odd n) : Nat.Coprime n (2 ^ k) := by first | exact (Nat.coprime_two_right.2 h).pow_right k | exact (Nat.coprime_two_right_iff_odd.2 h).pow_right k

theorem twelve_dvd_sq_mul_sq_sub_one (n : ℤ) : (12 : ℤ) ∣ n ^ 2 * (n ^ 2 - 1) := by
  rw [Int.dvd_iff_emod_eq_zero]
  have : 0 ≤ n % 12 := by omega
  have : n % 12 < 12 := by omega
  interval_cases h : n % 12 <;>
    simp [pow_two, Int.mul_emod, Int.sub_emod, h]

theorem eq_two_of_prime_pow_sub_one (a n : ℕ) (ha : 2 ≤ a) (hn : 2 ≤ n) (h : Nat.Prime (a ^ n - 1)) : a = 2 := by
  have : a - 1 ∣ a ^ n - 1 ^ n := by
    first
      | exact Nat.sub_dvd_pow_sub_pow a 1 n
      | exact nat_sub_dvd_pow_sub_pow a 1 n
  rw [one_pow] at this
  rcases (Nat.dvd_prime h).1 this with h1 | h1
  · omega
  · have : a ^ 1 < a ^ n := by
      first
        | exact Nat.pow_lt_pow_right (show 1 < a by omega) (show 1 < n by omega)
        | exact pow_lt_pow_right₀ (show 1 < a by omega) (show 1 < n by omega)
    rw [pow_one] at this
    omega

theorem prime_sq_mod_twelve (p : ℕ) (hp : Nat.Prime p) (h : 5 ≤ p) : p ^ 2 % 12 = 1 := by
  have h2 : ¬ 2 ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
  have h3 : ¬ 3 ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  have hr : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  rw [Nat.pow_mod]
  rcases hr with h | h | h | h <;> simp [h]

theorem not_prime_eight_sq_add_one_of_ne_three (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 3) : ¬ Nat.Prime (8 * p ^ 2 + 1) := by
  intro hq
  have h3 : ¬ 3 ∣ p := fun hd => h ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
  have hdiv : 3 ∣ 8 * p ^ 2 + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h1 | h1 <;> simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h1]
  nlinarith [(Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hdiv, hp.two_le]

theorem eq_of_gcd_eq_lcm_nat (a b : ℕ) (h : Nat.gcd a b = Nat.lcm a b) : a = b := by
  have h1 := Nat.dvd_lcm_left a b
  have h2 := Nat.dvd_lcm_right a b
  rw [← h] at h1 h2
  exact (Nat.dvd_antisymm h1 (Nat.gcd_dvd_left a b)).trans (Nat.dvd_antisymm (Nat.gcd_dvd_right a b) h2)

theorem prime_mod_ten_cases (p : ℕ) (hp : Nat.Prime p) : p = 2 ∨ p = 5 ∨ p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9 := by
  have := hp.eq_one_or_self_of_dvd 2
  have := hp.eq_one_or_self_of_dvd 5
  omega

theorem prime_of_sum_properDivisors_eq_one (n : ℕ) (h : ∑ d ∈ Nat.properDivisors n, d = 1) : Nat.Prime n := Nat.sum_properDivisors_eq_one_iff_prime.mp h

theorem sum_properDivisors_prime_sq (p : ℕ) (hp : Nat.Prime p) : ∑ d ∈ Nat.properDivisors (p ^ 2), d = 1 + p := by
  simp [Nat.properDivisors_prime_pow hp, Finset.sum_range_succ]

theorem three_pow_even_modEq_one_eight (n : ℕ) : 3 ^ (2 * n) ≡ 1 [MOD 8] := by simpa [pow_mul] using (show 9 ≡ 1 [MOD 8] by decide).pow n

theorem thirteen_dvd_three_pow_add_four_pow (n : ℕ) : (13 : ℤ) ∣ 3 ^ (n + 2) + 4 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨3 * m + 4 ^ (2 * k + 1), by linear_combination 3 * hm⟩

theorem exists_pos_pow_modEq_one_of_coprime (a n : ℕ) (h : Nat.Coprime a n) (hn : 0 < n) : ∃ k : ℕ, 0 < k ∧ a ^ k ≡ 1 [MOD n] := ⟨_, Nat.totient_pos.2 hn, Nat.ModEq.pow_totient h⟩

theorem two_dvd_mul_mul_add_int (a b : ℤ) : (2 : ℤ) ∣ a * b * (a + b) := by simp [← even_iff_two_dvd, Int.even_mul, Int.even_add] <;> tauto

theorem three_dvd_mul_mul_add_mul_sub_int (a b : ℤ) : (3 : ℤ) ∣ a * b * (a + b) * (a - b) := by
  apply Int.dvd_of_emod_eq_zero
  rcases (by omega : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2) with h | h | h <;>
    rcases (by omega : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2) with h' | h' | h' <;>
    simp [Int.mul_emod, Int.add_emod, Int.sub_emod, h, h']

theorem no_int_sq_eq_four_mul_add_three (k x : ℤ) : x ^ 2 ≠ 4 * k + 3 := by
  intro h
  rcases Int.even_or_odd' x with ⟨m, rfl | rfl⟩ <;> ring_nf at h <;> omega

theorem gcd_mul_gcd_dvd_gcd_mul_nat (a b c d : ℕ) : Nat.gcd a b * Nat.gcd c d ∣ Nat.gcd (a * c) (b * d) := Nat.dvd_gcd (mul_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..)) (mul_dvd_mul (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..))

theorem gcd_dvd_gcd_add_mul_nat (a b : ℕ) : Nat.gcd a b ∣ Nat.gcd (a + b) (a * b) := Nat.dvd_gcd (dvd_add (a.gcd_dvd_left b) (a.gcd_dvd_right b)) ((a.gcd_dvd_left b).mul_right b)

theorem three_dvd_cube_sum_iff (a b c : ℤ) : (3 : ℤ) ∣ a ^ 3 + b ^ 3 + c ^ 3 ↔ (3 : ℤ) ∣ a + b + c := by
  have h : ∀ x : ℤ, (3:ℤ) ∣ x^3 - x := fun x => by
    rw [Int.dvd_iff_emod_eq_zero]
    rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with h|h|h <;> simp [pow_succ, Int.sub_emod, Int.mul_emod, h]
  have := h a
  have := h b
  have := h c
  omega

theorem four_dvd_iff_dvd_mod_hundred (n : ℕ) : 4 ∣ n ↔ 4 ∣ n % 100 := by
  omega

theorem eight_dvd_iff_dvd_mod_thousand (n : ℕ) : 8 ∣ n ↔ 8 ∣ n % 1000 := by
  omega

theorem seven_dvd_iff_sub_double_last_digit (n : ℤ) : (7 : ℤ) ∣ n ↔ (7 : ℤ) ∣ n / 10 - 2 * (n % 10) := by
  omega

theorem eleven_dvd_iff_sub_last_digit (n : ℤ) : (11 : ℤ) ∣ n ↔ (11 : ℤ) ∣ n / 10 - n % 10 := by
  omega

theorem prime_mul_eq_one_or (a b : ℕ) (h : Nat.Prime (a * b)) : a = 1 ∨ b = 1 := (Nat.prime_mul_iff.1 h).symm.imp And.right And.right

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

theorem divisors_twentyeight : Nat.divisors 28 = {1, 2, 4, 7, 14, 28} := by decide

theorem card_divisors_threeSixty : (Nat.divisors 360).card = 24 := by decide

theorem perfect_twentyeight : Nat.Perfect 28 := ⟨by decide, by decide⟩

theorem sum_properDivisors_284 : ∑ i ∈ Nat.properDivisors 284, i = 220 := rfl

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

theorem totient_thirty : Nat.totient 30 = 8 := by first | decide | rfl

theorem totient_two_pow_succ (n : ℕ) : Nat.totient (2 ^ (n + 1)) = 2 ^ n := by simp [Nat.totient_prime_pow_succ Nat.prime_two]

theorem orderOf_unit_zmod_dvd_totient (n : ℕ) [NeZero n] (u : (ZMod n)ˣ) : orderOf u ∣ Nat.totient n := by
  rw [← ZMod.card_units_eq_totient]
  exact orderOf_dvd_card

theorem exists_primitive_root_zmod (p : ℕ) [Fact (Nat.Prime p)] : ∃ g : (ZMod p)ˣ, orderOf g = p - 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  exact ⟨g, by rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]⟩

theorem zmod_neg_one_ne_one_of_ne_two (p : ℕ) [Fact (Nat.Prime p)] (h : p ≠ 2) : (-1 : ZMod p) ≠ 1 := Ring.neg_one_ne_one_of_char_ne_two (by rwa [ZMod.ringChar_zmod_n])

theorem zmod_inv_eq_pow_sub_two (p : ℕ) [Fact (Nat.Prime p)] (x : ZMod p) (hx : x ≠ 0) : x⁻¹ = x ^ (p - 2) := by
  have := (Fact.out : p.Prime).two_le
  have h := ZMod.pow_card_sub_one_eq_one hx
  rw [show p - 1 = p - 2 + 1 by omega, pow_succ] at h
  exact inv_eq_of_mul_eq_one_left h

theorem orderOf_neg_one_zmod (p : ℕ) [Fact (Nat.Prime p)] (h : p ≠ 2) : orderOf (-1 : ZMod p) = 2 := by simp [orderOf_neg_one, ZMod.ringChar_zmod_n, h]

theorem orderOf_three_zmod_seven : orderOf (3 : ZMod 7) = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  decide

theorem int_modEq_mul_of_coprime_of_modEq_both (a b : ℤ) (m n : ℕ) (h : Nat.Coprime m n) (h1 : a ≡ b [ZMOD (m : ℤ)]) (h2 : a ≡ b [ZMOD (n : ℤ)]) : a ≡ b [ZMOD ((m * n : ℕ) : ℤ)] := (Int.modEq_and_modEq_iff_modEq_mul (m := m) (n := n) h).1 ⟨h1, h2⟩

theorem exists_unique_residue_lt (a n : ℕ) (hn : 0 < n) : ∃! r : ℕ, r < n ∧ a ≡ r [MOD n] := ⟨a % n, ⟨Nat.mod_lt _ hn, (Nat.mod_modEq a n).symm⟩, fun r ⟨hr, h⟩ => (Eq.trans h (Nat.mod_eq_of_lt hr)).symm⟩

theorem no_int_sq_sub_two_sq_eq_three : ¬ ∃ x y : ℤ, x ^ 2 - 2 * y ^ 2 = 3 := by
  rintro ⟨x, y, h⟩
  have h2 := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast at h2
  generalize (x : ZMod 8) = a, (y : ZMod 8) = b at h2
  revert a b
  decide

theorem int_sum_three_cubes_emod_nine_ne_four_five (x y z : ℤ) : (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 4 ∧ (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 5 := by
  have h : ∀ a : ℤ, a^3 % 9 = 0 ∨ a^3 % 9 = 1 ∨ a^3 % 9 = 8 := by
    intro a
    have h : a % 9 = 0 ∨ a % 9 = 1 ∨ a % 9 = 2 ∨ a % 9 = 3 ∨ a % 9 = 4 ∨ a % 9 = 5 ∨ a % 9 = 6 ∨ a % 9 = 7 ∨ a % 9 = 8 := by omega
    rcases h with h|h|h|h|h|h|h|h|h <;> simp [pow_succ, Int.mul_emod, h]
  have := h x
  have := h y
  have := h z
  omega

theorem nat_pow_add_four_mod_ten (n k : ℕ) (hk : 1 ≤ k) : n ^ (k + 4) % 10 = n ^ k % 10 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h : n % 10 < 10 := Nat.mod_lt _ (by norm_num)
  have h5 : n ^ 5 % 10 = n % 10 := by
    rw [Nat.pow_mod]
    generalize n % 10 = r at h ⊢
    interval_cases r <;> rfl
  rw [show n ^ (j + 1 + 4) = n ^ j * n ^ 5 by ring, pow_succ n j, Nat.mul_mod, h5, ← Nat.mul_mod]

theorem sq_dvd_succ_pow_sub_one_sub_mul (n : ℤ) (k : ℕ) : n ^ 2 ∣ (n + 1) ^ k - 1 - (k : ℤ) * n := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨(n+1)*c + k, by push_cast; linear_combination (n+1)*hc⟩

theorem prime_mod_thirty_cases (p : ℕ) (hp : Nat.Prime p) (h : 5 < p) : p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 11 ∨ p % 30 = 13 ∨ p % 30 = 17 ∨ p % 30 = 19 ∨ p % 30 = 23 ∨ p % 30 = 29 := by
  have h2 : ¬ 2 ∣ p := by
    intro hd
    have := Nat.Prime.eq_one_or_self_of_dvd hp 2 hd
    omega
  have h3 : ¬ 3 ∣ p := by
    intro hd
    have := Nat.Prime.eq_one_or_self_of_dvd hp 3 hd
    omega
  have h5 : ¬ 5 ∣ p := by
    intro hd
    have := Nat.Prime.eq_one_or_self_of_dvd hp 5 hd
    omega
  have h2' : p % 2 ≠ 0 := fun h0 => h2 (Nat.dvd_of_mod_eq_zero h0)
  have h3' : p % 3 ≠ 0 := fun h0 => h3 (Nat.dvd_of_mod_eq_zero h0)
  have h5' : p % 5 ≠ 0 := fun h0 => h5 (Nat.dvd_of_mod_eq_zero h0)
  have e2 : p % 2 = (p % 30) % 2 := (Nat.mod_mod_of_dvd p (by norm_num : 2 ∣ 30)).symm
  have e3 : p % 3 = (p % 30) % 3 := (Nat.mod_mod_of_dvd p (by norm_num : 3 ∣ 30)).symm
  have e5 : p % 5 = (p % 30) % 5 := (Nat.mod_mod_of_dvd p (by norm_num : 5 ∣ 30)).symm
  have hr : p % 30 < 30 := Nat.mod_lt _ (by norm_num)
  clear h2 h3 h5 hp
  generalize p % 30 = r at *
  interval_cases r <;> omega

theorem not_prime_euler_polynomial_forty : ¬ Nat.Prime (40 ^ 2 + 40 + 41) := by norm_num

theorem prime_two_pow_sixteen_add_one : Nat.Prime (2 ^ 16 + 1) := by
  norm_num

theorem prime_two_pow_thirteen_sub_one : Nat.Prime (2 ^ 13 - 1) := by
  norm_num

theorem not_prime_two_pow_twentythree_sub_one : ¬ Nat.Prime (2 ^ 23 - 1) := by norm_num

theorem pseudoprime_341 : 2 ^ 340 ≡ 1 [MOD 341] ∧ ¬ Nat.Prime 341 := ⟨by decide, by norm_num⟩

theorem card_one_to_hundred_dvd_two_or_three : ((Finset.Icc 1 100).filter (fun k => 2 ∣ k ∨ 3 ∣ k)).card = 67 := by rfl

theorem euler_one_sum_multiples_three_five : ∑ k ∈ (Finset.range 1000).filter (fun k => 3 ∣ k ∨ 5 ∣ k), k = 233168 := by
  decide +kernel

theorem sq_between_consecutive_not_square (n m : ℕ) (h1 : n ^ 2 < m) (h2 : m < (n + 1) ^ 2) : ¬ ∃ k : ℕ, k ^ 2 = m := by
  rintro ⟨k, rfl⟩
  rcases le_or_gt k n with h | h
  · linarith [Nat.pow_le_pow_left h 2]
  · linarith [Nat.pow_le_pow_left (h : n + 1 ≤ k) 2]

theorem exists_nat_prime_sum_two_squares (p : ℕ) (hp : Nat.Prime p) (h : p % 4 = 1) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := @Nat.Prime.sq_add_sq p ⟨hp⟩ (by omega)

theorem gcd_eq_gcd_sub_nat (a b : ℕ) (h : b ≤ a) : Nat.gcd a b = Nat.gcd (a - b) b := (Nat.gcd_sub_self_left h).symm

theorem dvd_of_sq_dvd_sq_nat (a b : ℕ) (h : a ^ 2 ∣ b ^ 2) : a ∣ b := by
  first
    | exact (Nat.pow_dvd_pow_iff two_ne_zero).1 h
    | exact (pow_dvd_pow_iff two_ne_zero).1 h

theorem prime_dvd_mul_prime_cases (p q r : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r) (h : p ∣ q * r) : p = q ∨ p = r := (hp.dvd_mul.1 h).imp (Nat.prime_dvd_prime_iff_eq hp hq).1 (Nat.prime_dvd_prime_iff_eq hp hr).1

theorem three_pow_mod_eight_cases (n : ℕ) : 3 ^ n % 8 = 1 ∨ 3 ^ n % 8 = 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> simp [h]

theorem two_pow_mul_six_modEq_one_nine (n : ℕ) : 2 ^ (6 * n) ≡ 1 [MOD 9] := by simpa [pow_mul] using (show (2:ℕ)^6 ≡ 1 [MOD 9] from rfl).pow n

end NumberTheory
