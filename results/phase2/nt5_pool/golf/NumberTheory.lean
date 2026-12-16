import Mathlib

namespace NumberTheory

theorem gcd_add_mul_self (a b k : ℕ) : Nat.gcd a (b + k * a) = Nat.gcd a b := by simp

theorem int_sq_mod_four (n : ℤ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  rw [sq, Int.mul_emod]
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h|h|h|h <;> simp [h]

theorem int_sq_mod_three (n : ℤ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  rw [pow_two, Int.mul_emod]
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;> simp [h]

theorem int_cube_mod_nine (n : ℤ) : n ^ 3 % 9 = 0 ∨ n ^ 3 % 9 = 1 ∨ n ^ 3 % 9 = 8 := by
  have h := (Int.mod_modEq n 9).pow 3
  unfold Int.ModEq at h
  rw [← h]
  have := Int.emod_nonneg n (by norm_num : (9:ℤ) ≠ 0)
  have := Int.emod_lt_of_pos n (by norm_num : (0:ℤ) < 9)
  generalize n % 9 = r at *
  interval_cases r <;> norm_num

theorem six_dvd_cube_sub_self (n : ℤ) : (6 : ℤ) ∣ n ^ 3 - n := by
  rw [Int.dvd_iff_emod_eq_zero]
  obtain h | h | h | h | h | h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  all_goals simp [pow_succ, Int.sub_emod, Int.mul_emod, h]

theorem six_dvd_three_consecutive_product (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  apply Nat.dvd_of_mod_eq_zero
  have := Nat.mod_lt n (show 6 > 0 by norm_num)
  interval_cases h : n % 6 <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem five_dvd_fifth_pow_sub_self (n : ℤ) : (5 : ℤ) ∣ n ^ 5 - n := by
  rw [Int.dvd_iff_emod_eq_zero]
  rcases (by omega : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4) with h | h | h | h | h <;>
    simp [h, pow_succ, Int.sub_emod, Int.mul_emod]

theorem gcd_self_succ_eq_one (n : ℕ) : Nat.gcd n (n + 1) = 1 := by simp

theorem gcd_two_mul_add_one_succ_eq_one (n : ℕ) : Nat.gcd (2 * n + 1) (n + 1) = 1 := Nat.dvd_one.mp ((Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp (by
    have := (Nat.gcd_dvd_right (2 * n + 1) (n + 1)).mul_left 2
    rwa [show 2 * (n + 1) = 2 * n + 1 + 1 by ring] at this))

theorem coprime_add_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a + b) (a * b) := Nat.Coprime.mul_right (Nat.coprime_self_add_left.2 h.symm) (Nat.coprime_add_self_left.2 h)

theorem three_dvd_four_pow_sub_one (n : ℕ) : (3 : ℤ) ∣ 4 ^ n - 1 := by simpa using sub_one_dvd_pow_sub_one (4 : ℤ) n

theorem dvd_133_eleven_twelve_pow (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨11*k + 12^(2*n+1), by ring_nf; ring_nf at hk; linarith⟩

theorem odd_sq_mod_eight (n : ℕ) (h : Odd n) : n ^ 2 % 8 = 1 := by
  obtain ⟨k, hk⟩ := h
  rw [Nat.pow_mod]
  rcases (by omega : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7) with h | h | h | h <;> simp [h]

theorem prime_mod_six_of_gt_three (p : ℕ) (hp : Nat.Prime p) (h : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have := hp.eq_one_or_self_of_dvd 2
  have := hp.eq_one_or_self_of_dvd 3
  omega

theorem not_prime_pow_four_add_four (n : ℕ) (h : 2 ≤ n) : ¬ Nat.Prime (n ^ 4 + 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show (m + 2) ^ 4 + 4 = (m ^ 2 + 2 * m + 2) * (m ^ 2 + 6 * m + 10) by ring]
  rintro hp
  rcases Nat.prime_mul_iff.mp hp with ⟨_, h1⟩ | ⟨_, h1⟩ <;>
    nlinarith [Nat.zero_le (m ^ 2), Nat.zero_le m]

theorem prime_triple_p_add_two_add_four (p : ℕ) (hp : Nat.Prime p) (h2 : Nat.Prime (p + 2)) (h4 : Nat.Prime (p + 4)) : p = 3 := by
  have := Nat.prime_dvd_prime_iff_eq Nat.prime_three hp
  have := Nat.prime_dvd_prime_iff_eq Nat.prime_three h2
  have := Nat.prime_dvd_prime_iff_eq Nat.prime_three h4
  have := hp.two_le
  omega

theorem int_pow_prime_modEq_self (p : ℕ) (hp : Nat.Prime p) (a : ℤ) : a ^ p ≡ a [ZMOD (p : ℤ)] := by
  haveI := Fact.mk hp
  rw [← ZMod.intCast_eq_intCast_iff]
  simp [ZMod.pow_card]

theorem prime_dvd_two_pow_sub_two (p : ℕ) (hp : Nat.Prime p) : p ∣ 2 ^ p - 2 := by
  haveI := Fact.mk hp
  rw [← CharP.cast_eq_zero_iff (ZMod p) p, Nat.cast_sub (Nat.le_self_pow hp.ne_zero 2)]
  simp [ZMod.pow_card]

theorem linear_diophantine_solvable_iff_gcd_dvd (a b c : ℤ) : (∃ x y : ℤ, a * x + b * y = c) ↔ (Int.gcd a b : ℤ) ∣ c := by
  constructor
  · rintro ⟨x, y, rfl⟩
    exact ((Int.gcd_dvd_left ..).mul_right x).add ((Int.gcd_dvd_right ..).mul_right y)
  · rintro ⟨k, rfl⟩
    exact ⟨Int.gcdA a b * k, Int.gcdB a b * k, by rw [Int.gcd_eq_gcd_ab]; ring⟩

theorem exists_simultaneous_congruence (m n a b : ℕ) (h : Nat.Coprime m n) : ∃ x : ℕ, x ≡ a [MOD m] ∧ x ≡ b [MOD n] := ⟨_, (Nat.chineseRemainder h a b).2⟩

theorem exists_modular_inverse_of_coprime (a n : ℕ) (h : Nat.Coprime a n) : ∃ x : ℕ, a * x ≡ 1 [MOD n] := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨1, by simp_all [Nat.ModEq]⟩
  · exact ⟨a ^ (n.totient - 1), by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.totient_pos.2 hn)]
      exact Nat.ModEq.pow_totient h⟩

theorem card_divisors_prime_pow (p k : ℕ) (hp : Nat.Prime p) : (Nat.divisors (p ^ k)).card = k + 1 := by
  simp [Nat.divisors_prime_pow hp]

theorem totient_two_mul_odd_prime (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : Nat.totient (2 * p) = p - 1 := by
  rw [Nat.totient_mul ((Nat.coprime_primes Nat.prime_two hp).2 h.symm), Nat.totient_two, Nat.totient_prime hp, one_mul]

theorem totient_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Nat.totient (p * q) = (p - 1) * (q - 1) := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr h), Nat.totient_prime hp, Nat.totient_prime hq]

theorem sum_divisors_prime (p : ℕ) (hp : Nat.Prime p) : ∑ d ∈ Nat.divisors p, d = p + 1 := hp.sum_divisors

theorem not_four_dvd_sq_add_two (n : ℤ) : ¬ (4 : ℤ) ∣ n ^ 2 + 2 := by
  intro h
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 2 + 2) 4).2 h
  push_cast at this
  generalize (n : ZMod 4) = x at this
  revert x
  decide

theorem sum_two_squares_mod_four_ne_three (x y : ℤ) : (x ^ 2 + y ^ 2) % 4 ≠ 3 := by
  have h1 (z : ℤ) : z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := by
    obtain h | h | h | h : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
    all_goals simp [pow_two, Int.mul_emod, h]
  have := h1 x
  have := h1 y
  omega

theorem not_three_dvd_sq_add_one (n : ℤ) : ¬ (3 : ℤ) ∣ n ^ 2 + 1 := fun h => by
  have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h
  push_cast at h1
  generalize (n : ZMod 3) = x at h1
  revert x
  decide

theorem prime_dvd_factorial_add_one_gt (p n : ℕ) (hp : Nat.Prime p) (h : p ∣ Nat.factorial n + 1) : n < p := not_le.1 fun hn => hp.not_dvd_one ((Nat.dvd_add_right (Nat.dvd_factorial hp.pos hn)).1 h)

theorem exists_three_five_representation (n : ℕ) (h : 8 ≤ n) : ∃ a b : ℕ, n = 3 * a + 5 * b := ⟨(n - 5 * (2 * n % 3)) / 3, 2 * n % 3, by omega⟩

theorem gcd_add_sub_dvd_two (a b : ℤ) (h : Int.gcd a b = 1) : Int.gcd (a + b) (a - b) ∣ 2 := by
  have hl : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ a + b := Int.gcd_dvd_left ..
  have hr : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ a - b := Int.gcd_dvd_right ..
  have h3 : Int.gcd (a+b) (a-b) ∣ Int.gcd (2*a) (2*b) :=
    Int.dvd_gcd (by convert dvd_add hl hr using 1; ring) (by convert dvd_sub hl hr using 1; ring)
  rw [Int.gcd_mul_left, h] at h3
  simpa using h3

theorem two_pow_add_three_modEq_seven (n : ℕ) : 2 ^ (n + 3) ≡ 2 ^ n [MOD 7] := by
  rw [pow_add]
  simpa using Nat.ModEq.mul_left (2^n) (by decide : 2^3 ≡ 1 [MOD 7])

theorem ten_pow_modEq_one_mod_nine (n : ℕ) : 10 ^ n ≡ 1 [MOD 9] := by simpa using (by decide : 10 ≡ 1 [MOD 9]).pow n

theorem not_squarefree_prime_sq (p : ℕ) (hp : Nat.Prime p) : ¬ Squarefree (p ^ 2) := fun h => hp.ne_one (Nat.isUnit_iff.mp (h p ⟨1, by ring⟩))

theorem sq_modEq_sq_prime (p : ℕ) (hp : Nat.Prime p) (a b : ℤ) (h : a ^ 2 ≡ b ^ 2 [ZMOD (p : ℤ)]) : a ≡ b [ZMOD (p : ℤ)] ∨ a ≡ -b [ZMOD (p : ℤ)] := by
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd ((Int.modEq_iff_dvd.mp h).trans (dvd_of_eq (by ring : b ^ 2 - a ^ 2 = (b - a) * (b + a)))) with h3 | h3
  · exact .inl (Int.modEq_iff_dvd.mpr h3)
  · exact .inr (Int.modEq_iff_dvd.mpr ((dvd_neg.mpr h3).trans (dvd_of_eq (by ring))))

theorem pythagorean_three_dvd_product (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : (3 : ℤ) ∣ a * b := by
  apply Int.dvd_of_emod_eq_zero
  have h1 : (a^2 + b^2) % 3 = c^2 % 3 := by rw [h]
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  have hc : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rcases hc with hc | hc | hc <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, ha, hb, hc] at h1 ⊢

theorem four_dvd_iff_four_dvd_mod_hundred (n : ℕ) : 4 ∣ n ↔ 4 ∣ n % 100 := by
  omega

theorem eight_dvd_iff_eight_dvd_mod_thousand (n : ℕ) : 8 ∣ n ↔ 8 ∣ n % 1000 := by
  omega

theorem card_multiples_in_Icc (n d : ℕ) (hd : 0 < d) : ((Finset.Icc 1 n).filter (fun k => d ∣ k)).card = n / d := Nat.Ioc_filter_dvd_card_eq_div n d

theorem coprime_mul_eq_sq_left_sq (a b c : ℕ) (h : Nat.Coprime a b) (hc : a * b = c ^ 2) : ∃ k : ℕ, a = k ^ 2 := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr h) hc

theorem prime_not_perfect_square (p : ℕ) (hp : Nat.Prime p) : ¬ ∃ r : ℕ, r ^ 2 = p := by
  rintro ⟨r, h⟩
  subst h
  have hd : r ∣ r ^ 2 := ⟨r, by ring⟩
  rcases hp.eq_one_or_self_of_dvd r hd with h | h
  · subst h
    norm_num at hp
  · have h2 := hp.two_le
    have hr : 2 ≤ r := by
      rw [h] at *
      omega
    nlinarith [hr, h, h2]

theorem prime_sq_sub_one_eq_two (n : ℕ) (h : Nat.Prime (n ^ 2 - 1)) : n = 2 := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> norm_num at h
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have h1 : (m+2)^2 - 1 = (m+1)*(m+3) := Nat.sub_eq_of_eq_add (by ring)
    rw [h1] at h
    rcases Nat.prime_mul_iff.mp h with ⟨_, h3⟩ | ⟨_, h3⟩ <;> omega

theorem nine_dvd_sum_three_consecutive_cubes (n : ℤ) : (9 : ℤ) ∣ n ^ 3 + (n + 1) ^ 3 + (n + 2) ^ 3 := by
  apply Int.dvd_of_emod_eq_zero
  have := Int.emod_nonneg n (by norm_num : (9:ℤ) ≠ 0)
  have := Int.emod_lt_of_pos n (by norm_num : (0:ℤ) < 9)
  interval_cases h : n % 9 <;>
    simp [pow_succ, Int.add_emod, Int.mul_emod, h]

theorem int_sq_mod_five (n : ℤ) : n ^ 2 % 5 = 0 ∨ n ^ 2 % 5 = 1 ∨ n ^ 2 % 5 = 4 := by
  rcases (by omega : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4) with h | h | h | h | h <;> rw [pow_two, Int.mul_emod, h] <;> norm_num

theorem twenty_eight_is_perfect : ∑ i ∈ Nat.properDivisors 28, i = 28 := by decide

theorem twentyfour_dvd_prime_sq_sub_one (p : ℕ) (hp : Nat.Prime p) (h : 5 ≤ p) : 24 ∣ p ^ 2 - 1 := by
  have h2 : p % 2 ≠ 0 := fun h0 => by
    have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have h3 : p % 3 ≠ 0 := fun h0 => by
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have h := Nat.pow_mod p 2 24
  have : p % 24 < 24 := Nat.mod_lt _ (by norm_num)
  have : 0 < p ^ 2 := by positivity
  generalize p ^ 2 = n at *
  interval_cases hr : p % 24 <;> omega

theorem fifth_pow_mod_ten (n : ℕ) : n ^ 5 % 10 = n % 10 := by
  rw [Nat.pow_mod]
  exact (by decide : ∀ k < 10, k ^ 5 % 10 = k) _ (n.mod_lt (by norm_num))

theorem exists_run_of_composites (n : ℕ) : ∃ m : ℕ, ∀ k : ℕ, 2 ≤ k → k ≤ n + 1 → ¬ Nat.Prime (m + k) := ⟨Nat.factorial (n+1), fun k hk1 hk2 hp => by
  have := (Nat.dvd_prime hp).1 (dvd_add (Nat.dvd_factorial (by omega) hk2) dvd_rfl)
  have := Nat.factorial_pos (n+1)
  omega⟩

theorem thirty_dvd_pow_five_sub_self (n : ℤ) : (30 : ℤ) ∣ n ^ 5 - n := by
  have h := ((Int.mod_modEq n 30).pow 5).sub (Int.mod_modEq n 30)
  unfold Int.ModEq at h
  rw [Int.dvd_iff_emod_eq_zero, ← h]
  have : 0 ≤ n % 30 := by omega
  have : n % 30 < 30 := by omega
  generalize n % 30 = m at *
  interval_cases m <;> norm_num

theorem forty_two_dvd_pow_seven_sub_self (n : ℤ) : (42 : ℤ) ∣ n ^ 7 - n := by
  have key : ∀ x : ZMod 42, x^7 - x = 0 := by decide
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (n^7 - n) 42).mp (by
    push_cast
    exact key _)
  exact_mod_cast h

theorem twenty_four_dvd_four_consecutive_product (n : ℕ) : 24 ∣ n * (n + 1) * (n + 2) * (n + 3) := by
  have e := Nat.mod_modEq n 24
  have h : ∀ r : Fin 24, ((r:ℕ)*((r:ℕ)+1)*((r:ℕ)+2)*((r:ℕ)+3)) % 24 = 0 := by decide
  exact Nat.dvd_of_mod_eq_zero (Eq.trans (((e.mul (e.add_right 1)).mul (e.add_right 2)).mul (e.add_right 3)).symm (h ⟨n%24, Nat.mod_lt _ (by norm_num)⟩))

theorem six_dvd_sum_squares_product (n : ℕ) : 6 ∣ n * (n + 1) * (2 * n + 1) := by
  apply Nat.dvd_of_mod_eq_zero
  have : n % 6 < 6 := by omega
  interval_cases h : n % 6 <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem eight_dvd_product_consecutive_evens (n : ℕ) : 8 ∣ (2 * n) * (2 * n + 2) := by
  obtain ⟨k, hk⟩ := (Nat.even_mul_succ_self n).two_dvd
  exact ⟨k, by nlinarith⟩

theorem three_dvd_cube_add_two_mul (n : ℤ) : (3 : ℤ) ∣ n ^ 3 + 2 * n := by
  rw [Int.dvd_iff_emod_eq_zero]
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [h, pow_succ, Int.add_emod, Int.mul_emod]

theorem eight_dvd_odd_sq_sub_one (n : ℤ) (h : Odd n) : (8 : ℤ) ∣ n ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := h
  exact let ⟨m, hm⟩ := Int.even_mul_succ_self k; ⟨m, by nlinarith⟩

theorem int_sq_mod_eight (n : ℤ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  rw [sq, Int.mul_emod]
  have h1 := Int.emod_nonneg n (by norm_num : (8:ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos n (by norm_num : (0:ℤ) < 8)
  interval_cases n % 8 <;> norm_num

theorem int_fourth_pow_mod_sixteen (n : ℤ) : n ^ 4 % 16 = 0 ∨ n ^ 4 % 16 = 1 := by
  have h : n ^ 4 % 16 = (n % 16) ^ 4 % 16 := ((Int.mod_modEq n 16).symm).pow 4
  rw [h]
  have h0 : 0 ≤ n % 16 := Int.emod_nonneg n (by norm_num)
  have h1 : n % 16 < 16 := Int.emod_lt_of_pos n (by norm_num)
  generalize n % 16 = r at h0 h1 ⊢
  interval_cases r <;> norm_num

theorem int_cube_mod_seven (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  have : 0 ≤ n % 7 := by omega
  have : n % 7 < 7 := by omega
  interval_cases hn : n % 7 <;> simp [pow_succ, Int.mul_emod, hn]

theorem int_fourth_pow_mod_five (n : ℤ) : n ^ 4 % 5 = 0 ∨ n ^ 4 % 5 = 1 := by
  obtain h | h | h | h | h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  all_goals simp [pow_succ, Int.mul_emod, h]

theorem int_sq_mod_ten (n : ℤ) : n ^ 2 % 10 = 0 ∨ n ^ 2 % 10 = 1 ∨ n ^ 2 % 10 = 4 ∨ n ^ 2 % 10 = 5 ∨ n ^ 2 % 10 = 6 ∨ n ^ 2 % 10 = 9 := by
  have : 0 ≤ n % 10 := by omega
  have : n % 10 < 10 := by omega
  rw [pow_two, Int.mul_emod]
  interval_cases n % 10 <;> omega

theorem sum_three_squares_mod_eight_ne_seven (x y z : ℤ) : (x ^ 2 + y ^ 2 + z ^ 2) % 8 ≠ 7 := by
  have sq : ∀ x : ℤ, x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := fun x => by
    rw [pow_two, Int.mul_emod]
    have := Int.emod_nonneg x (by decide : (8:ℤ) ≠ 0)
    have := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 8)
    interval_cases x % 8 <;> omega
  have := sq x
  have := sq y
  have := sq z
  omega

theorem sum_three_cubes_mod_nine_ne_four (x y z : ℤ) : (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 4 := by
  intro h
  have key : ∀ a b c : ZMod 9, a^3 + b^3 + c^3 ≠ 4 := by decide
  apply key x y z
  have := (ZMod.intCast_eq_intCast_iff' (x^3+y^3+z^3) 4 9).2 (by omega)
  push_cast at this
  exact this

theorem three_dvd_both_of_dvd_sum_two_squares (a b : ℤ) (h : (3 : ℤ) ∣ a ^ 2 + b ^ 2) : (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b := by
  have key : ∀ x y : ZMod 3, x^2 + y^2 = 0 → x = 0 ∧ y = 0 := by decide
  have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a^2+b^2) 3).2 h
  push_cast at h1
  exact (key _ _ h1).imp (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).1 (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).1

theorem seven_dvd_both_of_dvd_sum_two_squares (a b : ℤ) (h : (7 : ℤ) ∣ a ^ 2 + b ^ 2) : (7 : ℤ) ∣ a ∧ (7 : ℤ) ∣ b := by
  rw [Int.dvd_iff_emod_eq_zero, Int.add_emod, pow_two, pow_two, Int.mul_emod a a, Int.mul_emod b b] at h
  rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero]
  have : 0 ≤ a % 7 := by omega
  have : a % 7 < 7 := by omega
  have : 0 ≤ b % 7 := by omega
  have : b % 7 < 7 := by omega
  interval_cases a % 7 <;> interval_cases b % 7 <;> omega

theorem five_dvd_pythagorean_product (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : (5 : ℤ) ∣ a * b * c := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).1
  have := congrArg (Int.cast : ℤ → ZMod 5) h
  push_cast at *
  revert this
  generalize (a : ZMod 5) = x
  generalize (b : ZMod 5) = y
  generalize (c : ZMod 5) = z
  revert x y z
  decide

theorem seven_dvd_three_pow_add_two_pow (n : ℕ) : 7 ∣ 3 ^ (2 * n + 1) + 2 ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+1+1 by ring, show n+1+2 = n+2+1 by ring,
      pow_succ 3 (2*n+1+1), pow_succ 3 (2*n+1), pow_succ 2 (n+2)]
    omega

theorem eleven_dvd_ten_pow_odd_add_one (n : ℕ) : (11 : ℤ) ∣ 10 ^ (2 * n + 1) + 1 := by simpa using Odd.add_dvd_pow_add_pow (10:ℤ) 1 (odd_two_mul_add_one n)

theorem thirteen_dvd_pow_twenty_seven_sub_one (n : ℕ) : (13 : ℤ) ∣ 27 ^ n - 1 := by simpa using (by norm_num : (13 : ℤ) ∣ 27 - 1).trans (sub_dvd_pow_sub_pow (27 : ℤ) 1 n)

theorem three_dvd_two_pow_odd_add_one (n : ℕ) : (3 : ℤ) ∣ 2 ^ (2 * n + 1) + 1 := by simpa using Odd.add_dvd_pow_add_pow (2:ℤ) 1 (odd_two_mul_add_one n)

theorem ten_pow_modEq_neg_one_pow_mod_eleven (n : ℕ) : (10 : ℤ) ^ n ≡ (-1) ^ n [ZMOD 11] := .pow n (by decide)

theorem two_pow_mod_seven_mem (n : ℕ) : 2 ^ n % 7 = 1 ∨ 2 ^ n % 7 = 2 ∨ 2 ^ n % 7 = 4 := by
  induction n with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

theorem seven_dvd_iff_seven_dvd_truncated (n : ℕ) : (7 : ℤ) ∣ (n : ℤ) ↔ (7 : ℤ) ∣ ((n / 10 : ℕ) : ℤ) - 2 * ((n % 10 : ℕ) : ℤ) := by omega

theorem chinese_remainder_unique_mod_105 (x : ℕ) (h3 : x % 3 = 2) (h5 : x % 5 = 3) (h7 : x % 7 = 2) : x % 105 = 23 := by omega

theorem no_solution_six_nine_ten : ¬ ∃ x y : ℤ, 6 * x + 9 * y = 10 := by
  rintro ⟨x, y, h⟩
  omega

theorem no_four_seven_representation_of_seventeen : ¬ ∃ a b : ℕ, 4 * a + 7 * b = 17 := by
  rintro ⟨a, b, h⟩
  omega

theorem sq_eq_two_mul_sq_imp_zero (a b : ℕ) (h : a ^ 2 = 2 * b ^ 2) : b = 0 := by
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
    obtain ⟨c, rfl⟩ := Nat.prime_two.dvd_of_dvd_pow ⟨b^2, h⟩
    have h2 : b^2 = 2*c^2 := by nlinarith
    by_contra hb
    have hc : c < b := by nlinarith [Nat.pos_of_ne_zero hb]
    exact hb (by simpa [ih c hc b h2] using h2)

theorem prime_sq_add_two_prime_eq_three (p : ℕ) (hp : Nat.Prime p) (h : Nat.Prime (p ^ 2 + 2)) : p = 3 := by
  by_contra hne
  have h2 := hp.two_le
  have h3 : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h3 with h3 | h3 | h3
  · have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h3)
    omega
  all_goals
    rcases h.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero (by simp [Nat.add_mod, Nat.pow_mod, h3])) with h1 | h1 <;> nlinarith

theorem prime_add_ten_add_fourteen_eq_three (p : ℕ) (hp : Nat.Prime p) (h1 : Nat.Prime (p + 10)) (h2 : Nat.Prime (p + 14)) : p = 3 := by
  have := hp.eq_one_or_self_of_dvd 3
  have := h1.eq_one_or_self_of_dvd 3
  have := h2.eq_one_or_self_of_dvd 3
  omega

theorem prime_eight_sq_add_one_eq_three (p : ℕ) (hp : Nat.Prime p) (h : Nat.Prime (8 * p ^ 2 + 1)) : p = 3 := by
  by_contra hne
  have h3 : ¬ 3 ∣ p := fun hd => hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
  have hdiv : 3 ∣ 8 * p ^ 2 + 1 := by
    have : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases this with h1 | h1 <;> simp [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h1]
  have h4 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h).mp hdiv
  nlinarith [hp.two_le]

theorem six_dvd_succ_of_twin_primes (p : ℕ) (hp : Nat.Prime p) (h2 : Nat.Prime (p + 2)) (h5 : 5 ≤ p) : 6 ∣ p + 1 := by
  have a : p % 2 = 1 := by
    by_contra h
    have hd : 2 ∣ p := by omega
    rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
  have b : p % 3 ≠ 0 := by
    intro h
    have hd : 3 ∣ p := by omega
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  have c : p % 3 ≠ 1 := by
    intro h
    have hd : 3 ∣ p + 2 := by omega
    rcases h2.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  omega

theorem prime_dvd_sq_add_one_imp (p n : ℕ) (hp : Nat.Prime p) (h : p ∣ n ^ 2 + 1) : p = 2 ∨ p % 4 = 1 := by
  haveI := Fact.mk hp
  have h0 : ((n ^ 2 + 1 : ℕ) : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p _).mpr h
  push_cast at h0
  have h3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp ⟨n, by linear_combination -h0⟩
  have := hp.eq_two_or_odd
  omega

theorem exists_prime_between_and_factorial_succ (n : ℕ) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ Nat.factorial n + 1 := by
  have hp : (Nat.factorial n + 1).minFac.Prime :=
    Nat.minFac_prime (by have := n.factorial_pos; omega)
  refine ⟨_, hp, ?_, Nat.minFac_le (by omega)⟩
  by_contra h
  exact hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right (Nat.dvd_factorial hp.pos (not_lt.mp h))).mp (Nat.minFac_dvd _)))

theorem coprime_factorial_succ_of_le (n k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ n) : Nat.Coprime (Nat.factorial n + 1) k := Nat.dvd_one.mp ((Nat.dvd_add_right ((Nat.gcd_dvd_right (n.factorial + 1) k).trans (Nat.dvd_factorial (by omega) hk))).mp (Nat.gcd_dvd_left _ _))

theorem gcd_sq_succ_sq_eq_one (n : ℕ) : Nat.gcd (n ^ 2) ((n + 1) ^ 2) = 1 := Nat.Coprime.pow 2 2 (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n))

theorem gcd_self_sq_add_one_eq_one (n : ℕ) : Nat.gcd n (n ^ 2 + 1) = 1 := Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_pow (Nat.gcd_dvd_left _ _) two_ne_zero)).mp (Nat.gcd_dvd_right _ _))

theorem gcd_two_mul_add_one_nine_mul_add_four (n : ℕ) : Nat.gcd (2 * n + 1) (9 * n + 4) = 1 := by
  have h : 9 * (2 * n + 1) = 2 * (9 * n + 4) + 1 := by ring
  have h2 := (Nat.gcd_dvd_left (2 * n + 1) (9 * n + 4)).mul_left 9
  rw [h] at h2
  exact Nat.dvd_one.mp ((Nat.dvd_add_right ((Nat.gcd_dvd_right _ _).mul_left 2)).mp h2)

theorem gcd_even_consecutive_eq_two (n : ℕ) : Nat.gcd (2 * n) (2 * n + 2) = 2 := by
  simpa [mul_add] using Nat.gcd_mul_left 2 n (n+1)

theorem gcd_add_sq_add_sq_dvd_two (a b : ℕ) (h : Nat.Coprime a b) : Nat.gcd (a + b) (a ^ 2 + b ^ 2) ∣ 2 := by
  have h1 := Nat.gcd_dvd_left (a + b) (a ^ 2 + b ^ 2)
  have h3 : Nat.gcd (a + b) (a ^ 2 + b ^ 2) ∣ 2 * (a * b) :=
    (Nat.dvd_add_right (Nat.gcd_dvd_right (a + b) (a ^ 2 + b ^ 2))).mp
      (by rw [show a ^ 2 + b ^ 2 + 2 * (a * b) = (a + b) ^ 2 by ring]; exact dvd_pow h1 two_ne_zero)
  exact (Nat.Coprime.mul_right (Nat.Coprime.coprime_dvd_left h1 (Nat.coprime_self_add_left.2 h.symm))
    (Nat.Coprime.coprime_dvd_left h1 (Nat.coprime_add_self_left.2 h))).dvd_of_dvd_mul_right h3

theorem lcm_self_succ_eq_mul (n : ℕ) : Nat.lcm n (n + 1) = n * (n + 1) := Nat.Coprime.lcm_eq_mul (by simp)

theorem int_gcd_eq_of_modEq (a b n : ℤ) (h : a ≡ b [ZMOD n]) : Int.gcd a n = Int.gcd b n := by rw [← Int.gcd_emod, h.eq, Int.gcd_emod]

theorem coprime_iff_exists_bezout (a b : ℕ) : Nat.Coprime a b ↔ ∃ x y : ℤ, (a : ℤ) * x + (b : ℤ) * y = 1 := ⟨fun h => let ⟨x, y, e⟩ := Nat.isCoprime_iff_coprime.2 h; ⟨x, y, by linarith⟩,
  fun ⟨x, y, e⟩ => Nat.isCoprime_iff_coprime.1 ⟨x, y, by linarith⟩⟩

theorem exists_inverse_iff_gcd_eq_one (a n : ℤ) : (∃ x : ℤ, a * x ≡ 1 [ZMOD n]) ↔ Int.gcd a n = 1 := by
  rw [← Int.isCoprime_iff_gcd_eq_one]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hx
    exact ⟨x, k, by linarith⟩
  · rintro ⟨u, v, huv⟩
    exact ⟨u, Int.modEq_iff_dvd.2 ⟨v, by linarith⟩⟩

theorem linear_congruence_solvable_iff (a b n : ℤ) : (∃ x : ℤ, a * x ≡ b [ZMOD n]) ↔ (Int.gcd a n : ℤ) ∣ b := by
  constructor
  · rintro ⟨x, hx⟩
    simpa using (dvd_add ((Int.gcd_dvd_right ..).trans (Int.modEq_iff_dvd.mp hx)) ((Int.gcd_dvd_left ..).mul_right x) : (Int.gcd a n : ℤ) ∣ b - a * x + a * x)
  · rintro ⟨k, hk⟩
    exact ⟨Int.gcdA a n * k, Int.modEq_iff_dvd.mpr ⟨Int.gcdB a n * k, by linear_combination hk + k * Int.gcd_eq_gcd_ab a n⟩⟩

theorem int_pow_prime_sub_one_modEq_one (p : ℕ) (hp : Nat.Prime p) (a : ℤ) (h : ¬ (p : ℤ) ∣ a) : a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ)] := Int.ModEq.pow_card_sub_one_eq_one hp ((Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp).irreducible).2 h).symm

theorem totient_two_mul_of_odd (n : ℕ) (h : Odd n) : Nat.totient (2 * n) = Nat.totient n := by
  rw [Nat.totient_mul (Nat.coprime_two_left.2 h), Nat.totient_two, one_mul]

theorem card_divisors_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : (Nat.divisors (p * q)).card = 4 := by
  rw [((Nat.coprime_primes hp hq).mpr h).card_divisors_mul, hp.divisors, hq.divisors,
    Finset.card_pair hp.one_lt.ne, Finset.card_pair hq.one_lt.ne]

theorem sum_divisors_prime_sq (p : ℕ) (hp : Nat.Prime p) : ∑ d ∈ Nat.divisors (p ^ 2), d = 1 + p + p ^ 2 := by
  simp [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ] <;> ring

theorem gcd_two_pow_sub_one_eq (a b : ℕ) : Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ Nat.gcd a b - 1 := Nat.pow_sub_one_gcd_pow_sub_one 2 a b

theorem add_dvd_odd_pow_add_pow (a b : ℤ) (n : ℕ) : a + b ∣ a ^ (2 * n + 1) + b ^ (2 * n + 1) := Odd.add_dvd_pow_add_pow a b (odd_two_mul_add_one n)

theorem sixtyfour_dvd_nine_pow_sub_eight_mul_sub_one (n : ℕ) : (64 : ℤ) ∣ 9 ^ n - 8 * (n : ℤ) - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨9*c + k, by push_cast; rw [pow_succ]; linarith⟩

theorem fourteen_dvd_three_pow_add_five_pow (n : ℕ) : (14 : ℤ) ∣ 3 ^ (4 * n + 2) + 5 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h : (3:ℤ)^(4*(k+1)+2) + 5^(2*(k+1)+1) = 25*(3^(4*k+2)+5^(2*k+1)) + 56*3^(4*k+2) := by ring
    omega

theorem coprime_two_pow_add_one_two_pow_sub_one (n : ℕ) (h : 1 ≤ n) : Nat.Coprime (2 ^ n + 1) (2 ^ n - 1) := by
  have h1 : 2 ^ n + 1 = 2 + (2 ^ n - 1) := by have := @Nat.one_le_two_pow n; omega
  rw [h1, Nat.coprime_add_self_left, Nat.coprime_two_left]
  exact Nat.Even.sub_odd Nat.one_le_two_pow (Nat.even_pow.2 ⟨even_two, by omega⟩) odd_one

theorem coprime_add_self_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a + b) a := Nat.coprime_self_add_left.2 h.symm

theorem int_dvd_of_sq_dvd_sq (a b : ℤ) (h : a ^ 2 ∣ b ^ 2) : a ∣ b := (Int.pow_dvd_pow_iff (by norm_num)).mp h

theorem no_int_solution_sq_eq_three_mul_sq_add_two : ¬ ∃ x y : ℤ, y ^ 2 = 3 * x ^ 2 + 2 := by
  rintro ⟨x, y, h⟩
  have h2 := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at h2
  generalize (y : ZMod 3) = a, (x : ZMod 3) = b at h2
  revert a b
  decide

theorem no_int_solution_sq_sub_seven_sq_eq_three : ¬ ∃ x y : ℤ, x ^ 2 - 7 * y ^ 2 = 3 := by
  rintro ⟨x, y, h⟩
  have h1 : x^2 % 7 = 3 := by omega
  have h2 : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
  rw [pow_two, Int.mul_emod] at h1
  rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 <;> simp [h2] at h1

theorem prime_of_prime_two_pow_sub_one (n : ℕ) (h : Nat.Prime (2 ^ n - 1)) : Nat.Prime n := (Nat.prime_of_pow_sub_one_prime (by rintro rfl; norm_num at h) h).2

theorem exists_two_pow_of_prime_two_pow_add_one (n : ℕ) (hn : n ≠ 0) (h : Nat.Prime (2 ^ n + 1)) : ∃ m : ℕ, n = 2 ^ m := Nat.pow_of_pow_add_prime one_lt_two hn h

theorem exists_prime_gt_modEq_one (n k : ℕ) (hk : k ≠ 0) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≡ 1 [MOD k] := Nat.exists_prime_gt_modEq_one n hk

theorem prime_iff_wilson_zmod (n : ℕ) (h : n ≠ 1) : Nat.Prime n ↔ (((n - 1).factorial : ℕ) : ZMod n) = -1 := Nat.prime_iff_fac_equiv_neg_one h

theorem exists_sum_two_squares_of_prime_mod_four_ne_three (p : ℕ) (hp : Nat.Prime p) (h : p % 4 ≠ 3) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := @Nat.Prime.sq_add_sq p ⟨hp⟩ h

theorem exists_sum_four_squares (n : ℕ) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n := Nat.sum_four_squares n

theorem nine_dvd_iff_nine_dvd_digit_sum (n : ℕ) : 9 ∣ n ↔ 9 ∣ (Nat.digits 10 n).sum := Nat.nine_dvd_iff n

theorem five_dvd_iff_last_digit (n : ℕ) : 5 ∣ n ↔ n % 10 = 0 ∨ n % 10 = 5 := by
  omega

theorem padicValNat_factorial_legendre (p n b : ℕ) [hp : Fact p.Prime] (hnb : Nat.log p n < b) : padicValNat p (Nat.factorial n) = ∑ i ∈ Finset.Ico 1 b, n / p ^ i := by
  first
  | (have h := Nat.Prime.emultiplicity_factorial hp.out hnb
     have h2 := padicValNat_eq_emultiplicity (p := p) (n := n.factorial) (Nat.factorial_pos n)
     rw [h] at h2
     exact_mod_cast h2)
  | (simpa [padicValNat] using padicValNat_factorial hnb)
  | (rw [padicValNat_def' hp.out.ne_one (Nat.factorial_pos n)]
     exact padicValNat_factorial hnb)

theorem squarefree_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Squarefree (p * q) := Nat.squarefree_mul_iff.mpr ⟨(Nat.coprime_primes hp hq).mpr h, hp.squarefree, hq.squarefree⟩

theorem sum_divisors_mul_of_coprime (m n : ℕ) (h : Nat.Coprime m n) : ∑ d ∈ Nat.divisors (m * n), d = (∑ d ∈ Nat.divisors m, d) * (∑ d ∈ Nat.divisors n, d) := by
  simpa [ArithmeticFunction.sigma_one_apply] using (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h

theorem sum_totient_divisors_eq (n : ℕ) : ∑ d ∈ Nat.divisors n, Nat.totient d = n := Nat.sum_totient n

theorem totient_lt_self_of_one_lt (n : ℕ) (h : 1 < n) : Nat.totient n < n := Nat.totient_lt n h

theorem totient_prime_sq (p : ℕ) (hp : Nat.Prime p) : Nat.totient (p ^ 2) = p * (p - 1) := by simpa using Nat.totient_prime_pow_succ hp 1

theorem totient_two_pow (n : ℕ) (h : 0 < n) : Nat.totient (2 ^ n) = 2 ^ (n - 1) := by simp [Nat.totient_prime_pow Nat.prime_two h]

theorem modEq_and_modEq_iff_modEq_mul_of_coprime (a b m n : ℕ) (h : Nat.Coprime m n) : (a ≡ b [MOD m] ∧ a ≡ b [MOD n]) ↔ a ≡ b [MOD m * n] := Nat.modEq_and_modEq_iff_modEq_mul h

theorem zmod_isUnit_iff_coprime (a n : ℕ) : IsUnit (a : ZMod n) ↔ Nat.Coprime a n := ZMod.isUnit_iff_coprime a n

theorem card_units_zmod_eq_totient (n : ℕ) [NeZero n] : Fintype.card (ZMod n)ˣ = Nat.totient n := ZMod.card_units_eq_totient n

theorem two_pow_hundred_mod_seven : 2 ^ 100 % 7 = 2 := rfl

theorem seven_pow_2024_mod_ten : 7 ^ 2024 % 10 = 1 := by decide +kernel

theorem gcd_1071_462 : Nat.gcd 1071 462 = 21 := rfl

theorem two_pow_sub_one_dvd_of_dvd (a b : ℕ) (h : a ∣ b) : 2 ^ a - 1 ∣ 2 ^ b - 1 := by
  obtain ⟨k, rfl⟩ := h
  simpa [pow_mul] using Nat.sub_dvd_pow_sub_pow (2^a) 1 k

theorem prime_cube_sub_one_eq_two (n : ℕ) (h : Nat.Prime (n ^ 3 - 1)) : n = 2 := by
  rcases n with _|_|m
  · norm_num at h
  · norm_num at h
  · have key : (m+1+1)^3 - 1 = (m+1)*((m+1+1)^2+(m+1+1)+1) := by
      have : (m+1+1)^3 = (m+1)*((m+1+1)^2+(m+1+1)+1) + 1 := by ring
      rw [this, Nat.add_sub_cancel]
    rw [key, Nat.prime_mul_iff] at h
    rcases h with h1 | h1
    · exfalso
      nlinarith [h1.2, sq_nonneg (m+1+1)]
    · have := h1.2
      omega

theorem prime_sq_mod_twelve (p : ℕ) (hp : Nat.Prime p) (h : 5 ≤ p) : p ^ 2 % 12 = 1 := by
  have h2 : ¬ 2 ∣ p := fun hd => by have := hp.eq_one_or_self_of_dvd 2 hd; omega
  have h3 : ¬ 3 ∣ p := fun hd => by have := hp.eq_one_or_self_of_dvd 3 hd; omega
  rw [Nat.pow_mod]
  rcases (by omega : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11) with h | h | h | h <;> simp [h]

theorem prime_two_mul_add_one_four_mul_add_one_eq_three (p : ℕ) (hp : Nat.Prime p) (h1 : Nat.Prime (2 * p + 1)) (h2 : Nat.Prime (4 * p + 1)) : p = 3 := by
  have h2le := hp.two_le
  have : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases this with h | h | h
  · have := hp.eq_one_or_self_of_dvd 3 (by omega)
    omega
  · have := h1.eq_one_or_self_of_dvd 3 (by omega)
    omega
  · have := h2.eq_one_or_self_of_dvd 3 (by omega)
    omega

theorem not_prime_pow_four_add_sq_add_one (n : ℕ) (h : 2 ≤ n) : ¬ Nat.Prime (n ^ 4 + n ^ 2 + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show (m + 2) ^ 4 + (m + 2) ^ 2 + 1 = (m ^ 2 + 3 * m + 3) * (m ^ 2 + 5 * m + 7) by ring, Nat.prime_mul_iff]
  rintro (⟨_, h⟩ | ⟨_, h⟩) <;> omega

theorem exists_five_seven_representation (n : ℕ) (h : 24 ≤ n) : ∃ a b : ℕ, n = 5 * a + 7 * b := ⟨(n - 7 * (3 * n % 5)) / 5, 3 * n % 5, by omega⟩

theorem no_five_seven_representation_of_twentythree : ¬ ∃ a b : ℕ, 5 * a + 7 * b = 23 := by simp; omega

theorem eight_dvd_odd_sq_add_odd_sq_sub_two (a b : ℤ) (ha : Odd a) (hb : Odd b) : (8 : ℤ) ∣ a ^ 2 + b ^ 2 - 2 := by
  obtain ⟨m, rfl⟩ := ha
  obtain ⟨n, rfl⟩ := hb
  rcases Int.even_mul_succ_self m with ⟨r, hr⟩
  rcases Int.even_mul_succ_self n with ⟨s, hs⟩
  use r + s
  nlinarith

theorem twentyfour_dvd_odd_cube_sub_self (n : ℤ) (h : Odd n) : (24 : ℤ) ∣ n ^ 3 - n := by
  obtain ⟨k, rfl⟩ := h
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).1
  push_cast
  generalize (k : ZMod 24) = a
  revert a
  decide

theorem pow_twelve_modEq_one_mod_ninety_one (n : ℕ) (h : Nat.Coprime n 91) : n ^ 12 ≡ 1 [MOD 91] := (Nat.pow_mod n 12 91).trans ((by decide +kernel : ∀ r < 91, Nat.Coprime r 91 → r ^ 12 % 91 = 1) _ (Nat.mod_lt _ (by norm_num)) ((Nat.gcd_rec 91 n).symm.trans ((Nat.gcd_comm _ _).trans h)))

theorem gcd_pow_pow_same_base (a m n : ℕ) : Nat.gcd (a ^ m) (a ^ n) = a ^ (min m n) := by
  rcases le_total m n with h | h <;> simp [h, min_eq_left, min_eq_right, Nat.gcd_eq_left, Nat.gcd_eq_right, pow_dvd_pow]

theorem prime_dvd_both_of_dvd_sum_two_squares_mod_four_three (p a b : ℕ) (hp : Nat.Prime p) (h4 : p % 4 = 3) (h : p ∣ a ^ 2 + b ^ 2) : p ∣ a ∧ p ∣ b := by
  haveI := Fact.mk hp
  have key : ∀ x y : ℕ, p ∣ x^2 + y^2 → p ∣ x := by
    intro x y hxy
    by_contra hx
    have hx' : (x : ZMod p) ≠ 0 := mt (CharP.cast_eq_zero_iff (ZMod p) p x).mp hx
    have h0 : (x : ZMod p)^2 + (y : ZMod p)^2 = 0 := by
      exact_mod_cast (CharP.cast_eq_zero_iff (ZMod p) p _).mpr hxy
    have hsq : IsSquare (-1 : ZMod p) := by
      refine ⟨(y : ZMod p) / x, ?_⟩
      field_simp
      first
        | linear_combination (-1 : ZMod p) * h0
        | linear_combination h0
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) h4
  exact ⟨key a b h, key b a (by rwa [add_comm])⟩

theorem not_sum_two_squares_of_mod_four_eq_three (n : ℕ) (h : n % 4 = 3) : ¬ ∃ a b : ℕ, a ^ 2 + b ^ 2 = n := by
  rintro ⟨a, b, rfl⟩
  rw [Nat.add_mod, Nat.pow_mod a, Nat.pow_mod b] at h
  rcases (by omega : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3) with ha | ha | ha | ha <;>
  rcases (by omega : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3) with hb | hb | hb | hb <;>
    norm_num [ha, hb] at h

theorem exists_dvd_sq_add_one_of_prime_mod_four_one (p : ℕ) (hp : Nat.Prime p) (h : p % 4 = 1) : ∃ x : ℤ, (p : ℤ) ∣ x ^ 2 + 1 := by
  haveI := Fact.mk hp
  obtain ⟨y, hy⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p % 4 ≠ 3)
  refine ⟨(y.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast [ZMod.natCast_zmod_val]
  linear_combination -hy

theorem isSquare_two_zmod_iff (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : IsSquare (2 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 7 := ZMod.exists_sq_eq_two_iff hp

theorem euler_criterion_zmod (p : ℕ) [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) : IsSquare a ↔ a ^ (p / 2) = 1 := ZMod.euler_criterion p ha

theorem exists_prime_between_n_and_two_mul (n : ℕ) (h : 0 < n) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ 2 * n := Nat.exists_prime_lt_and_le_two_mul n h.ne'

theorem six_hundred_forty_one_dvd_fermat_five : 641 ∣ 2 ^ 32 + 1 := by
  norm_num

theorem int_cube_mod_four (n : ℤ) : n ^ 3 % 4 = 0 ∨ n ^ 3 % 4 = 1 ∨ n ^ 3 % 4 = 3 := by
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h <;> simp [pow_succ, Int.mul_emod, h]

theorem int_sq_mod_seven (n : ℤ) : n ^ 2 % 7 = 0 ∨ n ^ 2 % 7 = 1 ∨ n ^ 2 % 7 = 2 ∨ n ^ 2 % 7 = 4 := by
  rw [pow_two, Int.mul_emod]
  have : 0 ≤ n % 7 := by omega
  have : n % 7 < 7 := by omega
  interval_cases n % 7 <;> omega

theorem int_fourth_pow_mod_three (n : ℤ) : n ^ 4 % 3 = 0 ∨ n ^ 4 % 3 = 1 := by
  have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h3 with h | h | h <;> simp [pow_succ, Int.mul_emod, h]

theorem prime_mod_four_of_ne_two (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : p % 4 = 1 ∨ p % 4 = 3 := by have := hp.eq_two_or_odd; omega

theorem prime_mod_ten_of_ne_two_five (p : ℕ) (hp : Nat.Prime p) (h2 : p ≠ 2) (h5 : p ≠ 5) : p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9 := by
  have := hp.eq_one_or_self_of_dvd 2
  have := hp.eq_one_or_self_of_dvd 5
  omega

theorem prime_eq_two_of_odd_sum (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : Odd (p + q)) : p = 2 ∨ q = 2 := by
  rcases hp.eq_two_or_odd' with h1 | h1
  · exact .inl h1
  rcases hq.eq_two_or_odd' with h2 | h2
  · exact .inr h2
  exact (Nat.not_even_iff_odd.2 h (h1.add_odd h2)).elim

theorem prime_dvd_choose_self_of_pos_lt (p k : ℕ) (hp : Nat.Prime p) (hk : 0 < k) (hkp : k < p) : p ∣ Nat.choose p k := hp.dvd_choose_self hk.ne' hkp

theorem prime_dvd_add_of_dvd_pow_add_pow (p a b : ℕ) (hp : Nat.Prime p) (h : p ∣ a ^ p + b ^ p) : p ∣ a + b := by
  haveI := Fact.mk hp
  rw [← ZMod.natCast_eq_zero_iff] at h ⊢
  push_cast at h ⊢
  rwa [ZMod.pow_card, ZMod.pow_card] at h

theorem sq_eq_sq_add_prime_imp (a b p : ℕ) (hp : Nat.Prime p) (h : a ^ 2 = b ^ 2 + p) : a = b + 1 ∧ p = 2 * b + 1 := by
  have hlt : b < a := by
    by_contra hc
    nlinarith [hp.pos, Nat.mul_le_mul (not_lt.1 hc) (not_lt.1 hc)]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have hk : p = (d+1)*(2*b+d+1) := by nlinarith [h]
  rcases hp.eq_one_or_self_of_dvd (d+1) ⟨_, hk⟩ with h1 | h1
  · have hd : d = 0 := by omega
    subst hd
    constructor <;> nlinarith [hk]
  · nlinarith [hp.one_lt]

theorem eq_two_of_prime_pow_sub_one (a n : ℕ) (hn : 2 ≤ n) (h : Nat.Prime (a ^ n - 1)) : a = 2 := by
  have ha : 0 < a := Nat.pos_of_ne_zero (by
    rintro rfl
    simp [zero_pow (by omega : n ≠ 0), Nat.not_prime_zero] at h)
  have h1 : a - 1 ∣ a ^ n - 1 := by
    have e : 1 ≡ a [MOD a - 1] := (Nat.modEq_iff_dvd' (by omega)).mpr dvd_rfl
    have hle : 1 ^ n ≤ a ^ n := Nat.pow_le_pow_left (by omega) n
    have := (Nat.modEq_iff_dvd' hle).mp (e.pow n)
    rwa [one_pow] at this
  rcases (Nat.dvd_prime h).mp h1 with h2 | h2
  · omega
  · have := h.two_le
    have : a ^ 2 ≤ a ^ n := Nat.pow_le_pow_right (by omega) hn
    have : a ^ n = a := by omega
    have : 3 ≤ a := by omega
    nlinarith

theorem exists_prime_dvd_sq_le_of_not_prime (n : ℕ) (h2 : 2 ≤ n) (h : ¬ Nat.Prime n) : ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ p ^ 2 ≤ n := ⟨n.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd n, Nat.minFac_sq_le_self (by omega) h⟩

theorem coprime_iff_forall_prime_dvd_not_dvd (a b : ℕ) : Nat.Coprime a b ↔ ∀ p : ℕ, Nat.Prime p → p ∣ a → ¬ p ∣ b := ⟨fun h p hp ha hb => hp.not_dvd_one (Nat.Coprime.gcd_eq_one h ▸ Nat.dvd_gcd ha hb), Nat.coprime_of_dvd⟩

theorem coprime_pow_succ_pow (n a b : ℕ) : Nat.Coprime (n ^ a) ((n + 1) ^ b) := Nat.Coprime.pow a b (by first | simp | exact Nat.coprime_self_add_right.2 (Nat.coprime_one_right n))

theorem gcd_three_mul_add_two_five_mul_add_three (n : ℕ) : Nat.gcd (3 * n + 2) (5 * n + 3) = 1 := by
  have h3 := (Nat.gcd_dvd_left (3*n+2) (5*n+3)).mul_left 5
  rw [show 5*(3*n+2) = 3*(5*n+3)+1 by ring] at h3
  exact Nat.dvd_one.mp ((Nat.dvd_add_right ((Nat.gcd_dvd_right _ _).mul_left 3)).mp h3)

theorem gcd_two_pow_add_one_two_pow_add_three (n : ℕ) (h : 1 ≤ n) : Nat.gcd (2 ^ n + 1) (2 ^ n + 3) = 1 := by
  have h4 : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  rw [show 2 ^ n + 3 = 2 ^ n + 1 + 2 by ring, Nat.gcd_self_add_right, Nat.gcd_comm, Nat.gcd_rec,
    show (2 ^ n + 1) % 2 = 1 by omega, Nat.gcd_one_left]

theorem int_gcd_add_mul_self (a b k : ℤ) : Int.gcd (a + k * b) b = Int.gcd a b := Int.gcd_add_mul_right_left b a k

theorem exists_coprime_factor_gcd (a b : ℕ) (h : 0 < Nat.gcd a b) : ∃ a' b' : ℕ, Nat.Coprime a' b' ∧ a = a' * Nat.gcd a b ∧ b = b' * Nat.gcd a b := ⟨_, _, Nat.coprime_div_gcd_div_gcd h, (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm, (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm⟩

theorem exists_unique_crt_lt_mul (m n a b : ℕ) (h : Nat.Coprime m n) (hm : 0 < m) (hn : 0 < n) : ∃! x : ℕ, x < m * n ∧ x ≡ a [MOD m] ∧ x ≡ b [MOD n] := by
  have hlt := Nat.chineseRemainder_lt_mul h a b hm.ne' hn.ne'
  have hp := (Nat.chineseRemainder h a b).2
  generalize ((Nat.chineseRemainder h a b : {k // k ≡ a [MOD m] ∧ k ≡ b [MOD n]}) : ℕ) = x at hlt hp
  refine ⟨x, ⟨hlt, hp⟩, fun y ⟨hy, h1, h2⟩ => ?_⟩
  have h3 := (Nat.modEq_and_modEq_iff_modEq_mul h).1 ⟨h1.trans hp.1.symm, h2.trans hp.2.symm⟩
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hlt] at h3

theorem pow_modEq_pow_mod_totient (a n k : ℕ) (h : Nat.Coprime a n) : a ^ k ≡ a ^ (k % Nat.totient n) [MOD n] := by
  conv_lhs => rw [← Nat.div_add_mod k (Nat.totient n), pow_add, pow_mul]
  simpa using ((Nat.ModEq.pow_totient h).pow (k / Nat.totient n)).mul_right (a ^ (k % Nat.totient n))

theorem sum_divisors_prime_pow_eq_sum_range (p k : ℕ) (hp : Nat.Prime p) : ∑ d ∈ Nat.divisors (p ^ k), d = ∑ i ∈ Finset.range (k + 1), p ^ i := Nat.sum_divisors_prime_pow hp

theorem card_divisors_mul_of_coprime (m n : ℕ) (h : Nat.Coprime m n) : (Nat.divisors (m * n)).card = (Nat.divisors m).card * (Nat.divisors n).card := h.card_divisors_mul

theorem sum_properDivisors_prime (p : ℕ) (hp : Nat.Prime p) : ∑ i ∈ Nat.properDivisors p, i = 1 := by simp [hp.properDivisors]

theorem totient_two_mul_of_two_dvd (n : ℕ) (h : 2 ∣ n) : Nat.totient (2 * n) = 2 * Nat.totient n := Nat.totient_mul_of_dvd h

theorem totient_eq_self_sub_one_iff_prime (n : ℕ) (h : 2 ≤ n) : Nat.totient n = n - 1 ↔ Nat.Prime n := Nat.totient_eq_iff_prime (by omega)

theorem totient_eq_one_iff_eq_one_or_two (n : ℕ) : Nat.totient n = 1 ↔ n = 1 ∨ n = 2 := Nat.totient_eq_one_iff

theorem two_dvd_totient_of_two_lt (n : ℕ) (h : 2 < n) : 2 ∣ Nat.totient n := (Nat.totient_even h).two_dvd

theorem three_dvd_iff_three_dvd_digit_sum (n : ℕ) : 3 ∣ n ↔ 3 ∣ (Nat.digits 10 n).sum := n.three_dvd_iff

theorem eleven_dvd_iff_alternating_digit_sum (n : ℕ) : 11 ∣ n ↔ (11 : ℤ) ∣ (((Nat.digits 10 n).map (fun d : ℕ => (d : ℤ))).alternatingSum) := Nat.eleven_dvd_iff

theorem two_dvd_iff_last_digit_even (n : ℕ) : 2 ∣ n ↔ (n % 10 = 0 ∨ n % 10 = 2 ∨ n % 10 = 4 ∨ n % 10 = 6 ∨ n % 10 = 8) := by omega

theorem modEq_three_digit_sum (n : ℕ) : n ≡ (Nat.digits 10 n).sum [MOD 3] := Nat.modEq_three_digits_sum n

theorem factorial_dvd_prod_consecutive (n k : ℕ) : Nat.factorial k ∣ ∏ i ∈ Finset.range k, (n + 1 + i) := Nat.ascFactorial_eq_prod_range (n+1) k ▸ Nat.factorial_dvd_ascFactorial (n+1) k

theorem exists_sq_mul_squarefree_decomposition (n : ℕ) : ∃ a b : ℕ, b ^ 2 * a = n ∧ Squarefree a := Nat.sq_mul_squarefree n

theorem sq_dvd_succ_pow_sub_one (n : ℕ) : (n : ℤ) ^ 2 ∣ ((n : ℤ) + 1) ^ n - 1 := by
  have key : ∀ k : ℕ, (n:ℤ)^2 ∣ ((n:ℤ)+1)^k - 1 - (k:ℤ)*n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      convert dvd_add (dvd_mul_of_dvd_right ih ((n:ℤ)+1)) (dvd_mul_left ((n:ℤ)^2) (k:ℤ)) using 1
      push_cast; ring
  convert dvd_add (key n) (dvd_refl ((n:ℤ)^2)) using 1
  ring

theorem no_int_sq_add_sq_eq_twentyone : ¬ ∃ x y : ℤ, x ^ 2 + y ^ 2 = 21 := by
  rintro ⟨x, y, h⟩
  have hx1 : x ≤ 4 := by nlinarith [sq_nonneg y]
  have hx2 : -4 ≤ x := by nlinarith [sq_nonneg y]
  have hy1 : y ≤ 4 := by nlinarith [sq_nonneg x]
  have hy2 : -4 ≤ y := by nlinarith [sq_nonneg x]
  interval_cases x <;> interval_cases y <;> norm_num at h

theorem no_int_sq_modEq_two_mod_five : ¬ ∃ x : ℤ, x ^ 2 ≡ 2 [ZMOD 5] := by
  rintro ⟨x, hx⟩
  obtain h | h | h | h | h : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := (by omega) <;> simp [Int.ModEq, pow_two, Int.mul_emod, h] at hx

theorem zmod_sq_eq_one_iff (p : ℕ) [Fact p.Prime] (x : ZMod p) : x ^ 2 = 1 ↔ x = 1 ∨ x = -1 := by rw [sq, mul_self_eq_one_iff]

theorem hundred_twenty_dvd_five_consecutive_product (n : ℕ) : 120 ∣ n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
  have := Nat.factorial_dvd_ascFactorial n 5
  simp [Nat.ascFactorial_succ, Nat.factorial] at this
  convert this using 1 <;> ring

theorem six_dvd_cube_add_five_mul (n : ℤ) : (6 : ℤ) ∣ n ^ 3 + 5 * n := (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 3 + 5 * n) 6).mp (by push_cast; exact (by decide : ∀ x : ZMod 6, x ^ 3 + 5 * x = 0) _)

theorem modEq_of_mul_modEq_mul_coprime (a b c n : ℕ) (h : Nat.Coprime c n) (hab : c * a ≡ c * b [MOD n]) : a ≡ b [MOD n] := hab.cancel_left_of_coprime h.symm

theorem two_pow_mod_nine_mem (n : ℕ) : 2 ^ n % 9 = 1 ∨ 2 ^ n % 9 = 2 ∨ 2 ^ n % 9 = 4 ∨ 2 ^ n % 9 = 5 ∨ 2 ^ n % 9 = 7 ∨ 2 ^ n % 9 = 8 := by
  induction n <;> simp [pow_succ] at * <;> omega

theorem coprime_fib_succ (n : ℕ) : Nat.Coprime (Nat.fib n) (Nat.fib (n + 1)) := Nat.fib_coprime_fib_succ n

theorem fib_dvd_fib_mul (m n : ℕ) : Nat.fib m ∣ Nat.fib (m * n) := Nat.fib_dvd _ _ (dvd_mul_right m n)

theorem two_dvd_central_binom (n : ℕ) (h : 1 ≤ n) : 2 ∣ Nat.choose (2 * n) n := Nat.two_dvd_centralBinom_of_one_le h

theorem prime_dvd_factorial_iff_le (p n : ℕ) (hp : Nat.Prime p) : p ∣ Nat.factorial n ↔ p ≤ n := hp.dvd_factorial

theorem exists_sq_add_sq_eq_mul_of_sq_add_sq (a b c d : ℕ) : ∃ x y : ℕ, (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = x ^ 2 + y ^ 2 := by
  refine ⟨((a:ℤ)*c - b*d).natAbs, a*d + b*c, ?_⟩
  zify
  simp only [sq_abs, Int.natAbs_sq]
  ring

theorem four_dvd_sq_iff_two_dvd (n : ℤ) : (4 : ℤ) ∣ n ^ 2 ↔ (2 : ℤ) ∣ n := by
  constructor
  · intro h
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k, by ring⟩
    · obtain ⟨c, hc⟩ := h
      have : (2*k+1)^2 = 4*(k*k+k)+1 := by ring
      omega
  · rintro ⟨k, rfl⟩
    exact ⟨k^2, by ring⟩

theorem int_sq_mod_three_of_not_dvd (n : ℤ) (h : ¬ (3 : ℤ) ∣ n) : n ^ 2 % 3 = 1 := by
  have : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases this with h2 | h2 <;> rw [pow_two, Int.mul_emod, h2] <;> norm_num

theorem three_dvd_sq_iff_three_dvd (n : ℤ) : (3 : ℤ) ∣ n ^ 2 ↔ (3 : ℤ) ∣ n := ⟨Int.prime_three.dvd_of_dvd_pow, (dvd_pow · two_ne_zero)⟩

theorem three_dvd_sq_sub_one_of_not_dvd (n : ℤ) (h : ¬ (3 : ℤ) ∣ n) : (3 : ℤ) ∣ n ^ 2 - 1 := by
  have h3 : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h3 with h | h <;> simp [Int.dvd_iff_emod_eq_zero, Int.sub_emod, pow_two, Int.mul_emod, h]

theorem five_dvd_fourth_pow_sub_one_of_not_dvd (n : ℤ) (h : ¬ (5 : ℤ) ∣ n) : (5 : ℤ) ∣ n ^ 4 - 1 := by
  have h1 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd n 5).mp h
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
  push_cast
  generalize (n : ZMod 5) = x at *
  revert x
  decide

theorem thirteen_dvd_four_pow_add_three_pow (n : ℕ) : 13 ∣ 4 ^ (2 * n + 1) + 3 ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 4 ^ (2 * (n + 1) + 1) + 3 ^ (n + 1 + 2) = 3 * (4 ^ (2 * n + 1) + 3 ^ (n + 2)) + 13 * 4 ^ (2 * n + 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_right ih 3) (dvd_mul_right 13 _)

theorem five_dvd_two_pow_four_mul_add_two_add_one (n : ℕ) : 5 ∣ 2 ^ (4 * n + 2) + 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 4*(n+1)+2 = 4*n+2+4 by ring, pow_add]
    omega

theorem prime_dvd_pow_imp_pow_dvd_pow (p a n : ℕ) (hp : Nat.Prime p) (h : p ∣ a ^ n) : p ^ n ∣ a ^ n := pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) n

theorem coprime_of_mul_modEq_one (a b n : ℕ) (h : a * b ≡ 1 [MOD n]) : Nat.Coprime a n := Nat.coprime_of_mul_modEq_one b h

theorem prime_dvd_central_binom_of_lt_le (p n : ℕ) (hp : Nat.Prime p) (h1 : n < p) (h2 : p ≤ 2 * n) : p ∣ Nat.choose (2 * n) n := hp.dvd_choose h1 (by omega) h2

theorem prime_dvd_int_sq_sub_sq (p : ℕ) (hp : Nat.Prime p) (a b : ℤ) (h : (p : ℤ) ∣ a ^ 2 - b ^ 2) : (p : ℤ) ∣ a - b ∨ (p : ℤ) ∣ a + b := (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd (by rwa [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring] at h)

theorem divisors_twelve : Nat.divisors 12 = {1, 2, 3, 4, 6, 12} := rfl

theorem perfect_six : Nat.Perfect 6 := ⟨by decide, by norm_num⟩

theorem twelve_abundant : 12 < ∑ i ∈ Nat.properDivisors 12, i := by decide

theorem amicable_220_284 : (∑ i ∈ Nat.properDivisors 220, i = 284) ∧ (∑ i ∈ Nat.properDivisors 284, i = 220) := by
  constructor <;> first
      | decide
      | rfl
      | simp [Nat.properDivisors]

theorem card_divisors_sixty : (Nat.divisors 60).card = 12 := by decide

theorem totient_thirty_six : Nat.totient 36 = 12 := by
  rw [show 36 = 2^2*3^2 by rfl, Nat.totient_mul (by norm_num), Nat.totient_prime_pow Nat.prime_two two_pos, Nat.totient_prime_pow Nat.prime_three two_pos]
  norm_num

theorem prime_one_thousand_nine : Nat.Prime 1009 := by norm_num

theorem not_prime_one_thousand_one : ¬ Nat.Prime 1001 := by
  norm_num

theorem squarefree_thirty : Squarefree 30 := by
  intro x hx
  have : x ≤ 5 := by nlinarith [Nat.le_of_dvd (by norm_num) hx]
  interval_cases x <;> first | exact isUnit_one | (exfalso; revert hx; decide)

theorem gcd_2024_1024 : Nat.gcd 2024 1024 = 8 := rfl

theorem lcm_twelve_eighteen : Nat.lcm 12 18 = 36 := rfl

theorem exists_bezout_240_46 : ∃ x y : ℤ, 240 * x + 46 * y = 2 := ⟨-9, 47, rfl⟩

theorem exists_inverse_seven_mod_twenty_six : ∃ x : ℕ, x < 26 ∧ 7 * x % 26 = 1 := ⟨15, by decide⟩

theorem int_modEq_three_mul_iff (x : ℤ) : 3 * x ≡ 4 [ZMOD 7] ↔ x ≡ 6 [ZMOD 7] := by
  unfold Int.ModEq
  omega

theorem five_mul_mod_eleven_iff (x : ℕ) : 5 * x % 11 = 3 ↔ x % 11 = 5 := by
  omega

theorem crt_mod_four_seven (x : ℕ) (h4 : x % 4 = 3) (h7 : x % 7 = 4) : x % 28 = 11 := by
  omega

theorem no_int_solution_sq_sub_five_sq_eq_two : ¬ ∃ x y : ℤ, x ^ 2 - 5 * y ^ 2 = 2 := by
  rintro ⟨x, y, h⟩
  have := congrArg (Int.cast : ℤ → ZMod 5) h
  push_cast at this
  exact (by decide : ∀ a b : ZMod 5, a^2 - 5*b^2 ≠ 2) _ _ this

theorem prime_triple_p_add_four_add_eight (p : ℕ) (hp : Nat.Prime p) (h4 : Nat.Prime (p + 4)) (h8 : Nat.Prime (p + 8)) : p = 3 := by
  have := hp.eq_one_or_self_of_dvd 3
  have := h4.eq_one_or_self_of_dvd 3
  have := h8.eq_one_or_self_of_dvd 3
  omega

theorem prime_fourth_pow_sub_one_dvd_240 (p : ℕ) (hp : Nat.Prime p) (h : 7 ≤ p) : 240 ∣ p ^ 4 - 1 := by
  have h2 : p % 2 ≠ 0 := fun h0 => by
    have := hp.eq_one_or_self_of_dvd 2 (by omega); omega
  have h3 : p % 3 ≠ 0 := fun h0 => by
    have := hp.eq_one_or_self_of_dvd 3 (by omega); omega
  have h5 : p % 5 ≠ 0 := fun h0 => by
    have := hp.eq_one_or_self_of_dvd 5 (by omega); omega
  have aux : ∀ r : ℕ, r < 240 → r % 2 ≠ 0 → r % 3 ≠ 0 → r % 5 ≠ 0 → r ^ 4 % 240 = 1 := by
    intro r hr a b c
    interval_cases r <;> omega
  have key : p ^ 4 % 240 = 1 := by
    rw [Nat.pow_mod]
    apply aux <;> omega
  have := Nat.one_le_pow 4 p hp.pos
  omega

theorem seven_dvd_two_pow_sub_one_iff (n : ℕ) : 7 ∣ 2 ^ n - 1 ↔ 3 ∣ n := by
  have h8 : (2^3)^(n/3) % 7 = 1 := by
    rw [Nat.pow_mod]; norm_num
  have h1 : 2^n % 7 = 2^(n%3) % 7 := by
    conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul]
    rw [Nat.mul_mod, h8]
    simp
  have hpos : 1 ≤ 2^n := Nat.one_le_two_pow
  generalize hx : 2^n = x at *
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;> rw [h] at h1 <;> omega

theorem nine_dvd_two_digit_reverse_sub (a b : ℤ) : (9 : ℤ) ∣ (10 * a + b) - (10 * b + a) := by omega

theorem ninety_nine_dvd_three_digit_reverse_sub (a b c : ℤ) : (99 : ℤ) ∣ (100 * a + 10 * b + c) - (100 * c + 10 * b + a) := ⟨a - c, by ring⟩

theorem exists_sq_eq_four_consecutive_product_add_one (n : ℕ) : ∃ k : ℕ, n * (n + 1) * (n + 2) * (n + 3) + 1 = k ^ 2 := ⟨n ^ 2 + 3 * n + 1, by ring⟩

theorem gcd_sq_add_one_succ_dvd_two (n : ℕ) : Nat.gcd (n ^ 2 + 1) (n + 1) ∣ 2 := by
  have h1 := Nat.gcd_dvd_left (n ^ 2 + 1) (n + 1)
  have h2 := Nat.gcd_dvd_right (n ^ 2 + 1) (n + 1)
  refine (Nat.dvd_add_right (h2.mul_right (n + 1))).mp ?_
  have e : (n + 1) * (n + 1) + 2 = n ^ 2 + 1 + 2 * (n + 1) := by ring
  rw [e]
  exact dvd_add h1 (h2.mul_left 2)

theorem prime_eq_of_dvd_prime_pow (p q k : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ∣ q ^ k) : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow h)

theorem prime_mod_three_of_ne_three (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 3) : p % 3 = 1 ∨ p % 3 = 2 := by
  by_contra h'
  have := (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero (by omega : p % 3 = 0))
  omega

theorem prime_mod_eight_of_ne_two (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
  have := hp.eq_two_or_odd
  omega

theorem prime_dvd_two_pow_pred_sub_one (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : p ∣ 2 ^ (p - 1) - 1 := by
  have := (Nat.ModEq.pow_totient ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm h))).symm
  rw [Nat.totient_prime hp] at this
  exact (Nat.modEq_iff_dvd' Nat.one_le_two_pow).1 this

theorem prime_dvd_factorial_pred_add_one (p : ℕ) (hp : Nat.Prime p) : p ∣ Nat.factorial (p - 1) + 1 := by
  haveI := Fact.mk hp
  rw [← ZMod.natCast_eq_zero_iff]
  simp [ZMod.wilsons_lemma]

theorem int_modEq_of_mul_modEq_mul_gcd_one (a b c n : ℤ) (h : Int.gcd c n = 1) (hab : a * c ≡ b * c [ZMOD n]) : a ≡ b [ZMOD n] := Int.modEq_iff_dvd.mpr ((Int.isCoprime_iff_gcd_eq_one.mpr h).symm.dvd_of_dvd_mul_right (by rw [sub_mul]; exact hab.dvd))

theorem sum_divisors_two_pow (n : ℕ) : ∑ d ∈ Nat.divisors (2 ^ n), d = 2 ^ (n + 1) - 1 := by
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ 2 (k + 1)]
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    omega

theorem prime_cube_add_one_eq_one (n : ℕ) (h : Nat.Prime (n ^ 3 + 1)) : n = 1 := by
  rcases n with _ | _ | m
  · norm_num at h
  · rfl
  · rw [show (m+1+1)^3+1 = (m+3)*(m^2+3*m+3) by ring, Nat.prime_mul_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega

theorem twentyfive_dvd_iff_twentyfive_dvd_mod_hundred (n : ℕ) : 25 ∣ n ↔ 25 ∣ n % 100 := by
  omega

theorem sixteen_dvd_iff_sixteen_dvd_mod_ten_thousand (n : ℕ) : 16 ∣ n ↔ 16 ∣ n % 10000 := by
  omega

theorem int_sq_mod_twentyfour_of_coprime_six (n : ℤ) (h2 : ¬ (2 : ℤ) ∣ n) (h3 : ¬ (3 : ℤ) ∣ n) : n ^ 2 % 24 = 1 := by
  rw [pow_two, Int.mul_emod]
  have : 0 ≤ n % 24 := by omega
  have : n % 24 < 24 := by omega
  interval_cases h : n % 24 <;> omega

theorem six_pow_mod_ten (n : ℕ) (h : 1 ≤ n) : 6 ^ n % 10 = 6 := by
  induction n, h using Nat.le_induction <;> simp [pow_succ] <;> omega

theorem two_pow_add_four_modEq_mod_ten (n : ℕ) (h : 1 ≤ n) : 2 ^ (n + 4) ≡ 2 ^ n [MOD 10] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.ModEq, pow_add, pow_succ 2 m]
  omega

theorem odd_sq_add_self_add_one (n : ℕ) : Odd (n ^ 2 + n + 1) := by
  rw [show n^2 + n + 1 = n * (n+1) + 1 by ring]
  exact (Nat.even_mul_succ_self n).add_one

theorem eight_dvd_prime_sq_sub_one (p : ℕ) (hp : Nat.Prime p) (h : 3 ≤ p) : 8 ∣ p ^ 2 - 1 := by
  have : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have : p ^ 2 % 8 = 1 := by
    rcases (by omega : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7) with h | h | h | h <;> simp [pow_two, Nat.mul_mod, h]
  omega

theorem int_sq_mod_nine (n : ℤ) : n ^ 2 % 9 = 0 ∨ n ^ 2 % 9 = 1 ∨ n ^ 2 % 9 = 4 ∨ n ^ 2 % 9 = 7 := by
  rw [pow_two, Int.mul_emod]
  have : n % 9 < 9 := by omega
  have : 0 ≤ n % 9 := by omega
  interval_cases n % 9 <;> omega

theorem int_sq_mod_eleven (n : ℤ) : n ^ 2 % 11 = 0 ∨ n ^ 2 % 11 = 1 ∨ n ^ 2 % 11 = 3 ∨ n ^ 2 % 11 = 4 ∨ n ^ 2 % 11 = 5 ∨ n ^ 2 % 11 = 9 := by
  have h : n ^ 2 % 11 = ((n % 11) * (n % 11)) % 11 := by
    rw [pow_two, Int.mul_emod]
  have h1 : 0 ≤ n % 11 := by omega
  have h2 : n % 11 < 11 := by omega
  rw [h]
  interval_cases n % 11 <;> simp

theorem int_sq_mod_thirteen (n : ℤ) : n ^ 2 % 13 = 0 ∨ n ^ 2 % 13 = 1 ∨ n ^ 2 % 13 = 3 ∨ n ^ 2 % 13 = 4 ∨ n ^ 2 % 13 = 9 ∨ n ^ 2 % 13 = 10 ∨ n ^ 2 % 13 = 12 := by
  rw [pow_two, Int.mul_emod]
  have := Int.emod_nonneg n (by norm_num : (13:ℤ) ≠ 0)
  have := Int.emod_lt_of_pos n (by norm_num : (0:ℤ) < 13)
  interval_cases n % 13 <;> simp

theorem int_cube_mod_thirteen (n : ℤ) : n ^ 3 % 13 = 0 ∨ n ^ 3 % 13 = 1 ∨ n ^ 3 % 13 = 5 ∨ n ^ 3 % 13 = 8 ∨ n ^ 3 % 13 = 12 := by
  rw [show n ^ 3 % 13 = ((n % 13) ^ 3) % 13 by simp [pow_succ, Int.mul_emod]]
  have h0 : 0 ≤ n % 13 := Int.emod_nonneg _ (by norm_num)
  have h1 : n % 13 < 13 := Int.emod_lt_of_pos _ (by norm_num)
  generalize n % 13 = m at h0 h1
  interval_cases m <;> simp

theorem int_fourth_pow_mod_eight (n : ℤ) : n ^ 4 % 8 = 0 ∨ n ^ 4 % 8 = 1 := by
  rcases (by omega : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) with h | h | h | h | h | h | h | h <;>
    simp [pow_succ, Int.mul_emod, h]

theorem int_sixth_pow_mod_nine (n : ℤ) : n ^ 6 % 9 = 0 ∨ n ^ 6 % 9 = 1 := by
  have h : n ^ 6 % 9 = (n % 9) ^ 6 % 9 := (((Int.mod_modEq n 9).symm).pow 6)
  obtain h' | h' | h' | h' | h' | h' | h' | h' | h' : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 6 ∨ n % 9 = 7 ∨ n % 9 = 8 := (by omega) <;> rw [h, h'] <;> norm_num

theorem int_sq_mod_sixteen (n : ℤ) : n ^ 2 % 16 = 0 ∨ n ^ 2 % 16 = 1 ∨ n ^ 2 % 16 = 4 ∨ n ^ 2 % 16 = 9 := by
  have h1 := Int.emod_nonneg n (by decide : (16:ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos n (by decide : (0:ℤ) < 16)
  rw [pow_two, Int.mul_emod]
  interval_cases n % 16 <;> omega

theorem gcd_self_add_two_dvd_two (n : ℕ) : Nat.gcd n (n + 2) ∣ 2 := (Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _)

theorem gcd_mul_succ_add_two_dvd_two (n : ℕ) : Nat.gcd (n * (n + 1)) (n + 2) ∣ 2 := by
  have h1 := Nat.gcd_dvd_left (n * (n + 1)) (n + 2)
  have h2 := Nat.gcd_dvd_right (n * (n + 1)) (n + 2)
  refine (Nat.dvd_add_right (h2.mul_right (n+1))).mp ?_
  rw [show (n+2)*(n+1) + 2 = n*(n+1) + (n+2)*2 by ring]
  exact dvd_add h1 (h2.mul_right 2)

theorem card_divisors_eq_two_iff_prime (n : ℕ) : (Nat.divisors n).card = 2 ↔ Nat.Prime n := by
  constructor
  · intro h
    obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp h
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at h
    have hn1 : n ≠ 1 := by
      rintro rfl
      simp at h
    have h1 : 1 ∈ Nat.divisors n := by simp [hn0]
    have hn : n ∈ Nat.divisors n := by simp [hn0]
    rw [hs] at h1 hn
    simp at h1 hn
    rw [Nat.prime_def]
    refine ⟨by omega, ?_⟩
    intro m hmd
    have hm : m ∈ Nat.divisors n := by simp [hn0, hmd]
    rw [hs] at hm
    simp at hm
    omega
  · intro hp
    rw [Nat.Prime.divisors hp]
    exact Finset.card_pair hp.one_lt.ne

theorem sum_divisors_eq_succ_iff_prime (n : ℕ) (h : 2 ≤ n) : ∑ d ∈ Nat.divisors n, d = n + 1 ↔ Nat.Prime n := by
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, ← Nat.sum_properDivisors_eq_one_iff_prime]
  constructor <;> intro <;> omega

theorem two_dvd_both_of_four_dvd_sum_two_squares (a b : ℤ) (h : (4 : ℤ) ∣ a ^ 2 + b ^ 2) : (2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b := by
  rcases Int.even_or_odd' a with ⟨k, rfl | rfl⟩ <;>
  rcases Int.even_or_odd' b with ⟨m, rfl | rfl⟩ <;>
  ring_nf at h <;> omega

theorem no_int_cube_add_cube_eq_four : ¬ ∃ x y : ℤ, x ^ 3 + y ^ 3 = 4 := by
  rintro ⟨x, y, h⟩
  have : ∀ a b : ZMod 9, a^3 + b^3 ≠ 4 := by decide
  exact this x y (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 9) h)

theorem no_int_sq_eq_seven_mul_add_three : ¬ ∃ x y : ℤ, x ^ 2 = 7 * y + 3 := by
  rintro ⟨x, y, h⟩
  have h1 : x ^ 2 % 7 = 3 := by omega
  rw [pow_two, Int.mul_emod] at h1
  have h2 : 0 ≤ x % 7 := by omega
  have h3 : x % 7 < 7 := by omega
  interval_cases x % 7 <;> omega

theorem no_sq_sub_sq_eq_four_mul_add_two (k : ℤ) : ¬ ∃ x y : ℤ, x ^ 2 - y ^ 2 = 4 * k + 2 := by
  rintro ⟨x, y, h⟩
  rcases Int.even_or_odd' x with ⟨a, rfl | rfl⟩ <;>
  rcases Int.even_or_odd' y with ⟨b, rfl | rfl⟩ <;> ring_nf at h <;> omega

theorem pythagorean_parametrization_identity (m n : ℤ) : (m ^ 2 - n ^ 2) ^ 2 + (2 * m * n) ^ 2 = (m ^ 2 + n ^ 2) ^ 2 := by
  ring

theorem prime_dvd_lcm_iff (p a b : ℕ) (hp : Nat.Prime p) : p ∣ Nat.lcm a b ↔ p ∣ a ∨ p ∣ b := ⟨fun h => hp.dvd_mul.1 (h.trans (Dvd.intro_left _ (Nat.gcd_mul_lcm a b))), fun h => h.elim (·.trans (Nat.dvd_lcm_left a b)) (·.trans (Nat.dvd_lcm_right a b))⟩

theorem coprime_lcm_of_coprime (a b c : ℕ) (ha : Nat.Coprime a c) (hb : Nat.Coprime b c) : Nat.Coprime (Nat.lcm a b) c := Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd (Dvd.intro b rfl) (Dvd.intro_left a rfl)) (Nat.coprime_mul_iff_left.mpr ⟨ha, hb⟩)

theorem gcd_five_mul_add_two_seven_mul_add_three (n : ℕ) : Nat.gcd (5 * n + 2) (7 * n + 3) = 1 := by
  have h3 := (Nat.gcd_dvd_right (5*n+2) (7*n+3)).mul_left 5
  have h4 := (Nat.gcd_dvd_left (5*n+2) (7*n+3)).mul_left 7
  rw [show 5*(7*n+3) = 7*(5*n+2) + 1 by omega] at h3
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h4).mp h3)

theorem prime_pow_eq_prime_pow_imp (p q a b : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (ha : 0 < a) (hb : 0 < b) (h : p ^ a = q ^ b) : p = q ∧ a = b := by
  have h3 : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow (h ▸ dvd_pow_self p ha.ne'))
  subst h3
  exact ⟨rfl, Nat.pow_right_injective hp.two_le h⟩

theorem not_prime_sq_sub_sq (a b : ℕ) (h : b + 2 ≤ a) : ¬ Nat.Prime (a ^ 2 - b ^ 2) := by
  rw [Nat.sq_sub_sq, Nat.prime_mul_iff]
  omega

theorem not_prime_two_pow_odd_add_one (n : ℕ) (h : 1 ≤ n) : ¬ Nat.Prime (2 ^ (2 * n + 1) + 1) := by
  intro hp
  have := hp.eq_one_or_self_of_dvd 3 (by simpa using Odd.nat_add_dvd_pow_add_pow 2 1 (odd_two_mul_add_one n))
  have : 8 ≤ 2^(2*n+1) := by
    calc 8 = 2^3 := by norm_num
      _ ≤ 2^(2*n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem prime_sq_add_eight_eq_three (p : ℕ) (hp : Nat.Prime p) (h : Nat.Prime (p ^ 2 + 8)) : p = 3 := by
  by_contra hne
  have h3 : ¬ 3 ∣ p := fun hd => hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
  have hc : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h).mp
    (Nat.dvd_of_mod_eq_zero (by rcases hc with h1 | h1 <;> simp [Nat.add_mod, Nat.pow_mod, h1]))
  omega

theorem prime_succ_prime_eq_two (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : q = p + 1) : p = 2 := by
  have := hp.two_le
  rcases hp.eq_two_or_odd with h1 | h1 <;> rcases hq.eq_two_or_odd with h2 | h2 <;> omega

theorem sum_divisors_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : ∑ d ∈ Nat.divisors (p * q), d = (p + 1) * (q + 1) := by
  simpa only [ArithmeticFunction.sigma_one_apply, hp.sum_divisors, hq.sum_divisors] using
    (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime ((Nat.coprime_primes hp hq).mpr h)

theorem fourth_pow_mod_ten_mem (n : ℕ) : n ^ 4 % 10 = 0 ∨ n ^ 4 % 10 = 1 ∨ n ^ 4 % 10 = 5 ∨ n ^ 4 % 10 = 6 := by
  have : n % 10 < 10 := by omega
  rw [Nat.pow_mod]
  interval_cases n % 10 <;> decide

theorem three_pow_add_two_modEq_mod_eight (n : ℕ) : 3 ^ (n + 2) ≡ 3 ^ n [MOD 8] := by
  rw [pow_add]
  simpa using (show 3 ^ 2 ≡ 1 [MOD 8] by decide).mul_left (3 ^ n)

theorem two_pow_add_twelve_modEq_mod_thirteen (n : ℕ) : 2 ^ (n + 12) ≡ 2 ^ n [MOD 13] := by
  rw [pow_add]
  simpa using Nat.ModEq.mul_left (2 ^ n) (show 2 ^ 12 ≡ 1 [MOD 13] by decide)

theorem three_pow_add_three_modEq_mod_thirteen (n : ℕ) : 3 ^ (n + 3) ≡ 3 ^ n [MOD 13] := by
  rw [pow_add]
  simpa using (show 3^3 ≡ 1 [MOD 13] by decide).mul_left (3^n)

theorem ten_pow_add_six_modEq_mod_seven (n : ℕ) : 10 ^ (n + 6) ≡ 10 ^ n [MOD 7] := by
  rw [pow_add]
  simpa using Nat.ModEq.mul_left (10 ^ n) (show 10 ^ 6 ≡ 1 [MOD 7] by decide)

theorem seven_pow_modEq_neg_one_pow_mod_eight (n : ℕ) : (7 : ℤ) ^ n ≡ (-1) ^ n [ZMOD 8] := Int.ModEq.pow n (by decide)

theorem totient_thirty : Nat.totient 30 = 8 := by
  rw [show (30:ℕ) = 2*3*5 by norm_num, Nat.totient_mul (by norm_num),
    Nat.totient_mul (by norm_num), Nat.totient_prime (by norm_num),
    Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]

theorem sum_divisors_twenty : ∑ d ∈ Nat.divisors 20, d = 42 := by decide

theorem lcm_eighty_four_ninety : Nat.lcm 84 90 = 1260 := rfl

theorem three_pow_hundred_mod_seven : 3 ^ 100 % 7 = 4 := rfl

theorem two_pow_fifty_mod_eleven : 2 ^ 50 % 11 = 1 := rfl

theorem crt_mod_three_five (x : ℕ) (h3 : x % 3 = 1) (h5 : x % 5 = 2) : x % 15 = 7 := by
  omega

theorem orderOf_unit_zmod_dvd_totient (n : ℕ) [NeZero n] (u : (ZMod n)ˣ) : orderOf u ∣ Nat.totient n := ZMod.card_units_eq_totient n ▸ orderOf_dvd_card

theorem zmod_mul_pow_sub_two_eq_one (p : ℕ) [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) : a * a ^ (p - 2) = 1 := by
  have := (Fact.out : p.Prime).two_le
  rw [← pow_succ', show p - 2 + 1 = p - 1 by omega, ZMod.pow_card_sub_one_eq_one ha]

theorem modEq_lcm_of_modEq_of_modEq (a b m n : ℕ) (hm : a ≡ b [MOD m]) (hn : a ≡ b [MOD n]) : a ≡ b [MOD Nat.lcm m n] := Nat.modEq_and_modEq_iff_modEq_lcm.1 ⟨hm, hn⟩

theorem exists_dvd_among_consecutive (n a : ℕ) (hn : 0 < n) : ∃ k : ℕ, a ≤ k ∧ k < a + n ∧ n ∣ k := by
  have := Nat.div_add_mod (a + n - 1) n
  have := Nat.mod_lt (a + n - 1) hn
  exact ⟨n * ((a + n - 1) / n), by omega, by omega, Dvd.intro _ rfl⟩

theorem exists_pos_pow_modEq_one (a n : ℕ) (h : Nat.Coprime a n) (hn : 0 < n) : ∃ k : ℕ, 0 < k ∧ a ^ k ≡ 1 [MOD n] := ⟨_, Nat.totient_pos.2 hn, Nat.ModEq.pow_totient h⟩

theorem not_isSquare_neg_one_zmod_three : ¬ IsSquare (-1 : ZMod 3) := by
  unfold IsSquare
  decide

theorem coprime_self_mul_add_one (n k : ℕ) : Nat.Coprime n (n * k + 1) := by simp

theorem eight_dvd_odd_sq_sub_odd_sq (a b : ℤ) (ha : Odd a) (hb : Odd b) : (8 : ℤ) ∣ a ^ 2 - b ^ 2 := by
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨m, rfl⟩ := hb
  obtain ⟨p, hp⟩ := Int.even_mul_succ_self k
  obtain ⟨q, hq⟩ := Int.even_mul_succ_self m
  exact ⟨p - q, by linarith⟩

theorem five_pow_modEq_one_mod_four (n : ℕ) : 5 ^ n ≡ 1 [MOD 4] := by simpa using Nat.ModEq.pow n (by decide : 5 ≡ 1 [MOD 4])

end NumberTheory
