import Mathlib

namespace NumberTheory

theorem dvd_of_dvd_add_of_dvd_left (a b c : ℤ) (h : a ∣ b + c) (hb : a ∣ b) : a ∣ c := (dvd_add_right hb).1 h

theorem gcd_add_mul_self_right (a b k : ℕ) : Nat.gcd a (b + k * a) = Nat.gcd a b := by simp

theorem coprime_self_succ (n : ℕ) : Nat.Coprime n (n + 1) := by simp

theorem int_sq_mod_four (n : ℤ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n <;> ring_nf <;> omega

theorem odd_int_sq_mod_eight (n : ℤ) (h : Odd n) : n ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := h
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> ring_nf <;> omega

theorem six_dvd_cube_sub_self (n : ℤ) : 6 ∣ n ^ 3 - n := by
  rw [Int.dvd_iff_emod_eq_zero]
  obtain h | h | h | h | h | h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  all_goals simp [h, pow_succ, Int.sub_emod, Int.mul_emod]

theorem six_dvd_three_consecutive_product (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  have := n.mod_lt (by norm_num : 0 < 6)
  interval_cases h : n % 6 <;> simp [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, Nat.add_mod, h]

theorem three_dvd_cube_add_two_mul (n : ℤ) : 3 ∣ n ^ 3 + 2 * n := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by push_cast; exact (by decide : ∀ x : ZMod 3, x^3 + 2*x = 0) _)

theorem fermat_little_int_modeq (p : ℕ) (hp : p.Prime) (a : ℤ) : a ^ p ≡ a [ZMOD p] := by
  have := Fact.mk hp
  simp [← ZMod.intCast_eq_intCast_iff, ZMod.pow_card]

theorem wilson_int_modeq (p : ℕ) (hp : p.Prime) : (((p - 1).factorial : ℕ) : ℤ) ≡ -1 [ZMOD p] := by
  have := Fact.mk hp
  apply (ZMod.intCast_eq_intCast_iff _ _ p).1
  exact_mod_cast ZMod.wilsons_lemma (p := p)

theorem prime_dvd_sq_sub_one_imp (p : ℕ) (hp : p.Prime) (a : ℤ) (h : (p : ℤ) ∣ a ^ 2 - 1) : (p : ℤ) ∣ a - 1 ∨ (p : ℤ) ∣ a + 1 := (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd (by convert h using 1; ring)

theorem prime_dvd_factorial_add_one_lt (n p : ℕ) (hp : p.Prime) (h : p ∣ n.factorial + 1) : n < p := not_le.1 fun hle => hp.not_dvd_one ((Nat.dvd_add_right (Nat.dvd_factorial hp.pos hle)).mp h)

theorem prime_gt_three_mod_six (p : ℕ) (hp : p.Prime) (h : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have := hp.eq_one_or_self_of_dvd 2
  have := hp.eq_one_or_self_of_dvd 3
  omega

theorem int_gcd_add_sub_dvd_two (a b : ℤ) (h : Int.gcd a b = 1) : Int.gcd (a + b) (a - b) ∣ 2 := by
  have hl : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ a + b := Int.gcd_dvd_left ..
  have hr : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ a - b := Int.gcd_dvd_right ..
  have h1 : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ 2 * a := by
    rw [show 2 * a = (a + b) + (a - b) by ring]
    exact dvd_add hl hr
  have h2 : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ 2 * b := by
    rw [show 2 * b = (a + b) - (a - b) by ring]
    exact dvd_sub hl hr
  have h3 : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ ((Int.gcd (2*a) (2*b) : ℕ) : ℤ) := by
    first
      | exact Int.dvd_gcd h1 h2
      | exact Int.dvd_coe_gcd h1 h2
  rw [Int.gcd_mul_left, h] at h3
  exact Int.natCast_dvd_natCast.mp h3

theorem chinese_remainder_exists (m n a b : ℕ) (h : Nat.Coprime m n) : ∃ x : ℕ, x ≡ a [MOD m] ∧ x ≡ b [MOD n] := ⟨_, (Nat.chineseRemainder h a b).2⟩

theorem exists_inverse_mod_of_coprime (a n : ℕ) (h : Nat.Coprime a n) : ∃ x : ℕ, a * x ≡ 1 [MOD n] := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, by simp_all [Nat.ModEq]⟩
  · haveI : NeZero n := ⟨hn.ne'⟩
    exact ⟨(ZMod.unitOfCoprime a h)⁻¹.1.val, by
      rw [← ZMod.natCast_eq_natCast_iff]; simpa using (ZMod.unitOfCoprime a h).mul_inv⟩

theorem card_divisors_prime_pow (p k : ℕ) (hp : p.Prime) : (Nat.divisors (p ^ k)).card = k + 1 := by
  simp [Nat.divisors_prime_pow hp]

theorem sum_divisors_prime (p : ℕ) (hp : p.Prime) : ∑ d ∈ Nat.divisors p, d = p + 1 := hp.sum_divisors

theorem sum_divisors_prime_pow (p k : ℕ) (hp : p.Prime) : ∑ d ∈ Nat.divisors (p ^ k), d = ∑ i ∈ Finset.range (k + 1), p ^ i := Nat.sum_divisors_prime_pow hp

theorem nine_dvd_ten_pow_sub_one (n : ℕ) : (9 : ℤ) ∣ 10 ^ n - 1 := by simpa using sub_dvd_pow_sub_pow (10 : ℤ) 1 n

theorem seven_dvd_three_pow_add_two_pow (n : ℕ) : 7 ∣ 3 ^ (2 * n + 1) + 2 ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 3^(2*(n+1)+1) = 9 * 3^(2*n+1) by ring, show 2^(n+1+2) = 2 * 2^(n+2) by ring]
    omega

theorem freshman_dream_int_modeq (p : ℕ) (hp : p.Prime) (a b : ℤ) : (a + b) ^ p ≡ a ^ p + b ^ p [ZMOD p] := by
  have := Fact.mk hp
  simp [← ZMod.intCast_eq_intCast_iff, add_pow_char]

theorem sq_modeq_prime_cases (p : ℕ) (hp : p.Prime) (x y : ℤ) (h : x ^ 2 ≡ y ^ 2 [ZMOD p]) : x ≡ y [ZMOD p] ∨ x ≡ -y [ZMOD p] := by
  simp only [← ZMod.intCast_eq_intCast_iff] at h ⊢
  push_cast at h ⊢
  haveI := Fact.mk hp
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h

theorem bezout_int_gcd_exists (a b : ℤ) : ∃ x y : ℤ, a * x + b * y = (Int.gcd a b : ℤ) := ⟨_, _, (Int.gcd_eq_gcd_ab a b).symm⟩

theorem gcd_dvd_lcm_nat (a b : ℕ) : Nat.gcd a b ∣ Nat.lcm a b := (Nat.gcd_dvd_left a b).trans (Nat.dvd_lcm_left a b)

theorem card_multiples_in_Icc (n d : ℕ) (hd : 0 < d) : ((Finset.Icc 1 n).filter (fun k => d ∣ k)).card = n / d := Nat.Ioc_filter_dvd_card_eq_div n d

theorem fib_coprime_fib_succ (n : ℕ) : Nat.Coprime (Nat.fib n) (Nat.fib (n + 1)) := Nat.fib_coprime_fib_succ n

theorem coprime_mul_eq_sq_left_sq (a b c : ℕ) (h : Nat.Coprime a b) (hab : a * b = c ^ 2) : ∃ k : ℕ, a = k ^ 2 := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr h) hab

theorem two_dvd_sq_add_self (n : ℕ) : 2 ∣ n ^ 2 + n := by
  rw [sq, ← Nat.mul_succ]
  exact (Nat.even_mul_succ_self n).two_dvd

theorem prime_dvd_two_pow_sub_two (p : ℕ) (hp : p.Prime) : (p : ℤ) ∣ 2 ^ p - 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by haveI := Fact.mk hp; simp [ZMod.pow_card])

theorem thirty_dvd_fifth_pow_sub_self (n : ℤ) : 30 ∣ n ^ 5 - n := by
  have h1 := (Int.mod_modEq n 30).symm
  refine Int.modEq_zero_iff_dvd.mp (((h1.pow 5).sub h1).trans ?_)
  have hl : 0 ≤ n % 30 := Int.emod_nonneg n (by norm_num)
  have hu : n % 30 < 30 := Int.emod_lt_of_pos n (by norm_num)
  generalize n % 30 = r at hl hu ⊢
  interval_cases r <;> first | decide | norm_num [Int.ModEq]

theorem fermat_pow_sub_one_modeq (p : ℕ) (hp : p.Prime) (a : ℤ) (h : ¬ (p : ℤ) ∣ a) : a ^ (p - 1) ≡ 1 [ZMOD p] := Int.ModEq.pow_card_sub_one_eq_one hp ((Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd.mpr h).symm

theorem minFac_sq_le_of_not_prime (n : ℕ) (h1 : 1 < n) (h : ¬ n.Prime) : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self h1.le h

theorem arbitrarily_long_prime_free_run (n : ℕ) : ∃ m : ℕ, 2 ≤ m ∧ ∀ k < n, ¬ Nat.Prime (m + k) := by
  refine ⟨(n+1).factorial + 2, by omega, fun k hk hp => ?_⟩
  have h : k + 2 ∣ (n+1).factorial + 2 + k := by
    rw [add_assoc, add_comm 2]
    exact Nat.dvd_add (Nat.dvd_factorial (by omega) (by omega)) dvd_rfl
  have := (Nat.dvd_prime hp).mp h
  have := Nat.factorial_pos (n+1)
  omega

theorem int_sq_mod_three (n : ℤ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  rw [pow_two, Int.mul_emod]
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;> simp [h]

theorem no_sum_two_squares_four_k_add_three (x y k : ℤ) : x ^ 2 + y ^ 2 ≠ 4 * k + 3 := by
  intro h
  have key : ∀ z : ℤ, z^2 % 4 = 0 ∨ z^2 % 4 = 1 := fun z => by
    rcases (by omega : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3) with h|h|h|h <;> simp [pow_two, Int.mul_emod, h]
  have := key x
  have := key y
  generalize x^2 = a at *
  generalize y^2 = b at *
  omega

theorem coprime_self_sq_add_one (n : ℕ) : Nat.Coprime n (n ^ 2 + 1) := by simp [sq, Nat.coprime_mul_left_add_right]

theorem gcd_two_mul_add_one_nine_mul_add_four (n : ℕ) : Nat.gcd (2 * n + 1) (9 * n + 4) = 1 := Nat.dvd_one.mp ((Nat.dvd_add_right ((Nat.gcd_dvd_right _ _).mul_left 2)).mp (by
    have := (Nat.gcd_dvd_left (2*n+1) (9*n+4)).mul_left 9
    rwa [show 9 * (2 * n + 1) = 2 * (9 * n + 4) + 1 by ring] at this))

theorem nat_modeq_nine_digit_sum (n : ℕ) : n ≡ (Nat.digits 10 n).sum [MOD 9] := Nat.modEq_nine_digits_sum n

theorem prime_dvd_prime_pow_eq (p q k : ℕ) (hp : p.Prime) (hq : q.Prime) (h : p ∣ q ^ k) : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow h)

theorem three_dvd_one_of_three_consecutive (n : ℕ) : 3 ∣ n ∨ 3 ∣ n + 1 ∨ 3 ∣ n + 2 := by
  omega

theorem linear_diophantine_solvable_iff (a b c : ℤ) : (∃ x y : ℤ, a * x + b * y = c) ↔ (Int.gcd a b : ℤ) ∣ c := by
  constructor
  · rintro ⟨x, y, rfl⟩
    exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left a b) x) (dvd_mul_of_dvd_left (Int.gcd_dvd_right a b) y)
  · rintro ⟨k, rfl⟩
    exact ⟨Int.gcdA a b * k, Int.gcdB a b * k, by linear_combination (-k) * Int.gcd_eq_gcd_ab a b⟩

theorem lcm_self_succ (n : ℕ) : Nat.lcm n (n + 1) = n * (n + 1) := Nat.Coprime.lcm_eq_mul (by simp)

theorem sum_div_divisors_eq_sum_divisors (n : ℕ) : ∑ d ∈ n.divisors, n / d = ∑ d ∈ n.divisors, d := Nat.sum_div_divisors n id

theorem twin_primes_six_dvd_succ (p : ℕ) (hp : p.Prime) (hq : (p + 2).Prime) (h : 3 < p) : 6 ∣ p + 1 := by
  have h2 : p % 2 = 1 := by
    by_contra hc
    have hd : 2 ∣ p := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    omega
  have h3 : p % 3 ≠ 0 := by
    intro hc
    have hd : 3 ∣ p := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    omega
  have h3' : p % 3 ≠ 1 := by
    intro hc
    have hd : 3 ∣ p + 2 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
    omega
  omega

theorem pythagorean_triple_three_dvd_mul (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : 3 ∣ a * b := by
  have key : ∀ x y z : ZMod 3, x^2 + y^2 = z^2 → x * y = 0 := by decide
  have := key a b c (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 3) h)
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (a * b) 3).mp (by push_cast; exact this)

theorem prime_of_mersenne_prime (n : ℕ) (h : Nat.Prime (2 ^ n - 1)) : Nat.Prime n := (Nat.prime_of_pow_sub_one_prime (by rintro rfl; norm_num at h) h).2

theorem sophie_germain_not_prime (n : ℕ) (h : 1 < n) : ¬ Nat.Prime (n ^ 4 + 4) := by
  intro hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show (m + 1) ^ 4 + 4 = (m ^ 2 + 1) * (m ^ 2 + 4 * m + 5) by ring, Nat.prime_mul_iff] at hp
  rcases hp with ⟨_, h2⟩ | ⟨_, h1⟩ <;> nlinarith

theorem seven_dvd_pow_seven_sub_self (n : ℤ) : 7 ∣ n ^ 7 - n := by
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ (7:ℕ) - n) 7).mp
    (by push_cast; exact (by decide : ∀ x : ZMod 7, x ^ 7 - x = 0) _)

theorem int_sq_mod_five (n : ℤ) : n ^ 2 % 5 = 0 ∨ n ^ 2 % 5 = 1 ∨ n ^ 2 % 5 = 4 := by
  rw [pow_two, Int.mul_emod]
  have := Int.emod_nonneg n (by decide : (5:ℤ) ≠ 0)
  have := Int.emod_lt_of_pos n (by decide : (0:ℤ) < 5)
  interval_cases n % 5 <;> omega

theorem int_sq_mod_eight (n : ℤ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  rw [pow_two, Int.mul_emod]
  have : 0 ≤ n % 8 := by omega
  have : n % 8 < 8 := by omega
  interval_cases n % 8 <;> omega

theorem int_cube_mod_nine (n : ℤ) : n ^ 3 % 9 = 0 ∨ n ^ 3 % 9 = 1 ∨ n ^ 3 % 9 = 8 := by
  have h1 := Int.emod_nonneg n (by norm_num : (9:ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos n (by norm_num : (0:ℤ) < 9)
  interval_cases h : n % 9 <;> simp [pow_succ, Int.mul_emod, h]

theorem int_fourth_pow_mod_sixteen (n : ℤ) : n ^ 4 % 16 = 0 ∨ n ^ 4 % 16 = 1 := by
  have h1 : (n % 16)^4 % 16 = n^4 % 16 := (Int.mod_modEq n 16).pow 4
  rw [← h1]
  obtain ⟨h0, h2⟩ : 0 ≤ n % 16 ∧ n % 16 < 16 := by omega
  interval_cases n % 16 <;> norm_num

theorem twentyfour_dvd_four_consecutive_product (n : ℕ) : 24 ∣ n * (n + 1) * (n + 2) * (n + 3) := by
  have h := (Nat.mod_modEq n 24).symm
  have h2 := ((h.mul (h.add_right 1)).mul (h.add_right 2)).mul (h.add_right 3)
  apply Nat.dvd_of_mod_eq_zero
  unfold Nat.ModEq at h2
  rw [h2]
  exact (by decide : ∀ r, r < 24 → r*(r+1)*(r+2)*(r+3) % 24 = 0) _ (Nat.mod_lt _ (by norm_num))

theorem no_sum_three_squares_eight_k_add_seven (x y z k : ℤ) : x ^ 2 + y ^ 2 + z ^ 2 ≠ 8 * k + 7 := by
  intro h
  have h1 := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast at h1
  have h2 : ∀ a b c : ZMod 8, a^2+b^2+c^2 ≠ 7 := by decide
  exact h2 x y z (by linear_combination h1 + (k:ZMod 8) * (by decide : (8:ZMod 8) = 0))

theorem three_dvd_sq_add_sq_imp (x y : ℤ) (h : 3 ∣ x ^ 2 + y ^ 2) : 3 ∣ x ∧ 3 ∣ y := by
  have h' : (x ^ 2 + y ^ 2) % 3 = 0 := by omega
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, hx, hy] at h' <;> omega

theorem pythagorean_triple_five_dvd_mul (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : 5 ∣ a * b * c := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).1
  have := congrArg (Int.cast : ℤ → ZMod 5) h
  push_cast at *
  generalize (a : ZMod 5) = x at *
  generalize (b : ZMod 5) = y at *
  generalize (c : ZMod 5) = z at *
  revert x y z
  decide

theorem odd_sq_add_sq_mod_eight (a b : ℤ) (ha : Odd a) (hb : Odd b) : (a ^ 2 + b ^ 2) % 8 = 2 := by
  have h : ∀ x : ℤ, Odd x → x^2 % 8 = 1 := by
    rintro x ⟨k, rfl⟩
    rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [show (2*(j+j)+1)^2 = 8*(j*(2*j+1))+1 by ring]; omega
    · rw [show (2*(2*j+1)+1)^2 = 8*((2*j+1)*(j+1))+1 by ring]; omega
  have := h a ha
  have := h b hb
  omega

theorem sum_divisors_twenty_eight : ∑ d ∈ Nat.divisors 28, d = 56 := rfl

theorem totient_two_mul_of_odd (n : ℕ) (h : Odd n) : Nat.totient (2 * n) = Nat.totient n := by rw [Nat.totient_mul (Nat.coprime_two_left.2 h), Nat.totient_two, one_mul]

theorem two_pow_mod_three_cases (n : ℕ) : 2 ^ n % 3 = 1 ∨ 2 ^ n % 3 = 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

theorem three_dvd_four_pow_sub_one (n : ℕ) : 3 ∣ 4 ^ n - 1 := by simpa using Nat.sub_dvd_pow_sub_pow 4 1 n

theorem hundred_thirty_three_dvd_eleven_twelve (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    ring_nf at *
    omega

theorem seventeen_dvd_five_two_combination (n : ℕ) : 17 ∣ 3 * 5 ^ (2 * n + 1) + 2 ^ (3 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [show 3 * 5 ^ (2*(k+1)+1) = 25 * (3 * 5^(2*k+1)) by ring, show 2^(3*(k+1)+1) = 8 * 2^(3*k+1) by ring]
    omega

theorem ten_pow_modeq_neg_one_pow_eleven (n : ℕ) : (10 : ℤ) ^ n ≡ (-1) ^ n [ZMOD 11] := Int.ModEq.pow n (by decide)

theorem not_prime_sq_sub_one (n : ℕ) (h : 3 ≤ n) : ¬ Nat.Prime (n ^ 2 - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [show (m+3)^2 - 1 = (m+2)*(m+4) from Nat.sub_eq_of_eq_add (by ring)]
  exact Nat.not_prime_mul (by omega) (by omega)

theorem six_forty_one_dvd_fermat_five : 641 ∣ 2 ^ 32 + 1 := by
  norm_num

theorem euler_polynomial_forty_not_prime : ¬ Nat.Prime (40 ^ 2 + 40 + 41) := by
  norm_num

theorem eight_dvd_even_consecutive_product (n : ℕ) : 8 ∣ (2 * n) * (2 * n + 2) := by
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self n
  exact ⟨k, by nlinarith⟩

theorem odd_sq_add_self_add_one (n : ℕ) : Odd (n ^ 2 + n + 1) := Even.add_one (by simpa [sq, mul_add] using Nat.even_mul_succ_self n)

theorem bezout_nat_coprime (a b : ℕ) (h : Nat.Coprime a b) : ∃ x y : ℤ, (a : ℤ) * x + (b : ℤ) * y = 1 := ⟨_, _, (Nat.gcd_eq_gcd_ab a b).symm.trans (by simp [h.gcd_eq_one])⟩

theorem linear_congruence_solvable_iff (a b n : ℤ) : (∃ x : ℤ, a * x ≡ b [ZMOD n]) ↔ (Int.gcd a n : ℤ) ∣ b := by
  constructor
  · rintro ⟨x, hx⟩
    have h1 : (Int.gcd a n : ℤ) ∣ b - a * x := (Int.gcd_dvd_right ..).trans hx.dvd
    have h2 : (Int.gcd a n : ℤ) ∣ a * x := (Int.gcd_dvd_left ..).mul_right x
    simpa using dvd_add h1 h2
  · rintro ⟨k, rfl⟩
    exact ⟨k * Int.gcdA a n, Int.modEq_iff_dvd.2 ⟨k * Int.gcdB a n, by linear_combination k * Int.gcd_eq_gcd_ab a n⟩⟩

theorem two_pow_sub_one_dvd_two_pow_mul_sub_one (a b : ℕ) : 2 ^ a - 1 ∣ 2 ^ (a * b) - 1 := by simpa [pow_mul] using Nat.sub_dvd_pow_sub_pow (2 ^ a) 1 b

theorem coprime_factorial_succ_of_le (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) : Nat.Coprime (n.factorial + 1) k := Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_factorial hk hkn))).mp (Nat.gcd_dvd_left _ _))

theorem twentyfour_dvd_prime_sq_sub_one (p : ℕ) (hp : p.Prime) (h : 5 ≤ p) : 24 ∣ p ^ 2 - 1 := by
  have := hp.eq_one_or_self_of_dvd 2
  have := hp.eq_one_or_self_of_dvd 3
  apply Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq _)
  rw [Nat.pow_mod]
  have : p % 24 < 24 := Nat.mod_lt _ (by norm_num)
  interval_cases h : p % 24 <;> omega

theorem three_dvd_prime_sq_add_two (p : ℕ) (hp : p.Prime) (h : 3 < p) : 3 ∣ p ^ 2 + 2 := by
  have := hp.eq_one_or_self_of_dvd 3
  have h0 : p % 3 = 1 ∨ p % 3 = 2 := by
    by_contra h'
    rcases this (by omega) with h2 | h2 <;> omega
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, Nat.pow_mod]
  rcases h0 with h0 | h0 <;> norm_num [h0]

theorem prime_inverse_exists_int (p : ℕ) (hp : p.Prime) (a : ℤ) (h : ¬ (p : ℤ) ∣ a) : ∃ x : ℤ, a * x ≡ 1 [ZMOD p] := by
  obtain ⟨u, v, huv⟩ := (Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd.mpr h
  exact ⟨v, Int.modEq_iff_dvd.mpr ⟨u, by linarith⟩⟩

theorem prime_cancel_left_modeq (p : ℕ) (hp : p.Prime) (a b c : ℤ) (ha : ¬ (p : ℤ) ∣ a) (h : a * b ≡ a * c [ZMOD p]) : b ≡ c [ZMOD p] := Int.modEq_iff_dvd.mpr (((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd (by rw [mul_sub]; exact Int.modEq_iff_dvd.mp h)).resolve_left ha)

theorem gcd_self_add_two_dvd_two (n : ℕ) : Nat.gcd n (n + 2) ∣ 2 := (Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _)

theorem nat_pow_prime_modeq_self (p a : ℕ) (hp : p.Prime) : a ^ p ≡ a [MOD p] := by
  haveI := Fact.mk hp
  simp [← ZMod.natCast_eq_natCast_iff, ZMod.pow_card]

theorem crt_exists_lt_mul (m n a b : ℕ) (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) : ∃ x : ℕ, x < m * n ∧ x ≡ a [MOD m] ∧ x ≡ b [MOD n] := ⟨_, Nat.chineseRemainder_lt_mul h a b hm.ne' hn.ne', (Nat.chineseRemainder h a b).2⟩

theorem lcm_two_of_odd (n : ℕ) (h : Odd n) : Nat.lcm 2 n = 2 * n := (Nat.coprime_two_left.2 h).lcm_eq_mul

theorem gcd_succ_sq_add_one_dvd_two (n : ℕ) : Nat.gcd (n + 1) (n ^ 2 + 1) ∣ 2 := by
  have h1 := Nat.gcd_dvd_left (n+1) (n^2+1)
  refine (Nat.dvd_add_right (h1.mul_left (n+1))).mp ?_
  convert dvd_add (Nat.gcd_dvd_right (n+1) (n^2+1)) (h1.mul_left 2) using 1
  ring

theorem card_divisors_twelve : (Nat.divisors 12).card = 6 := by decide

theorem totient_twelve : Nat.totient 12 = 4 := by first | decide | rfl

theorem prime_triple_p_add_two_add_four (p : ℕ) (hp : p.Prime) (h2 : (p + 2).Prime) (h4 : (p + 4).Prime) : p = 3 := by
  have := hp.two_le
  rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h | h | h
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (by omega); omega
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h2).1 (by omega); omega
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h4).1 (by omega); omega

theorem prime_sq_add_two_prime_eq_three (p : ℕ) (hp : p.Prime) (h : (p ^ 2 + 2).Prime) : p = 3 := by
  by_contra hne
  have h3 : ¬ 3 ∣ p := fun hd => hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
  have hsq : p ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod]
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h1 | h1 <;> simp [h1]
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h).mp (by omega)
  nlinarith [hp.two_le]

theorem two_pow_three_mul_modeq_one_seven (n : ℕ) : 2 ^ (3 * n) ≡ 1 [MOD 7] := by
  rw [pow_mul]
  simpa using (show 2^3 ≡ 1 [MOD 7] by rfl).pow n

theorem four_dvd_iff_four_dvd_mod_hundred (n : ℕ) : 4 ∣ n ↔ 4 ∣ n % 100 := by
  omega

theorem eight_dvd_iff_eight_dvd_mod_thousand (n : ℕ) : 8 ∣ n ↔ 8 ∣ n % 1000 := by
  omega

theorem sum_divisors_mul_of_coprime (m n : ℕ) (h : Nat.Coprime m n) : ∑ d ∈ (m * n).divisors, d = (∑ d ∈ m.divisors, d) * (∑ d ∈ n.divisors, d) := by
  simpa [ArithmeticFunction.sigma_one_apply] using (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h

theorem card_divisors_mul_of_coprime (m n : ℕ) (h : Nat.Coprime m n) : (m * n).divisors.card = m.divisors.card * n.divisors.card := h.card_divisors_mul

theorem odd_prime_mod_four_cases (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p % 4 = 1 ∨ p % 4 = 3 := by have := hp.eq_two_or_odd; omega

theorem eight_dvd_odd_sq_sub_one_nat (n : ℕ) (h : Odd n) : 8 ∣ n ^ 2 - 1 := Nat.eight_dvd_sq_sub_one_of_odd h

theorem nat_modeq_three_digit_sum (n : ℕ) : n ≡ (Nat.digits 10 n).sum [MOD 3] := Nat.modEq_three_digits_sum n

theorem exists_prime_between_self_and_factorial_succ (n : ℕ) : ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ n.factorial + 1 := by
  have hp := Nat.minFac_prime (n := n.factorial + 1) (by have := n.factorial_pos; omega)
  refine ⟨_, hp, ?_, Nat.minFac_le (Nat.succ_pos _)⟩
  by_contra h
  exact hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right (Nat.dvd_factorial hp.pos (not_lt.mp h))).mp (Nat.minFac_dvd _)))

theorem pow_five_modeq_self_ten (n : ℕ) : n ^ 5 ≡ n [MOD 10] := by
  rw [Nat.ModEq, Nat.pow_mod]
  have h : n % 10 < 10 := Nat.mod_lt _ (by norm_num)
  interval_cases n % 10 <;> rfl

theorem gcd_two_pow_sub_one_eq (a b : ℕ) : Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ (Nat.gcd a b) - 1 := Nat.pow_sub_one_gcd_pow_sub_one 2 a b

theorem gcd_two_pow_sub_one_two_pow_add_one (n : ℕ) (hn : 0 < n) : Nat.gcd (2 ^ n - 1) (2 ^ n + 1) = 1 := by
  obtain ⟨k, hk⟩ : 2 ∣ 2^n := dvd_pow_self 2 hn.ne'
  have h1 : 1 ≤ 2^n := Nat.one_le_two_pow
  have h3 := Nat.gcd_dvd_left (2^n - 1) (2^n + 1)
  have h5 : Nat.gcd (2^n - 1) (2^n + 1) ∣ 2 :=
    (Nat.dvd_add_right h3).mp (by rw [show 2^n - 1 + 2 = 2^n + 1 by omega]; exact Nat.gcd_dvd_right _ _)
  rcases (Nat.dvd_prime Nat.prime_two).mp h5 with h | h
  · exact h
  · rw [h] at h3
    omega

theorem fermat_numbers_coprime (m n : ℕ) (h : m ≠ n) : Nat.Coprime (2 ^ (2 ^ m) + 1) (2 ^ (2 ^ n) + 1) := by
  first
    | exact Nat.coprime_fermatNumber_fermatNumber h
    | exact Nat.coprime_fermatNumber_fermatNumber h.symm

theorem pow_sub_one_dvd_pow_sub_one_of_dvd (a m n : ℕ) (h : m ∣ n) : a ^ m - 1 ∣ a ^ n - 1 := by
  obtain ⟨k, rfl⟩ := h
  have key : ∀ x k : ℕ, x - 1 ∣ x ^ k - 1 := by
    intro x k
    induction k with
    | zero => simp
    | succ k ih =>
      rcases Nat.eq_zero_or_pos x with h0 | hpos
      · subst h0
        simp
      · obtain ⟨z, hz⟩ : ∃ z, x ^ k = z + 1 :=
          ⟨x ^ k - 1, by have := Nat.one_le_pow k x hpos; omega⟩
        rw [hz] at ih
        have ih' : x - 1 ∣ z := by simpa using ih
        have e : x ^ (k + 1) - 1 = x * z + (x - 1) := by
          rw [pow_succ, hz]
          have h3 : (z + 1) * x = x * z + x := by ring
          rw [h3]
          generalize x * z = w
          omega
        rw [e]
        exact dvd_add (Dvd.dvd.mul_left ih' x) dvd_rfl
  rw [pow_mul]
  exact key (a ^ m) k

theorem exponent_power_of_two_of_prime_two_pow_add_one (n : ℕ) (hn : 0 < n) (h : Nat.Prime (2 ^ n + 1)) : ∃ k : ℕ, n = 2 ^ k := Nat.pow_of_pow_add_prime one_lt_two hn.ne' h

theorem base_eq_two_of_prime_pow_sub_one (a n : ℕ) (ha : 1 < a) (hn : 1 < n) (h : Nat.Prime (a ^ n - 1)) : a = 2 := by
  have hd := Nat.sub_dvd_pow_sub_pow a 1 n
  rw [one_pow] at hd
  rcases (Nat.dvd_prime h).1 hd with h1 | h1
  · omega
  · have := Nat.pow_lt_pow_right ha hn
    rw [pow_one] at this
    omega

theorem prime_dvd_sq_add_one_cases (p n : ℕ) (hp : p.Prime) (h : p ∣ n ^ 2 + 1) : p = 2 ∨ p % 4 = 1 := by
  have := Fact.mk hp
  obtain ⟨k, hk⟩ := h
  have h2 : ((n ^ 2 + 1 : ℕ) : ZMod p) = 0 := by
    rw [hk]
    push_cast
    simp
  push_cast at h2
  have := ZMod.exists_sq_eq_neg_one_iff.mp ⟨(n : ZMod p), by linear_combination -h2⟩
  rcases hp.eq_two_or_odd with h4 | h4 <;> omega

theorem prime_dvd_sum_range_of_ne_two (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p ∣ ∑ i ∈ Finset.range p, i := by
  have h2 : p ∣ (∑ i ∈ Finset.range p, i) * 2 := Finset.sum_range_id_mul_two p ▸ dvd_mul_right p _
  exact (hp.dvd_mul.1 h2).resolve_right fun h3 => h ((Nat.le_of_dvd two_pos h3).antisymm hp.two_le)

theorem exists_prime_dvd_factorial_add_one_gt (n : ℕ) : ∃ p : ℕ, p.Prime ∧ p ∣ n.factorial + 1 ∧ n < p := by
  have hp := Nat.minFac_prime (n := n.factorial + 1) (by simp [Nat.factorial_ne_zero])
  refine ⟨_, hp, Nat.minFac_dvd _, ?_⟩
  by_contra! h
  exact hp.not_dvd_one ((Nat.dvd_add_right (Nat.dvd_factorial hp.pos h)).mp (Nat.minFac_dvd _))

theorem card_divisors_mul_distinct_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) : (p * q).divisors.card = 4 := by
  rw [((Nat.coprime_primes hp hq).2 h).card_divisors_mul, hp.divisors, hq.divisors, Finset.card_pair hp.one_lt.ne, Finset.card_pair hq.one_lt.ne]

theorem sum_divisors_mul_distinct_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) : ∑ d ∈ (p * q).divisors, d = (p + 1) * (q + 1) := by
  have key := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime ((Nat.coprime_primes hp hq).mpr h)
  simp only [ArithmeticFunction.sigma_apply, pow_one] at key
  rw [key, hp.sum_divisors, hq.sum_divisors]

theorem totient_mul_distinct_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) : Nat.totient (p * q) = (p - 1) * (q - 1) := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr h), Nat.totient_prime hp, Nat.totient_prime hq]

theorem totient_prime_sq (p : ℕ) (hp : p.Prime) : Nat.totient (p ^ 2) = p * (p - 1) := by simpa using Nat.totient_prime_pow_succ hp 1

theorem perfect_four_hundred_ninety_six : Nat.Perfect 496 := by
  unfold Nat.Perfect
  decide +kernel

theorem totient_thirty : Nat.totient 30 = 8 := by decide

theorem sum_divisors_thirty_six : ∑ d ∈ Nat.divisors 36, d = 91 := by decide

theorem pseudoprime_341 : 2 ^ 340 ≡ 1 [MOD 341] ∧ ¬ Nat.Prime 341 := ⟨by decide, by norm_num⟩

theorem prime_nine_hundred_ninety_seven : Nat.Prime 997 := by norm_num

theorem exists_three_five_representation (n : ℕ) (h : 8 ≤ n) : ∃ x y : ℕ, 3 * x + 5 * y = n := ⟨(n - 5 * (2 * n % 3)) / 3, 2 * n % 3, by omega⟩

theorem no_three_five_representation_seven (x y : ℕ) : 3 * x + 5 * y ≠ 7 := by
  omega

theorem no_int_solution_six_fifteen_hundred (x y : ℤ) : 6 * x + 15 * y ≠ 100 := by
  omega

theorem int_sq_ne_three_mul_sq_add_two (x y : ℤ) : x ^ 2 ≠ 3 * y ^ 2 + 2 := by
  intro h
  have := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at this
  revert this
  generalize (x : ZMod 3) = a
  generalize (y : ZMod 3) = b
  revert a b
  decide

theorem seven_dvd_sq_add_sq_imp (x y : ℤ) (h : 7 ∣ x ^ 2 + y ^ 2) : 7 ∣ x ∧ 7 ∣ y := by
  have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).2 h
  push_cast at h1
  have h2 : ∀ a b : ZMod 7, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
  simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using h2 _ _ h1

theorem int_cube_sum_mod_nine_ne (x y z : ℤ) : (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 4 ∧ (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 5 := by
  have h : ∀ a : ℤ, a^3 % 9 = 0 ∨ a^3 % 9 = 1 ∨ a^3 % 9 = 8 := fun a => by
    have := Int.emod_nonneg a (by norm_num : (9:ℤ) ≠ 0)
    have := Int.emod_lt_of_pos a (by norm_num : (0:ℤ) < 9)
    rw [show a^3 % 9 = (a % 9)^3 % 9 by simp [pow_succ, Int.mul_emod]]
    interval_cases a % 9 <;> simp
  have := h x
  have := h y
  have := h z
  omega

theorem int_sq_mod_seven (n : ℤ) : n ^ 2 % 7 = 0 ∨ n ^ 2 % 7 = 1 ∨ n ^ 2 % 7 = 2 ∨ n ^ 2 % 7 = 4 := by
  rw [pow_two, Int.mul_emod]
  have := Int.emod_nonneg n (by norm_num : (7:ℤ) ≠ 0)
  have := Int.emod_lt_of_pos n (by norm_num : (0:ℤ) < 7)
  interval_cases n % 7 <;> omega

theorem int_cube_mod_seven (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  have h3 : (n % 7) ^ 3 % 7 = n ^ 3 % 7 := ((Int.mod_modEq n 7).pow 3)
  rw [← h3]
  have : n % 7 < 7 := by omega
  have : 0 ≤ n % 7 := by omega
  interval_cases n % 7 <;> norm_num

theorem odd_int_fourth_pow_mod_sixteen (n : ℤ) (h : Odd n) : n ^ 4 % 16 = 1 := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self k
  rw [show (2*k+1)^4 = 1 + 16 * (m * (2*k^2+2*k+1)) by
    linear_combination (8*(2*k^2+2*k+1)) * hm]
  omega

theorem int_fourth_pow_mod_five_of_not_dvd (n : ℤ) (h : ¬ 5 ∣ n) : n ^ 4 % 5 = 1 := by
  rcases (by omega : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4) with hr | hr | hr | hr <;>
    simp [pow_succ, Int.mul_emod, hr]

theorem coprime_six_sq_mod_twentyfour (n : ℕ) (h : Nat.Coprime n 6) : n ^ 2 % 24 = 1 := by
  have h2 : ¬ 2 ∣ n := fun hd => by
    simpa [h.gcd_eq_one] using Nat.dvd_gcd hd (by norm_num : 2 ∣ 6)
  have h3 : ¬ 3 ∣ n := fun hd => by
    simpa [h.gcd_eq_one] using Nat.dvd_gcd hd (by norm_num : 3 ∣ 6)
  rw [Nat.pow_mod]
  have := Nat.mod_lt n (by norm_num : 24 > 0)
  interval_cases hr : n % 24 <;> first | omega | simp_all

theorem six_dvd_sum_squares_product (n : ℕ) : 6 ∣ n * (n + 1) * (2 * n + 1) := by
  have : n % 6 < 6 := by omega
  interval_cases hn : n % 6 <;> simp [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, Nat.add_mod, hn]

theorem gcd_self_add_dvd_right (n k : ℕ) : Nat.gcd n (n + k) ∣ k := (Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _)

theorem coprime_two_mul_add_one_self (n : ℕ) : Nat.Coprime (2 * n + 1) n := by simp

theorem gcd_five_mul_add_three_three_mul_add_two (n : ℕ) : Nat.gcd (5 * n + 3) (3 * n + 2) = 1 := Nat.dvd_one.mp ((Nat.dvd_add_right ((Nat.gcd_dvd_left _ _).mul_left 3)).mp (by have := (Nat.gcd_dvd_right (5*n+3) (3*n+2)).mul_left 5; rwa [show 5 * (3 * n + 2) = 3 * (5 * n + 3) + 1 by ring] at this))

theorem int_gcd_self_succ (n : ℤ) : Int.gcd n (n + 1) = 1 := Int.isCoprime_iff_gcd_eq_one.mp ⟨-1, 1, by ring⟩

theorem lcm_self_add_two_of_odd (n : ℕ) (h : Odd n) : Nat.lcm n (n + 2) = n * (n + 2) := Nat.Coprime.lcm_eq_mul (by
  have a := Nat.gcd_dvd_left n (n+2)
  rcases (Nat.dvd_prime Nat.prime_two).1 ((Nat.dvd_add_right a).1 (Nat.gcd_dvd_right n (n+2))) with hg | hg
  · exact hg
  · rw [hg] at a
    obtain ⟨k, hk⟩ := h
    omega)

theorem twelve_dvd_of_four_dvd_of_three_dvd (n : ℕ) (h4 : 4 ∣ n) (h3 : 3 ∣ n) : 12 ∣ n := by
  omega

theorem five_dvd_iff_mod_ten_cases (n : ℕ) : 5 ∣ n ↔ n % 10 = 0 ∨ n % 10 = 5 := by
  omega

theorem five_pow_mod_eight_cases (n : ℕ) : 5 ^ n % 8 = 1 ∨ 5 ^ n % 8 = 5 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

theorem three_pow_mod_eight_cases (n : ℕ) : 3 ^ n % 8 = 1 ∨ 3 ^ n % 8 = 3 := by
  induction n <;> simp [pow_succ] at * <;> omega

theorem repunit_sum_modeq_nine (n : ℕ) : ∑ i ∈ Finset.range n, 10 ^ i ≡ n [MOD 9] := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact ih.add (by simpa using Nat.ModEq.pow k (show 10 ≡ 1 [MOD 9] by decide))

theorem exists_inverse_modeq_iff_int_gcd_eq_one (a n : ℤ) : (∃ x : ℤ, a * x ≡ 1 [ZMOD n]) ↔ Int.gcd a n = 1 := by
  rw [← Int.isCoprime_iff_gcd_eq_one]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hx
    exact ⟨x, k, by linear_combination -hk⟩
  · rintro ⟨u, v, h⟩
    exact ⟨u, Int.modEq_iff_dvd.mpr ⟨v, by linear_combination -h⟩⟩

theorem prime_idempotent_modeq_cases (p : ℕ) (hp : p.Prime) (x : ℤ) (h : x ^ 2 ≡ x [ZMOD p]) : x ≡ 0 [ZMOD p] ∨ x ≡ 1 [ZMOD p] := by
  exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd (show (p:ℤ) ∣ x * (1 - x) by convert Int.modEq_iff_dvd.mp h using 1; ring)).imp Int.modEq_zero_iff_dvd.mpr Int.modEq_iff_dvd.mpr

theorem coprime_mul_eq_pow_left_pow (a b c k : ℕ) (h : Nat.Coprime a b) (hab : a * b = c ^ k) : ∃ d : ℕ, a = d ^ k := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.2 h) hab

theorem prime_pow_eq_prime_pow_imp (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (ha : 0 < a) (h : p ^ a = q ^ b) : p = q ∧ a = b := by
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow (h ▸ dvd_pow_self p ha.ne' : p ∣ q ^ b))
  exact ⟨rfl, Nat.pow_right_injective hp.two_le h⟩

theorem add_dvd_odd_pow_add_pow (a b : ℤ) (n : ℕ) : a + b ∣ a ^ (2 * n + 1) + b ^ (2 * n + 1) := Odd.add_dvd_pow_add_pow a b (odd_two_mul_add_one n)

theorem wilson_converse_int_modeq (n : ℕ) (h : 2 ≤ n) (hw : (((n - 1).factorial : ℕ) : ℤ) ≡ -1 [ZMOD n]) : Nat.Prime n := (Nat.prime_iff_fac_equiv_neg_one (by omega)).2 (by simpa using (ZMod.intCast_eq_intCast_iff _ _ n).2 hw)

theorem prime_dvd_imp_not_dvd_succ (p n : ℕ) (hp : p.Prime) (h : p ∣ n) : ¬ p ∣ n + 1 := fun h2 => hp.not_dvd_one ((Nat.dvd_add_right h).1 h2)

theorem coprime_sq_add_sq_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a ^ 2 + b ^ 2) (a * b) := by
  have hz : IsCoprime (a:ℤ) b := Nat.isCoprime_iff_coprime.mpr h
  obtain ⟨u, v, h1⟩ := hz.symm.pow_left (m := 2)
  obtain ⟨x, y, h2⟩ := hz.pow_left (m := 2)
  exact Nat.isCoprime_iff_coprime.mp (by push_cast; exact IsCoprime.mul_right ⟨u, v - u * a, by linear_combination h1⟩ ⟨x, y - x * b, by linear_combination h2⟩)

theorem eleven_dvd_ten_pow_two_mul_sub_one (n : ℕ) : 11 ∣ 10 ^ (2 * n) - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [Nat.mul_succ, pow_add, pow_two] at *
    omega

theorem int_sq_mod_sixteen (n : ℤ) : n ^ 2 % 16 = 0 ∨ n ^ 2 % 16 = 1 ∨ n ^ 2 % 16 = 4 ∨ n ^ 2 % 16 = 9 := by
  rw [sq, Int.mul_emod]
  have := Int.emod_nonneg n (by norm_num : (16:ℤ) ≠ 0)
  have := Int.emod_lt_of_pos n (by norm_num : (0:ℤ) < 16)
  interval_cases n % 16 <;> omega

theorem nat_sq_dvd_sq_imp_dvd (a b : ℕ) (h : a ^ 2 ∣ b ^ 2) : a ∣ b := (Nat.pow_dvd_pow_iff two_ne_zero).1 h

theorem nat_gcd_eq_gcd_sub (a b : ℕ) (h : a ≤ b) : Nat.gcd a b = Nat.gcd a (b - a) := (Nat.gcd_sub_self_right h).symm

theorem int_gcd_add_mul_self_right (a b k : ℤ) : Int.gcd a (b + k * a) = Int.gcd a b := Int.gcd_add_mul_right_right a b k

theorem int_gcd_emod_eq (a b : ℤ) : Int.gcd a (b % a) = Int.gcd a b := by
  rw [← Int.gcd_add_mul_left_right a (b % a) (b / a), Int.emod_def, sub_add_cancel]

theorem sum_totient_divisors (n : ℕ) : ∑ d ∈ n.divisors, Nat.totient d = n := Nat.sum_totient n

theorem totient_even_of_two_lt (n : ℕ) (h : 2 < n) : Even (Nat.totient n) := Nat.totient_even h

theorem euler_theorem_modeq (a n : ℕ) (h : Nat.Coprime a n) : a ^ Nat.totient n ≡ 1 [MOD n] := Nat.ModEq.pow_totient h

theorem prime_dvd_factorial_iff (p n : ℕ) (hp : p.Prime) : p ∣ n.factorial ↔ p ≤ n := hp.dvd_factorial

theorem factorial_mul_factorial_dvd_factorial_add_nat (i j : ℕ) : i.factorial * j.factorial ∣ (i + j).factorial := Nat.factorial_mul_factorial_dvd_factorial_add i j

theorem fib_gcd_eq_gcd_fib (m n : ℕ) : Nat.fib (Nat.gcd m n) = Nat.gcd (Nat.fib m) (Nat.fib n) := Nat.fib_gcd m n

theorem fib_dvd_fib_of_dvd (m n : ℕ) (h : m ∣ n) : Nat.fib m ∣ Nat.fib n := Nat.fib_dvd m n h

theorem gcd_mul_dvd_mul_gcd_nat (a b c : ℕ) : Nat.gcd a (b * c) ∣ Nat.gcd a b * Nat.gcd a c := gcd_mul_dvd_mul_gcd a b c

theorem perfect_two_pow_mul_mersenne (k : ℕ) (h : (mersenne (k + 1)).Prime) : Nat.Perfect (2 ^ k * mersenne (k + 1)) := by
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul (Nat.mul_pos (by positivity) h.pos)]
  have h1 : 0 < 2 ^ k := by positivity
  have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
  have hm1 : mersenne (k + 1) + 1 = 2 ^ (k + 1) := by
    unfold mersenne
    omega
  have hcop : Nat.Coprime (2 ^ k) (mersenne (k + 1)) :=
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by unfold mersenne; omega))
  have hgeom : ∀ n : ℕ, ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have hsig : ∑ i ∈ (2 ^ k).divisors, i = mersenne (k + 1) := by
    rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
    have := hgeom (k + 1)
    unfold mersenne
    simp only [Function.Embedding.coeFn_mk]
    omega
  have hp : ∑ i ∈ (mersenne (k + 1)).divisors, i = mersenne (k + 1) + 1 :=
    h.sum_divisors (f := fun x => x)
  rw [← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply, hsig, hp, hm1]
  ring

theorem int_modeq_cancel_of_gcd_one (a b c m : ℤ) (hc : Int.gcd c m = 1) (h : c * a ≡ c * b [ZMOD m]) : a ≡ b [ZMOD m] := by
  exact Int.modEq_iff_dvd.mpr ((Int.isCoprime_iff_gcd_eq_one.mpr (by rwa [Int.gcd_comm])).dvd_of_dvd_mul_left (by rw [mul_sub]; exact Int.modEq_iff_dvd.mp h))

theorem nat_sq_mod_ten_cases (n : ℕ) : n ^ 2 % 10 = 0 ∨ n ^ 2 % 10 = 1 ∨ n ^ 2 % 10 = 4 ∨ n ^ 2 % 10 = 5 ∨ n ^ 2 % 10 = 6 ∨ n ^ 2 % 10 = 9 := by
  rw [Nat.pow_mod]
  have h : n % 10 < 10 := Nat.mod_lt _ (by norm_num)
  interval_cases n % 10 <;> simp

theorem prime_sq_mod_twelve (p : ℕ) (hp : p.Prime) (h : 3 < p) : p ^ 2 % 12 = 1 := by
  have h2 := hp.eq_one_or_self_of_dvd 2
  have h3 := hp.eq_one_or_self_of_dvd 3
  have : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
    by_cases a : 2 ∣ p <;> by_cases b : 3 ∣ p <;> simp_all <;> omega
  rw [Nat.pow_mod]
  rcases this with h | h | h | h <;> simp [h]

theorem two_pow_mod_seven_cases (n : ℕ) : 2 ^ n % 7 = 1 ∨ 2 ^ n % 7 = 2 ∨ 2 ^ n % 7 = 4 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

theorem prime_sq_mod_three_of_ne_three (p : ℕ) (hp : p.Prime) (h : p ≠ 3) : p ^ 2 % 3 = 1 := by
  have h0 : p % 3 ≠ 0 := fun h0 =>
    h ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h0)).symm
  have h3 : p % 3 < 3 := Nat.mod_lt _ (by norm_num)
  rw [Nat.pow_mod]
  interval_cases p % 3 <;> simp_all

theorem three_not_dvd_sq_add_one (n : ℤ) : ¬ (3 : ℤ) ∣ n ^ 2 + 1 := by
  rw [Int.dvd_iff_emod_eq_zero, pow_two, Int.add_emod, Int.mul_emod]
  have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases this with h | h | h <;> norm_num [h]

theorem prime_three_mod_four_not_dvd_sq_add_one (p n : ℕ) (hp : p.Prime) (h : p % 4 = 3) : ¬ p ∣ n ^ 2 + 1 := by
  intro hdvd
  haveI := Fact.mk hp
  have h0 : ((n ^ 2 + 1 : ℕ) : ZMod p) = 0 :=
    (CharP.cast_eq_zero_iff (ZMod p) p _).mpr hdvd
  push_cast at h0
  exact ZMod.exists_sq_eq_neg_one_iff.1 ⟨n, by linear_combination -h0⟩ h

theorem prime_one_mod_four_sum_two_squares (p : ℕ) (hp : p.Prime) (h : p % 4 = 1) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := @Nat.Prime.sq_add_sq _ ⟨hp⟩ (by omega)

theorem lagrange_four_squares_nat (n : ℕ) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n := Nat.sum_four_squares n

theorem totient_lt_self_of_one_lt (n : ℕ) (h : 1 < n) : Nat.totient n < n := Nat.totient_lt n h

theorem nine_dvd_iff_nine_dvd_digit_sum (n : ℕ) : 9 ∣ n ↔ 9 ∣ (Nat.digits 10 n).sum := Nat.nine_dvd_iff n

theorem modeq_mul_of_coprime_modeq (m n a b : ℕ) (h : Nat.Coprime m n) (h1 : a ≡ b [MOD m]) (h2 : a ≡ b [MOD n]) : a ≡ b [MOD m * n] := (Nat.modEq_and_modEq_iff_modEq_mul h).1 ⟨h1, h2⟩

theorem totient_dvd_totient_of_dvd (m n : ℕ) (h : m ∣ n) : Nat.totient m ∣ Nat.totient n := Nat.totient_dvd_of_dvd h

theorem totient_mul_of_coprime (m n : ℕ) (h : Nat.Coprime m n) : Nat.totient (m * n) = Nat.totient m * Nat.totient n := Nat.totient_mul h

theorem exists_prime_between_self_and_double (n : ℕ) (h : n ≠ 0) : ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2 * n := Nat.exists_prime_lt_and_le_two_mul n h

theorem modeq_gcd_eq_nat (a b m : ℕ) (h : a ≡ b [MOD m]) : Nat.gcd a m = Nat.gcd b m := h.gcd_eq

theorem coprime_of_modeq_coprime (a b m : ℕ) (h : a ≡ b [MOD m]) (hc : Nat.Coprime a m) : Nat.Coprime b m := h.gcd_eq.symm.trans hc

theorem prime_ne_sq (p k : ℕ) (hp : p.Prime) : p ≠ k ^ 2 := by
  intro h
  rcases hp.eq_one_or_self_of_dvd k ⟨k, by rw [h, sq]⟩ with h1 | h1 <;> subst h1 <;> nlinarith [hp.two_le]

theorem six_dvd_cube_add_five_mul (n : ℤ) : 6 ∣ n ^ 3 + 5 * n := by
  rw [Int.dvd_iff_emod_eq_zero]
  rcases (by omega : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5) with h | h | h | h | h | h <;> simp [pow_succ, Int.add_emod, Int.mul_emod, h]

theorem int_sq_sub_sq_ne_four_mul_add_two (x y k : ℤ) : x ^ 2 - y ^ 2 ≠ 4 * k + 2 := by
  have sq : ∀ z : ℤ, z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := fun z => by
    obtain h | h | h | h : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
    all_goals simp [pow_two, Int.mul_emod, h]
  have := sq x
  have := sq y
  omega

theorem three_dvd_two_pow_add_one_of_odd (n : ℕ) (h : Odd n) : 3 ∣ 2 ^ n + 1 := by simpa using h.nat_add_dvd_pow_add_pow 2 1

theorem five_dvd_two_pow_four_mul_add_one_add_three (n : ℕ) : 5 ∣ 2 ^ (4 * n + 1) + 3 := by
  induction n with
  | zero => norm_num
  | succ k ih => rw [show 2^(4*(k+1)+1) = 16 * 2^(4*k+1) by ring]; omega

theorem sq_mul_squarefree_decomp (n : ℕ) : ∃ a b : ℕ, b ^ 2 * a = n ∧ Squarefree a := Nat.sq_mul_squarefree n

theorem exists_two_pow_mul_odd (n : ℕ) (h : n ≠ 0) : ∃ k m : ℕ, Odd m ∧ n = 2 ^ k * m := Nat.exists_eq_two_pow_mul_odd h

theorem prime_of_no_divisor_le_sqrt (n : ℕ) (h2 : 2 ≤ n) (h : ∀ m : ℕ, 2 ≤ m → m * m ≤ n → ¬ m ∣ n) : n.Prime := Nat.prime_def_le_sqrt.mpr ⟨h2, fun m hm hms => h m hm (Nat.le_sqrt.1 hms)⟩

theorem even_prime_eq_two (p : ℕ) (hp : p.Prime) (h : Even p) : p = 2 := (hp.even_iff).mp h

theorem prime_dvd_choose_of_lt (p k : ℕ) (hp : p.Prime) (hk0 : k ≠ 0) (hkp : k < p) : p ∣ Nat.choose p k := hp.dvd_choose_self hk0 hkp

theorem brahmagupta_fibonacci_identity (a b c d : ℤ) : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 := by
  ring

theorem totient_eq_pred_iff_prime (p : ℕ) (hp : 0 < p) : Nat.totient p = p - 1 ↔ p.Prime := Nat.totient_eq_iff_prime hp

theorem perfect_iff_sum_divisors_eq_two_mul_nat (n : ℕ) (h : 0 < n) : Nat.Perfect n ↔ ∑ d ∈ Nat.divisors n, d = 2 * n := Nat.perfect_iff_sum_divisors_eq_two_mul h

theorem three_dvd_of_three_dvd_sq (n : ℤ) (h : (3 : ℤ) ∣ n ^ 2) : (3 : ℤ) ∣ n := Int.prime_three.dvd_of_dvd_pow h

theorem coprime_mul_iff_left_nat (a b c : ℕ) : Nat.Coprime (a * b) c ↔ Nat.Coprime a c ∧ Nat.Coprime b c := Nat.coprime_mul_iff_left

theorem lcm_mul_left_nat (a b c : ℕ) : Nat.lcm (a * b) (a * c) = a * Nat.lcm b c := Nat.lcm_mul_left ..

theorem prime_pow_dvd_prime_pow_iff (p a b : ℕ) (hp : p.Prime) : p ^ a ∣ p ^ b ↔ a ≤ b := Nat.pow_dvd_pow_iff_le_right hp.one_lt

theorem dvd_two_pow_iff_exists_pow (d k : ℕ) : d ∣ 2 ^ k ↔ ∃ i : ℕ, i ≤ k ∧ d = 2 ^ i := Nat.dvd_prime_pow Nat.prime_two

theorem eight_dvd_odd_sq_sub_one_int (n : ℤ) (h : Odd n) : (8 : ℤ) ∣ n ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨r, hr⟩ := Int.even_mul_succ_self k
  exact ⟨r, by linear_combination 4 * hr⟩

theorem exists_prime_gt_modeq_one_nat (n k : ℕ) (hk : k ≠ 0) : ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≡ 1 [MOD k] := Nat.exists_prime_gt_modEq_one n hk

theorem sum_first_odd_numbers_eq_sq (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n <;> simp [Finset.sum_range_succ, *] <;> ring

theorem sum_mul_factorial_add_one_eq_factorial (n : ℕ) : (∑ k ∈ Finset.range n, k * k.factorial) + 1 = n.factorial := by
  induction n <;> simp [Finset.sum_range_succ, Nat.factorial_succ] at * <;> nlinarith

theorem prime_three_mod_four_dvd_sq_add_sq_imp (p a b : ℕ) (hp : p.Prime) (h : p % 4 = 3) (hd : p ∣ a ^ 2 + b ^ 2) : p ∣ a ∧ p ∣ b := by
  haveI := Fact.mk hp
  have key : ∀ x y : ZMod p, x ^ 2 + y ^ 2 = 0 → y = 0 := by
    intro x y hxy
    by_contra hy
    have := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp
      ⟨_, (by field_simp; linear_combination hxy : x * y⁻¹ * (x * y⁻¹) = -1).symm⟩
    omega
  have h1 : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = 0 := by
    exact_mod_cast (CharP.cast_eq_zero_iff (ZMod p) p _).mpr hd
  rw [← CharP.cast_eq_zero_iff (ZMod p) p, ← CharP.cast_eq_zero_iff (ZMod p) p]
  exact ⟨key _ _ (by rw [add_comm]; exact h1), key _ _ h1⟩

theorem four_dvd_sq_add_sq_imp (x y : ℤ) (h : 4 ∣ x ^ 2 + y ^ 2) : 2 ∣ x ∧ 2 ∣ y := by
  have h4 : (x ^ 2 + y ^ 2) % 4 = 0 := Int.emod_eq_zero_of_dvd h
  have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  have hy : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
  rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
  simp [pow_two, Int.add_emod, Int.mul_emod, hx, hy] at h4 <;> omega

theorem int_sq_ne_five_mul_sq_add_two (x y : ℤ) : x ^ 2 ≠ 5 * y ^ 2 + 2 := by
  intro h
  have h2 : x^2 % 5 = (x%5)*(x%5) % 5 := by rw [pow_two, Int.mul_emod]
  rcases (by omega : x%5=0 ∨ x%5=1 ∨ x%5=2 ∨ x%5=3 ∨ x%5=4) with h3|h3|h3|h3|h3 <;> rw [h3] at h2 <;> omega

theorem five_dvd_five_consecutive_product (n : ℤ) : 5 ∣ n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
  rw [Int.dvd_iff_emod_eq_zero]
  rcases (by omega : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4) with h|h|h|h|h <;>
    simp [h, Int.mul_emod, Int.add_emod]

theorem int_pow_six_mod_seven_of_not_dvd (n : ℤ) (h : ¬ (7 : ℤ) ∣ n) : n ^ 6 % 7 = 1 := by
  have h1 : n ^ 6 % 7 = (n % 7) ^ 6 % 7 := (Int.mod_modEq n 7).symm.pow 6
  have h2 : 0 < n % 7 := by omega
  have h3 : n % 7 < 7 := by omega
  rw [h1]
  generalize n % 7 = r at *
  interval_cases r <;> simp_all

theorem seven_dvd_ten_mul_add_iff (a b : ℤ) : (7 : ℤ) ∣ 10 * a + b ↔ (7 : ℤ) ∣ a - 2 * b := by
  omega

theorem eleven_dvd_ten_mul_add_iff (a b : ℤ) : (11 : ℤ) ∣ 10 * a + b ↔ (11 : ℤ) ∣ a - b := by omega

theorem thirteen_dvd_ten_mul_add_iff (a b : ℤ) : (13 : ℤ) ∣ 10 * a + b ↔ (13 : ℤ) ∣ a + 4 * b := by omega

theorem thirteen_dvd_four_three_combination (n : ℕ) : 13 ∣ 4 ^ (2 * n + 1) + 3 ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have : 4^(2*(k+1)+1) + 3^(k+1+2) = 3*(4^(2*k+1) + 3^(k+2)) + 13*4^(2*k+1) := by ring
    omega

theorem int_modeq_inverse_unique (m a x y : ℤ) (hx : a * x ≡ 1 [ZMOD m]) (hy : a * y ≡ 1 [ZMOD m]) : x ≡ y [ZMOD m] := by
  have h1 := hy.symm.mul_left x
  have h2 := hx.mul_right y
  rw [mul_one, mul_left_comm] at h1
  rw [one_mul, mul_assoc] at h2
  exact h1.trans h2

theorem int_gcd_eq_of_modeq (a b m : ℤ) (h : a ≡ b [ZMOD m]) : Int.gcd a m = Int.gcd b m := by
  obtain ⟨k, hk⟩ := h.symm.dvd
  obtain rfl := eq_add_of_sub_eq' hk
  first
    | simp
    | simp [mul_comm]
    | simp [Int.gcd_comm, mul_comm]
    | (rw [Int.gcd_comm, Int.gcd_comm b m]; simp [mul_comm])

theorem ten_dvd_factorial_of_five_le (n : ℕ) (h : 5 ≤ n) : 10 ∣ n.factorial := Nat.dvd_trans (by decide) (Nat.factorial_dvd_factorial h)

theorem totient_two_pow (k : ℕ) (hk : 0 < k) : Nat.totient (2 ^ k) = 2 ^ (k - 1) := by simp [Nat.totient_prime_pow Nat.prime_two hk]

theorem totient_two_mul_of_even (n : ℕ) (h : Even n) : Nat.totient (2 * n) = 2 * Nat.totient n := Nat.totient_mul_of_dvd h.two_dvd

theorem not_squarefree_prime_sq (p : ℕ) (hp : p.Prime) : ¬ Squarefree (p ^ 2) := fun h => hp.ne_one (Nat.isUnit_iff.mp (h p (by rw [pow_two])))

theorem squarefree_mul_distinct_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) : Squarefree (p * q) := (Nat.squarefree_mul ((Nat.coprime_primes hp hq).2 h)).2 ⟨hp.squarefree, hq.squarefree⟩

theorem int_gcd_mul_add_of_gcd_eq_one (a b : ℤ) (h : Int.gcd a b = 1) : Int.gcd (a * b) (a + b) = 1 := by
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr h
  exact Int.isCoprime_iff_gcd_eq_one.mp (IsCoprime.mul_left ⟨u - v, v, by linear_combination huv⟩ ⟨v - u, u, by linear_combination huv⟩)

theorem pythagorean_triple_not_both_odd (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : ¬ (Odd a ∧ Odd b) := by
  rintro ⟨⟨k, rfl⟩, ⟨m, rfl⟩⟩
  have := congrArg (Int.cast : ℤ → ZMod 4) h
  push_cast at this
  generalize (k : ZMod 4) = x at this
  generalize (m : ZMod 4) = y at this
  generalize (c : ZMod 4) = z at this
  revert x y z
  decide

theorem minFac_ninety_one : Nat.minFac 91 = 7 := by norm_num

theorem prime_one_thousand_nine : Nat.Prime 1009 := by norm_num

theorem gcd_123456_7890 : Nat.gcd 123456 7890 = 6 := rfl

theorem card_divisors_hundred : (Nat.divisors 100).card = 9 := by decide

theorem totient_hundred : Nat.totient 100 = 40 := by
  rw [show 100 = 2^2*5^2 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime (2^2) (5^2)), Nat.totient_prime_pow Nat.prime_two, Nat.totient_prime_pow (by norm_num : Nat.Prime 5)] <;> norm_num

theorem lcm_twelve_eighteen : Nat.lcm 12 18 = 36 := rfl

theorem carmichael_561_fermat_two : ¬ Nat.Prime 561 ∧ 2 ^ 560 ≡ 1 [MOD 561] := ⟨by norm_num, by decide +kernel⟩

theorem primeFactors_threehundred_sixty : Nat.primeFactors 360 = {2, 3, 5} := by
  rw [show 360 = 2^3*3^2*5 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three, Nat.prime_five.primeFactors] <;> decide

theorem coprime_two_pow_three_pow (m n : ℕ) : Nat.Coprime (2 ^ m) (3 ^ n) := .pow m n (by norm_num)

theorem five_pow_modeq_one_four (n : ℕ) : 5 ^ n ≡ 1 [MOD 4] := by simpa using (by decide : 5 ≡ 1 [MOD 4]).pow n

theorem two_pow_succ_mod_ten_cases (n : ℕ) : 2 ^ (n + 1) % 10 = 2 ∨ 2 ^ (n + 1) % 10 = 4 ∨ 2 ^ (n + 1) % 10 = 6 ∨ 2 ^ (n + 1) % 10 = 8 := by
  induction n with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

theorem three_pow_four_mul_modeq_one_ten (n : ℕ) : 3 ^ (4 * n) ≡ 1 [MOD 10] := by
  rw [pow_mul]
  simpa using (show 3 ^ 4 ≡ 1 [MOD 10] by decide).pow n

theorem not_three_dvd_two_pow (n : ℕ) : ¬ 3 ∣ 2 ^ n := by
  intro h
  have := Nat.prime_three.dvd_of_dvd_pow h
  omega

theorem coprime_two_mul_add_one_mul_self_succ (n : ℕ) : Nat.Coprime (2 * n + 1) (n * (n + 1)) := Nat.dvd_one.mp ((Nat.dvd_add_right ((Nat.gcd_dvd_right (2*n+1) (n*(n+1))).mul_left 4)).mp (by rw [show 4*(n*(n+1))+1 = (2*n+1)*(2*n+1) by ring]; exact (Nat.gcd_dvd_left (2*n+1) (n*(n+1))).mul_right _))

theorem add_one_dvd_pow_two_mul_sub_one (a : ℤ) (n : ℕ) : a + 1 ∣ a ^ (2 * n) - 1 := by
  rw [pow_mul]
  exact dvd_trans (show a + 1 ∣ a ^ 2 - 1 from ⟨a - 1, by ring⟩) (by simpa using sub_dvd_pow_sub_pow (a ^ 2) 1 n)

theorem forty_two_dvd_pow_seven_sub_self (n : ℤ) : 42 ∣ n ^ 7 - n := by
  have h : ∀ x : ZMod 42, x ^ 7 - x = 0 := by decide
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ (7 : ℕ) - n) 42).mp (by push_cast; exact h n)

theorem primeCounting_ten : Nat.primeCounting 10 = 4 := by decide

theorem prime_sum_two_squares_cases (p x y : ℕ) (hp : p.Prime) (h : x ^ 2 + y ^ 2 = p) : p = 2 ∨ p % 4 = 1 := by
  have key : ∀ z : ℕ, z^2 % 4 = 0 ∨ z^2 % 4 = 1 := fun z => by
    rcases (by omega : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3) with h | h | h | h <;> simp [pow_two, Nat.mul_mod, h]
  have := key x
  have := key y
  have := hp.eq_two_or_odd
  generalize x^2 = a at *
  generalize y^2 = b at *
  omega

theorem sophie_germain_identity (a b : ℤ) : a ^ 4 + 4 * b ^ 4 = (a ^ 2 + 2 * a * b + 2 * b ^ 2) * (a ^ 2 - 2 * a * b + 2 * b ^ 2) := by
  ring

theorem nat_fourth_pow_mod_ten_cases (n : ℕ) : n ^ 4 % 10 = 0 ∨ n ^ 4 % 10 = 1 ∨ n ^ 4 % 10 = 5 ∨ n ^ 4 % 10 = 6 := by
  rw [Nat.pow_mod]
  have : n % 10 < 10 := by omega
  interval_cases n % 10 <;> simp

theorem cube_injective_zmod_ten : ∀ a b : ZMod 10, a ^ 3 = b ^ 3 → a = b := by decide

theorem perfect_twenty_eight : Nat.Perfect 28 := ⟨by decide, by decide⟩

theorem amicable_220_284 : ∑ d ∈ Nat.properDivisors 220, d = 284 ∧ ∑ d ∈ Nat.properDivisors 284, d = 220 := by decide +kernel

theorem mersenne_primality_examples : Nat.Prime (2 ^ 13 - 1) ∧ ¬ Nat.Prime (2 ^ 11 - 1) := by norm_num

theorem int_eq_or_eq_neg_of_dvd_dvd (a b : ℤ) (h1 : a ∣ b) (h2 : b ∣ a) : a = b ∨ a = -b := Int.natAbs_eq_natAbs_iff.mp (Int.natAbs_eq_of_dvd_dvd h1 h2)

theorem dvd_sub_of_dvd_sub_sub (n a b c : ℤ) (h1 : n ∣ a - b) (h2 : n ∣ a - c) : n ∣ b - c := by simpa using dvd_sub h2 h1

theorem coprime_sq_add_self_add_one_mul_self_succ (n : ℕ) : Nat.Coprime (n ^ 2 + n + 1) (n * (n + 1)) := by
  rw [show n^2+n+1 = n*(n+1)+1 by ring]
  simp

theorem sum_divisors_two_pow (k : ℕ) : ∑ d ∈ Nat.divisors (2 ^ k), d = 2 ^ (k + 1) - 1 := by
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  induction k with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ 2 (n+1)]; omega

theorem int_sq_mod_nine (n : ℤ) : n ^ 2 % 9 = 0 ∨ n ^ 2 % 9 = 1 ∨ n ^ 2 % 9 = 4 ∨ n ^ 2 % 9 = 7 := by
  rw [pow_two, Int.mul_emod]
  have : 0 ≤ n % 9 := by omega
  have : n % 9 < 9 := by omega
  interval_cases n % 9 <;> omega

theorem int_sq_add_sq_mod_four (x y : ℤ) : (x ^ 2 + y ^ 2) % 4 = 0 ∨ (x ^ 2 + y ^ 2) % 4 = 1 ∨ (x ^ 2 + y ^ 2) % 4 = 2 := by
  rcases Int.even_or_odd x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases Int.even_or_odd y with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> ring_nf <;> omega

theorem prime_mod_three_cases (p : ℕ) (hp : p.Prime) (h : p ≠ 3) : p % 3 = 1 ∨ p % 3 = 2 := by
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).not.2 (Ne.symm h)
  omega

theorem prime_mod_five_cases (p : ℕ) (hp : p.Prime) (h : p ≠ 5) : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by
  have := mt (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).1 h.symm
  omega

theorem two_dvd_fib_iff_three_dvd (n : ℕ) : 2 ∣ Nat.fib n ↔ 3 ∣ n := by
  constructor
  · intro h2
    have hg := Nat.fib_gcd 3 n
    rw [Nat.gcd_eq_left (show Nat.fib 3 ∣ Nat.fib n from h2)] at hg
    rcases (Nat.dvd_prime Nat.prime_three).1 (Nat.gcd_dvd_left 3 n) with h1 | h3
    · rw [h1] at hg
      exact absurd hg (by decide)
    · rw [← h3]; exact Nat.gcd_dvd_right 3 n
  · exact fun h3 => Nat.fib_dvd 3 n h3

theorem thirteen_dvd_int_pow_twelve_sub_one (n : ℤ) (h : ¬ (13 : ℤ) ∣ n) : (13 : ℤ) ∣ n ^ 12 - 1 := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have h1 : (n : ZMod 13) ≠ 0 := fun h0 => h (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd n 13).mp h0)
  have h2 := ZMod.pow_card_sub_one_eq_one h1
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mp (by push_cast; simp_all : ((n^12 - 1 : ℤ) : ZMod 13) = 0)

theorem twentyfour_dvd_odd_cube_sub_self (n : ℤ) (h : Odd n) : (24 : ℤ) ∣ n ^ 3 - n := by
  obtain ⟨k, rfl⟩ := h
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).1
  push_cast
  generalize (k : ZMod 24) = x
  revert x
  decide

theorem two_dvd_choose_two_mul_self (n : ℕ) (hn : 0 < n) : 2 ∣ Nat.choose (2 * n) n := Nat.two_dvd_centralBinom_of_one_le hn

theorem card_divisors_sixty : (Nat.divisors 60).card = 12 := by decide

theorem sum_divisors_twelve : ∑ d ∈ Nat.divisors 12, d = 28 := by decide

theorem gcd_1071_462 : Nat.gcd 1071 462 = 21 := rfl

theorem lcm_eighty_four_ninety : Nat.lcm 84 90 = 1260 := rfl

theorem linear_congruence_three_four_mod_seven (x : ℤ) : 3 * x ≡ 4 [ZMOD 7] ↔ x ≡ 6 [ZMOD 7] := by
  unfold Int.ModEq
  omega

theorem crt_three_five_iff_mod_fifteen (x : ℤ) : (x ≡ 2 [ZMOD 3] ∧ x ≡ 3 [ZMOD 5]) ↔ x ≡ 8 [ZMOD 15] := by
  unfold Int.ModEq
  omega

theorem prime_seven_thousand_nine_hundred_nineteen : Nat.Prime 7919 := by
  norm_num

theorem primeCounting_twenty : Nat.primeCounting 20 = 8 := by norm_num [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]

theorem add_dvd_pow_two_mul_sub_pow_two_mul (a b : ℤ) (n : ℕ) : a + b ∣ a ^ (2 * n) - b ^ (2 * n) := by
  rw [pow_mul, pow_mul]
  exact (Dvd.intro (a - b) (by ring)).trans (sub_dvd_pow_sub_pow _ _ _)

theorem nine_dvd_four_pow_add_fifteen_mul_sub_one (n : ℕ) : (9 : ℤ) ∣ 4 ^ n + 15 * (n : ℤ) - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

theorem sixty_four_dvd_nine_pow_sub_eight_mul_sub_one (n : ℕ) : (64 : ℤ) ∣ 9 ^ n - 8 * (n : ℤ) - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    exact ih.elim fun c hc => ⟨9 * c + k, by push_cast [pow_succ]; linarith⟩

theorem prime_dvd_two_pow_pred_sub_one (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : (p : ℤ) ∣ 2 ^ (p - 1) - 1 := by
  have : IsCoprime (2:ℤ) p := by
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes Nat.prime_two hp).mpr h.symm)
  exact Int.modEq_iff_dvd.mp (Int.ModEq.pow_card_sub_one_eq_one hp this).symm

theorem exists_sq_modeq_neg_one_of_prime_one_mod_four (p : ℕ) (hp : p.Prime) (h : p % 4 = 1) : ∃ x : ℤ, x ^ 2 ≡ -1 [ZMOD p] := by
  haveI := Fact.mk hp
  obtain ⟨y, hy⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p % 4 ≠ 3)
  exact ⟨y.val, (ZMod.intCast_eq_intCast_iff _ _ p).mp (by simp [hy, sq])⟩

theorem totient_two_mul_prime (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : Nat.totient (2 * p) = p - 1 := by
  rw [Nat.totient_mul ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm h)), Nat.totient_prime hp, Nat.totient_two, one_mul]

theorem not_prime_pow_four_add_sq_add_one (n : ℕ) (h : 1 < n) : ¬ Nat.Prime (n ^ 4 + n ^ 2 + 1) := by
  intro hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show (m+2)^4 + (m+2)^2 + 1 = (m^2+5*m+7)*(m^2+3*m+3) by ring] at hp
  rcases Nat.prime_mul_iff.mp hp with ⟨_, h2⟩ | ⟨_, h2⟩ <;> nlinarith

theorem not_prime_cube_add_one (n : ℕ) (h : 1 < n) : ¬ Nat.Prime (n ^ 3 + 1) := by
  intro hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rcases hp.eq_one_or_self_of_dvd (m + 3) ⟨m^2 + 3*m + 3, by ring⟩ with h1 | h2 <;>
    nlinarith [Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2)]

theorem eq_succ_of_prime_sq_sub_sq (a b : ℕ) (h : Nat.Prime (a ^ 2 - b ^ 2)) : a = b + 1 := by
  rcases le_or_gt a b with hn | hn
  · simp [Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left hn 2), Nat.not_prime_zero] at h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn
  have h4 : (b + k + 1) ^ 2 = b ^ 2 + (k + 1) * (2 * b + k + 1) := by ring
  rw [show (b + k + 1) ^ 2 - b ^ 2 = (k + 1) * (2 * b + k + 1) by omega] at h
  rcases Nat.prime_mul_iff.mp h with ⟨hp, h5⟩ | ⟨hp, h5⟩ <;> omega

theorem not_perfect_of_prime (p : ℕ) (hp : p.Prime) : ¬ Nat.Perfect p := fun ⟨h1, _⟩ => hp.one_lt.ne (by rwa [hp.properDivisors, Finset.sum_singleton] at h1)

theorem abundant_twelve : 12 < ∑ d ∈ Nat.properDivisors 12, d := by
  decide

theorem zmod_thirteen_cube_cases (x : ZMod 13) : x ^ 3 = 0 ∨ x ^ 3 = 1 ∨ x ^ 3 = 5 ∨ x ^ 3 = 8 ∨ x ^ 3 = 12 := by
  revert x
  decide

theorem exists_diff_of_squares_iff (n : ℤ) : (∃ a b : ℤ, a ^ 2 - b ^ 2 = n) ↔ n % 4 ≠ 2 := by
  constructor
  · rintro ⟨a, b, rfl⟩
    have key : ∀ x : ℤ, x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := fun x => by
      rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h | h | h | h <;>
        simp [pow_two, Int.mul_emod, h]
    have := key a
    have := key b
    omega
  · intro h
    rcases (by omega : n % 2 = 1 ∨ n % 4 = 0) with h1 | h1
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      exact ⟨k + 1, k, by ring⟩
    · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k := ⟨n / 4, by omega⟩
      exact ⟨k + 1, k - 1, by ring⟩

theorem pow_totient_add_pow_totient_modeq_one (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (h : Nat.Coprime a b) : a ^ Nat.totient b + b ^ Nat.totient a ≡ 1 [MOD a * b] := (Nat.modEq_and_modEq_iff_modEq_mul h).1 ⟨by simpa using (Nat.modEq_zero_iff_dvd.2 (dvd_pow_self a (Nat.totient_pos.2 hb).ne')).add (Nat.ModEq.pow_totient h.symm), by simpa using (Nat.ModEq.pow_totient h).add (Nat.modEq_zero_iff_dvd.2 (dvd_pow_self b (Nat.totient_pos.2 ha).ne'))⟩

theorem generalized_crt_int_iff (a b m n : ℤ) : (∃ x : ℤ, x ≡ a [ZMOD m] ∧ x ≡ b [ZMOD n]) ↔ (Int.gcd m n : ℤ) ∣ a - b := by
  constructor
  · rintro ⟨x, hx1, hx2⟩
    simpa using dvd_sub ((Int.gcd_dvd_left ..).trans hx1.dvd) ((Int.gcd_dvd_right ..).trans hx2.dvd)
  · rintro ⟨k, hk⟩
    rw [Int.gcd_eq_gcd_ab] at hk
    exact ⟨a - m * Int.gcdA m n * k, Int.modEq_iff_dvd.2 ⟨Int.gcdA m n * k, by ring⟩,
      Int.modEq_iff_dvd.2 ⟨-(Int.gcdB m n * k), by linear_combination -hk⟩⟩

theorem coprime_iff_no_common_prime_divisor (a b : ℕ) : Nat.Coprime a b ↔ ∀ p : ℕ, p.Prime → p ∣ a → ¬ p ∣ b := ⟨fun h p hp hpa hpb => hp.not_dvd_one (Nat.Coprime.gcd_eq_one h ▸ Nat.dvd_gcd hpa hpb), Nat.coprime_of_dvd⟩

theorem int_gcd_add_sub_dvd_two_mul_gcd (a b : ℤ) : Int.gcd (a + b) (a - b) ∣ 2 * Int.gcd a b := by
  have ha : (Int.gcd (a+b) (a-b) : ℤ) ∣ a + b := Int.gcd_dvd_left ..
  have hb : (Int.gcd (a+b) (a-b) : ℤ) ∣ a - b := Int.gcd_dvd_right ..
  have h : Int.gcd (a+b) (a-b) ∣ Int.gcd (2*a) (2*b) :=
    Int.dvd_gcd (by convert dvd_add ha hb using 1; ring) (by convert dvd_sub ha hb using 1; ring)
  rw [Int.gcd_mul_left] at h
  simpa using h

theorem four_dvd_sum_three_squares_imp (x y z : ℤ) (h : 4 ∣ x ^ 2 + y ^ 2 + z ^ 2) : 2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z := by
  have key : ∀ a : ℤ, 2 ∣ a ∧ a^2 % 4 = 0 ∨ a^2 % 4 = 1 := by
    intro a
    rcases Int.even_or_odd' a with ⟨k, rfl | rfl⟩ <;> ring_nf <;> omega
  have := key x
  have := key y
  have := key z
  omega

theorem not_sq_mul_self_succ (n : ℕ) (hn : 0 < n) : ¬ ∃ k : ℕ, k ^ 2 = n * (n + 1) := by
  rintro ⟨k, hk⟩
  rcases Nat.lt_or_ge n k with h | h
  · nlinarith [Nat.mul_le_mul (Nat.succ_le_of_lt h) (Nat.succ_le_of_lt h)]
  · nlinarith [Nat.mul_le_mul h h]

theorem prime_pow_modeq_pow_imp_modeq (p : ℕ) (hp : p.Prime) (a b : ℤ) (h : a ^ p ≡ b ^ p [ZMOD p]) : a ≡ b [ZMOD p] := by
  haveI := Fact.mk hp
  simpa [← ZMod.intCast_eq_intCast_iff, ZMod.pow_card] using h

theorem mul_pow_pred_pred_modeq_one (p : ℕ) (hp : p.Prime) (a : ℤ) (h : ¬ (p : ℤ) ∣ a) : a * a ^ (p - 2) ≡ 1 [ZMOD p] := by
  have := Int.ModEq.pow_card_sub_one_eq_one hp ((Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd.mpr h).symm
  rwa [show p - 1 = p - 2 + 1 by have := hp.two_le; omega, pow_succ'] at this

theorem wilson_factorial_sub_two_modeq_one (p : ℕ) (hp : p.Prime) : (((p - 2).factorial : ℕ) : ℤ) ≡ 1 [ZMOD p] := by
  haveI := Fact.mk hp
  have h := ZMod.wilsons_lemma (p := p)
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  rw [show q + 2 - 1 = q + 1 by omega, Nat.factorial_succ] at h
  have := ZMod.natCast_self (q+2)
  rw [Nat.add_sub_cancel, ← ZMod.intCast_eq_intCast_iff]
  push_cast at *
  linear_combination (-1) * h + (q.factorial : ZMod (q+2)) * this

theorem primeFactors_mul_of_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) : (p * q).primeFactors = {p, q} := by
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors, ← Finset.insert_eq]

theorem not_seven_dvd_two_pow_add_one (n : ℕ) : ¬ 7 ∣ 2 ^ n + 1 := by
  have : 2 ^ n % 7 = 1 ∨ 2 ^ n % 7 = 2 ∨ 2 ^ n % 7 = 4 := by
    induction n with
    | zero => decide
    | succ k ih =>
      rw [pow_succ]
      omega
  omega

theorem three_pow_six_mul_modeq_one_seven (n : ℕ) : 3 ^ (6 * n) ≡ 1 [MOD 7] := by
  rw [pow_mul]
  simpa using (show 3 ^ 6 ≡ 1 [MOD 7] by decide).pow n

theorem seven_pow_four_mul_succ_mod_ten (n : ℕ) : 7 ^ (4 * n + 1) % 10 = 7 := by rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num

theorem sum_two_squares_mul_closed (m n : ℤ) (hm : ∃ a b : ℤ, a ^ 2 + b ^ 2 = m) (hn : ∃ c d : ℤ, c ^ 2 + d ^ 2 = n) : ∃ e f : ℤ, e ^ 2 + f ^ 2 = m * n := by
  obtain ⟨a, b, rfl⟩ := hm
  obtain ⟨c, d, rfl⟩ := hn
  exact ⟨a*c - b*d, a*d + b*c, by ring⟩

theorem odd_int_sq_mod_sixteen (n : ℤ) (h : Odd n) : n ^ 2 % 16 = 1 ∨ n ^ 2 % 16 = 9 := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self k
  rw [show (2*k+1)^2 = 8*m+1 by linarith]
  omega

theorem int_pow_six_mod_nine_of_not_dvd_three (n : ℤ) (h : ¬ (3 : ℤ) ∣ n) : n ^ 6 % 9 = 1 := by
  rw [show n ^ 6 % 9 = (n % 9) ^ 6 % 9 from (Int.mod_modEq n 9).symm.pow 6]
  rcases (by omega : n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 7 ∨ n % 9 = 8) with h | h | h | h | h | h <;> rw [h] <;> norm_num

theorem odd_prime_mod_eight_cases (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
  have := Nat.odd_iff.1 (hp.odd_of_ne_two h)
  omega

theorem dvd_2730_pow_thirteen_sub_self (n : ℤ) : (2730 : ℤ) ∣ n ^ 13 - n := by
  have h2 : (2:ℤ) ∣ n^13 - n := by
    rw [Int.dvd_iff_emod_eq_zero]
    have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases h with h|h <;> simp [h, pow_succ, Int.sub_emod, Int.mul_emod]
  have h3 : (3:ℤ) ∣ n^13 - n := by
    rw [Int.dvd_iff_emod_eq_zero]
    have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases h with h|h|h <;> simp [h, pow_succ, Int.sub_emod, Int.mul_emod]
  have h5 : (5:ℤ) ∣ n^13 - n := by
    rw [Int.dvd_iff_emod_eq_zero]
    have : 0 ≤ n % 5 := by omega
    have : n % 5 < 5 := by omega
    interval_cases h : n % 5 <;> simp [h, pow_succ, Int.sub_emod, Int.mul_emod]
  have h7 : (7:ℤ) ∣ n^13 - n := by
    rw [Int.dvd_iff_emod_eq_zero]
    have : 0 ≤ n % 7 := by omega
    have : n % 7 < 7 := by omega
    interval_cases h : n % 7 <;> simp [h, pow_succ, Int.sub_emod, Int.mul_emod]
  have h13 : (13:ℤ) ∣ n^13 - n := by
    rw [Int.dvd_iff_emod_eq_zero]
    have : 0 ≤ n % 13 := by omega
    have : n % 13 < 13 := by omega
    interval_cases h : n % 13 <;> simp [h, pow_succ, Int.sub_emod, Int.mul_emod]
  generalize n^13 - n = x at *
  omega

theorem totient_thirty_six : Nat.totient 36 = 12 := by decide

end NumberTheory
