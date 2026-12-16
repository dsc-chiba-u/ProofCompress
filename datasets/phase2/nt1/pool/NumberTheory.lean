import Mathlib

namespace NumberTheory

theorem dvd_of_dvd_add_of_dvd_left (a b c : ℤ) (h : a ∣ b + c) (hb : a ∣ b) : a ∣ c := by
  exact (dvd_add_right hb).mp h

theorem gcd_add_mul_self_right (a b k : ℕ) : Nat.gcd a (b + k * a) = Nat.gcd a b := by
  first
    | exact Nat.gcd_add_mul_self a b k
    | exact Nat.gcd_add_mul_right_right a b k
    | (rw [Nat.gcd_rec a (b + k * a), Nat.gcd_rec a b, Nat.add_mul_mod_self_right])
    | simp

theorem coprime_self_succ (n : ℕ) : Nat.Coprime n (n + 1) := by
  first
    | exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
    | simp
    | (unfold Nat.Coprime; simp)

theorem int_sq_mod_four (n : ℤ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h <;> rw [pow_two, Int.mul_emod, h] <;> norm_num

theorem odd_int_sq_mod_eight (n : ℤ) (h : Odd n) : n ^ 2 % 8 = 1 := by
  obtain ⟨k, hk⟩ := h
  have h8 : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  have key : n^2 % 8 = ((n%8)*(n%8)) % 8 := by
    rw [pow_two, Int.mul_emod]
  rcases h8 with h | h | h | h <;> rw [key, h] <;> norm_num

theorem six_dvd_cube_sub_self (n : ℤ) : 6 ∣ n ^ 3 - n := by
  rw [Int.dvd_iff_emod_eq_zero]
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;>
    simp [h, pow_succ, Int.sub_emod, Int.mul_emod]

theorem six_dvd_three_consecutive_product (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  apply Nat.dvd_of_mod_eq_zero
  have h6 : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases h : n % 6 <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem three_dvd_cube_add_two_mul (n : ℤ) : 3 ∣ n ^ 3 + 2 * n := by
  have h : ∀ x : ZMod 3, x^3 + 2*x = 0 := by decide
  have h2 : (((n ^ 3 + 2 * n : ℤ)) : ZMod 3) = 0 := by
    push_cast
    exact h _
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h2

theorem fermat_little_int_modeq (p : ℕ) (hp : p.Prime) (a : ℤ) : a ^ p ≡ a [ZMOD p] := by
  haveI := Fact.mk hp
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  exact ZMod.pow_card _

theorem wilson_int_modeq (p : ℕ) (hp : p.Prime) : (((p - 1).factorial : ℕ) : ℤ) ≡ -1 [ZMOD p] := by
  haveI := Fact.mk hp
  have h := ZMod.wilsons_lemma (p := p)
  apply (ZMod.intCast_eq_intCast_iff _ _ p).1
  push_cast
  exact h

theorem prime_dvd_sq_sub_one_imp (p : ℕ) (hp : p.Prime) (a : ℤ) (h : (p : ℤ) ∣ a ^ 2 - 1) : (p : ℤ) ∣ a - 1 ∨ (p : ℤ) ∣ a + 1 := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h2 : a ^ 2 - 1 = (a - 1) * (a + 1) := by ring
  rw [h2] at h
  exact hp'.dvd_or_dvd h

theorem prime_dvd_factorial_add_one_lt (n p : ℕ) (hp : p.Prime) (h : p ∣ n.factorial + 1) : n < p := by
  by_contra hlt
  have hle : p ≤ n := not_lt.mp hlt
  have h1 : p ∣ n.factorial := Nat.dvd_factorial hp.pos hle
  have h3 : p ∣ 1 := by
    first
      | exact (Nat.dvd_add_right h1).mp h
      | exact (Nat.dvd_add_iff_right h1).mpr h
      | exact (Nat.dvd_add_right_iff_of_dvd h1).mp h
      | simpa using Nat.dvd_sub h h1
      | simpa using (Nat.dvd_sub' h h1)
  have h4 := Nat.le_of_dvd one_pos h3
  have h5 := hp.one_lt
  omega

theorem prime_gt_three_mod_six (p : ℕ) (hp : p.Prime) (h : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd 2 hd with h1 | h1 <;> omega
  have h3 : ¬ 3 ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd 3 hd with h1 | h1 <;> omega
  omega

theorem int_gcd_add_sub_dvd_two (a b : ℤ) (h : Int.gcd a b = 1) : Int.gcd (a + b) (a - b) ∣ 2 := by
  have hl : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ a + b := Int.gcd_dvd_left ..
  have hr : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ a - b := Int.gcd_dvd_right ..
  have h1 : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ 2 * a := by
    have e : 2 * a = (a + b) + (a - b) := by ring
    rw [e]
    exact dvd_add hl hr
  have h2 : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ 2 * b := by
    have e : 2 * b = (a + b) - (a - b) := by ring
    rw [e]
    exact dvd_sub hl hr
  have h3 : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ ((Int.gcd (2*a) (2*b) : ℕ) : ℤ) := by
    first
      | exact Int.dvd_gcd h1 h2
      | exact Int.dvd_coe_gcd h1 h2
  have h4 : Int.gcd (2*a) (2*b) = 2 := by
    rw [Int.gcd_mul_left, h]
    rfl
  rw [h4] at h3
  exact_mod_cast h3

theorem chinese_remainder_exists (m n a b : ℕ) (h : Nat.Coprime m n) : ∃ x : ℕ, x ≡ a [MOD m] ∧ x ≡ b [MOD n] := by
  exact ⟨(Nat.chineseRemainder h a b).1, (Nat.chineseRemainder h a b).2⟩

theorem exists_inverse_mod_of_coprime (a n : ℕ) (h : Nat.Coprime a n) : ∃ x : ℕ, a * x ≡ 1 [MOD n] := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : a = 1 := Nat.coprime_zero_right a |>.mp h
    exact ⟨1, by simp [h1, Nat.ModEq]⟩
  · haveI : NeZero n := ⟨by omega⟩
    refine ⟨(((ZMod.unitOfCoprime a h)⁻¹ : (ZMod n)ˣ) : ZMod n).val, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    simp only [Nat.cast_mul, Nat.cast_one, ZMod.natCast_zmod_val]
    have h2 : ((ZMod.unitOfCoprime a h : (ZMod n)ˣ) : ZMod n) = (a : ZMod n) :=
      ZMod.coe_unitOfCoprime a h
    rw [← h2]
    exact Units.mul_inv _

theorem card_divisors_prime_pow (p k : ℕ) (hp : p.Prime) : (Nat.divisors (p ^ k)).card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

theorem sum_divisors_prime (p : ℕ) (hp : p.Prime) : ∑ d ∈ Nat.divisors p, d = p + 1 := by
  rw [Nat.Prime.divisors hp, Finset.sum_pair hp.one_lt.ne]
  omega

theorem sum_divisors_prime_pow (p k : ℕ) (hp : p.Prime) : ∑ d ∈ Nat.divisors (p ^ k), d = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

theorem nine_dvd_ten_pow_sub_one (n : ℕ) : (9 : ℤ) ∣ 10 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨10 * k + 1, by rw [pow_succ]; linarith⟩

theorem seven_dvd_three_pow_add_two_pow (n : ℕ) : 7 ∣ 3 ^ (2 * n + 1) + 2 ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    have h1 : 3^(2*(n+1)+1) = 9 * 3^(2*n+1) := by ring
    have h2 : 2^(n+1+2) = 2 * 2^(n+2) := by ring
    rw [h1, h2]
    exact ⟨2*k + 3^(2*n+1), by omega⟩

theorem freshman_dream_int_modeq (p : ℕ) (hp : p.Prime) (a b : ℤ) : (a + b) ^ p ≡ a ^ p + b ^ p [ZMOD p] := by
  have := Fact.mk hp
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  apply add_pow_char

theorem sq_modeq_prime_cases (p : ℕ) (hp : p.Prime) (x y : ℤ) (h : x ^ 2 ≡ y ^ 2 [ZMOD p]) : x ≡ y [ZMOD p] ∨ x ≡ -y [ZMOD p] := by
  have hp' : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have h1 : (p:ℤ) ∣ y^2 - x^2 := Int.modEq_iff_dvd.mp h
  have h2 : (p:ℤ) ∣ (y - x) * (y + x) := by
    have : (y - x) * (y + x) = y^2 - x^2 := by ring
    rw [this]; exact h1
  rcases hp'.dvd_or_dvd h2 with h3 | h3
  · left
    exact Int.modEq_iff_dvd.mpr h3
  · right
    apply Int.modEq_iff_dvd.mpr
    have : -y - x = -(y + x) := by ring
    rw [this]
    exact (dvd_neg).mpr h3

theorem bezout_int_gcd_exists (a b : ℤ) : ∃ x y : ℤ, a * x + b * y = (Int.gcd a b : ℤ) := by
  exact ⟨Int.gcdA a b, Int.gcdB a b, (Int.gcd_eq_gcd_ab a b).symm⟩

theorem gcd_dvd_lcm_nat (a b : ℕ) : Nat.gcd a b ∣ Nat.lcm a b := by
  exact dvd_trans (Nat.gcd_dvd_left a b) (Nat.dvd_lcm_left a b)

theorem card_multiples_in_Icc (n d : ℕ) (hd : 0 < d) : ((Finset.Icc 1 n).filter (fun k => d ∣ k)).card = n / d := by
  have h : Finset.Icc 1 n = Finset.Ioc 0 n := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [h]
  exact Nat.Ioc_filter_dvd_card_eq_div n d

theorem fib_coprime_fib_succ (n : ℕ) : Nat.Coprime (Nat.fib n) (Nat.fib (n + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    show Nat.Coprime (Nat.fib (n+1)) (Nat.fib (n+2))
    rw [Nat.fib_add_two]
    exact (Nat.coprime_add_self_right).2 ih.symm

theorem coprime_mul_eq_sq_left_sq (a b c : ℕ) (h : Nat.Coprime a b) (hab : a * b = c ^ 2) : ∃ k : ℕ, a = k ^ 2 := by
  have hu : IsUnit (gcd a b) := Nat.isUnit_iff.mpr h
  obtain ⟨d, hd⟩ := exists_associated_pow_of_mul_eq_pow hu hab
  exact ⟨d, (associated_iff_eq.mp hd).symm⟩

theorem two_dvd_sq_add_self (n : ℕ) : 2 ∣ n ^ 2 + n := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨2*k^2+k, by subst hk; ring⟩
  · exact ⟨2*k^2+3*k+1, by subst hk; ring⟩

theorem prime_dvd_two_pow_sub_two (p : ℕ) (hp : p.Prime) : (p : ℤ) ∣ 2 ^ p - 2 := by
  haveI := Fact.mk hp
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
  push_cast
  rw [ZMod.pow_card]
  exact sub_self _

theorem thirty_dvd_fifth_pow_sub_self (n : ℤ) : 30 ∣ n ^ 5 - n := by
  have h1 : n ≡ n % 30 [ZMOD 30] := (Int.mod_modEq n 30).symm
  have h2 := (h1.pow 5).sub h1
  apply (Int.modEq_zero_iff_dvd).mp
  refine h2.trans ?_
  have hl : 0 ≤ n % 30 := Int.emod_nonneg n (by norm_num)
  have hu : n % 30 < 30 := Int.emod_lt_of_pos n (by norm_num)
  generalize n % 30 = r at hl hu ⊢
  interval_cases r <;> first | decide | norm_num [Int.ModEq]

theorem fermat_pow_sub_one_modeq (p : ℕ) (hp : p.Prime) (a : ℤ) (h : ¬ (p : ℤ) ∣ a) : a ^ (p - 1) ≡ 1 [ZMOD p] := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hc : IsCoprime a (p : ℤ) := by
    first
    | exact (hp'.irreducible.coprime_iff_not_dvd.mpr h).symm
    | exact ((Irreducible.coprime_iff_not_dvd hp'.irreducible).mpr h).symm
    | exact (Prime.coprime_iff_not_dvd hp' |>.mpr h).symm
  exact Int.ModEq.pow_card_sub_one_eq_one hp hc

theorem minFac_sq_le_of_not_prime (n : ℕ) (h1 : 1 < n) (h : ¬ n.Prime) : n.minFac ^ 2 ≤ n := by
  exact Nat.minFac_sq_le_self (by omega) h

theorem arbitrarily_long_prime_free_run (n : ℕ) : ∃ m : ℕ, 2 ≤ m ∧ ∀ k < n, ¬ Nat.Prime (m + k) := by
  refine ⟨(n+1).factorial + 2, by omega, ?_⟩
  intro k hk hp
  have hd : (k+2) ∣ (n+1).factorial := Nat.dvd_factorial (by omega) (by omega)
  have heq : (n+1).factorial + 2 + k = (n+1).factorial + (k+2) := by ring
  have h2 : (k+2) ∣ (n+1).factorial + 2 + k := by
    rw [heq]
    exact (Nat.dvd_add_right hd).mpr (dvd_refl _)
  have := (Nat.dvd_prime hp).mp h2
  have hpos := Nat.factorial_pos (n+1)
  omega

theorem int_sq_mod_three (n : ℤ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rw [pow_two, Int.mul_emod]
  rcases h with h | h | h <;> simp [h]

theorem no_sum_two_squares_four_k_add_three (x y k : ℤ) : x ^ 2 + y ^ 2 ≠ 4 * k + 3 := by
  intro h
  have hx : x^2 % 4 = 0 ∨ x^2 % 4 = 1 := by
    have : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases this with h1|h1|h1|h1 <;> simp [pow_two, Int.mul_emod, h1]
  have hy : y^2 % 4 = 0 ∨ y^2 % 4 = 1 := by
    have : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
    rcases this with h1|h1|h1|h1 <;> simp [pow_two, Int.mul_emod, h1]
  generalize x^2 = a at *
  generalize y^2 = b at *
  omega

theorem coprime_self_sq_add_one (n : ℕ) : Nat.Coprime n (n ^ 2 + 1) := by
  show Nat.gcd n (n^2+1) = 1
  have h1 : Nat.gcd n (n^2+1) ∣ n := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd n (n^2+1) ∣ n^2+1 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd n (n^2+1) ∣ n^2 := Dvd.dvd.pow h1 (by norm_num)
  have h4 : Nat.gcd n (n^2+1) ∣ 1 := (Nat.dvd_add_right h3).mp h2
  exact Nat.dvd_one.mp h4

theorem gcd_two_mul_add_one_nine_mul_add_four (n : ℕ) : Nat.gcd (2 * n + 1) (9 * n + 4) = 1 := by
  have h1 : Nat.gcd (2 * n + 1) (9 * n + 4) ∣ 2 * n + 1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (2 * n + 1) (9 * n + 4) ∣ 9 * n + 4 := Nat.gcd_dvd_right _ _
  have h3 := Dvd.dvd.mul_left h1 9
  have h4 := Dvd.dvd.mul_left h2 2
  have e : 9 * (2 * n + 1) = 2 * (9 * n + 4) + 1 := by ring
  rw [e] at h3
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h4).mp h3)

theorem nat_modeq_nine_digit_sum (n : ℕ) : n ≡ (Nat.digits 10 n).sum [MOD 9] := by
  first
    | exact Nat.modEq_nine_digits_sum n
    | exact Nat.modEq_digits_sum 9 10 (by norm_num) n

theorem prime_dvd_prime_pow_eq (p q k : ℕ) (hp : p.Prime) (hq : q.Prime) (h : p ∣ q ^ k) : p = q := by
  exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)

theorem three_dvd_one_of_three_consecutive (n : ℕ) : 3 ∣ n ∨ 3 ∣ n + 1 ∨ 3 ∣ n + 2 := by
  omega

theorem linear_diophantine_solvable_iff (a b c : ℤ) : (∃ x y : ℤ, a * x + b * y = c) ↔ (Int.gcd a b : ℤ) ∣ c := by
  constructor
  · rintro ⟨x, y, h⟩
    have hA : (Int.gcd a b : ℤ) ∣ a := Int.gcd_dvd_left a b
    have hB : (Int.gcd a b : ℤ) ∣ b := Int.gcd_dvd_right a b
    rw [← h]
    exact dvd_add (dvd_mul_of_dvd_left hA x) (dvd_mul_of_dvd_left hB y)
  · rintro ⟨k, hk⟩
    refine ⟨Int.gcdA a b * k, Int.gcdB a b * k, ?_⟩
    have h := Int.gcd_eq_gcd_ab a b
    rw [hk]
    linear_combination (-k) * h

theorem lcm_self_succ (n : ℕ) : Nat.lcm n (n + 1) = n * (n + 1) := by
  have h : Nat.Coprime n (n + 1) := by
    first
      | exact (Nat.coprime_succ_self n).symm
      | simp [Nat.Coprime]
      | simp
  exact Nat.Coprime.lcm_eq_mul h

theorem sum_div_divisors_eq_sum_divisors (n : ℕ) : ∑ d ∈ n.divisors, n / d = ∑ d ∈ n.divisors, d := by
  first
  | exact Nat.sum_div_divisors n (fun d => d)
  | (have h := Nat.sum_div_divisors n (fun d => d)
     simpa using h)
  | (have h1 := Nat.sum_divisorsAntidiagonal (fun a b => b) (n := n)
     have h2 := Nat.sum_divisorsAntidiagonal (fun a b => a) (n := n)
     rw [← h1, ← h2]
     rw [← Nat.map_swap_divisorsAntidiagonal, Finset.sum_map]
     rfl)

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
  have h1 : ((a : ZMod 3))^2 + ((b : ZMod 3))^2 = ((c : ZMod 3))^2 := by
    exact_mod_cast congrArg (fun t : ℤ => (t : ZMod 3)) h
  have h2 := key _ _ _ h1
  have h3 : ((a * b : ℤ) : ZMod 3) = 0 := by
    push_cast
    exact h2
  have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a * b) 3).mp h3
  exact_mod_cast h4

theorem prime_of_mersenne_prime (n : ℕ) (h : Nat.Prime (2 ^ n - 1)) : Nat.Prime n := by
  have hn : n ≠ 1 := by
    rintro rfl
    norm_num at h
  first
    | exact (Nat.prime_of_pow_sub_one_prime hn h).2
    | exact (Nat.prime_of_pow_sub_one_prime h hn).2

theorem sophie_germain_not_prime (n : ℕ) (h : 1 < n) : ¬ Nat.Prime (n ^ 4 + 4) := by
  intro hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h2 : (m + 1) ^ 4 + 4 = (m ^ 2 + 1) * (m ^ 2 + 4 * m + 5) := by ring
  rw [h2] at hp
  rw [Nat.prime_mul_iff] at hp
  have hm : 1 ≤ m := by omega
  rcases hp with ⟨_, h2⟩ | ⟨_, h1⟩
  · nlinarith
  · nlinarith

theorem seven_dvd_pow_seven_sub_self (n : ℤ) : 7 ∣ n ^ 7 - n := by
  have key : ∀ x : ZMod 7, x ^ 7 - x = 0 := by decide
  have h : (((n ^ 7 - n : ℤ)) : ZMod 7) = 0 := by
    push_cast
    exact key _
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 7 - n) 7).mp h
  exact_mod_cast h2

theorem int_sq_mod_five (n : ℤ) : n ^ 2 % 5 = 0 ∨ n ^ 2 % 5 = 1 ∨ n ^ 2 % 5 = 4 := by
  have h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rw [pow_two, Int.mul_emod]
  rcases h with h | h | h | h | h <;> rw [h] <;> norm_num

theorem int_sq_mod_eight (n : ℤ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  have h : n ^ 2 % 8 = ((n % 8) * (n % 8)) % 8 := by
    rw [pow_two, Int.mul_emod]
  have hc : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by
    omega
  rw [h]
  rcases hc with hc | hc | hc | hc | hc | hc | hc | hc <;> rw [hc] <;> norm_num

theorem int_cube_mod_nine (n : ℤ) : n ^ 3 % 9 = 0 ∨ n ^ 3 % 9 = 1 ∨ n ^ 3 % 9 = 8 := by
  have h : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 6 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
  rcases h with h|h|h|h|h|h|h|h|h <;> simp [pow_succ, Int.mul_emod, h]

theorem int_fourth_pow_mod_sixteen (n : ℤ) : n ^ 4 % 16 = 0 ∨ n ^ 4 % 16 = 1 := by
  have h1 : (n % 16)^4 % 16 = n^4 % 16 := (Int.mod_modEq n 16).pow 4
  rw [← h1]
  have h0 : 0 ≤ n % 16 := by omega
  have h2 : n % 16 < 16 := by omega
  generalize n % 16 = r at h0 h2 ⊢
  interval_cases r <;> norm_num

theorem twentyfour_dvd_four_consecutive_product (n : ℕ) : 24 ∣ n * (n + 1) * (n + 2) * (n + 3) := by
  have key : ∀ r, r < 24 → r*(r+1)*(r+2)*(r+3) % 24 = 0 := by decide
  have h : n ≡ n % 24 [MOD 24] := (Nat.mod_modEq n 24).symm
  have h2 : n * (n + 1) * (n + 2) * (n + 3) ≡ (n % 24) * (n % 24 + 1) * (n % 24 + 2) * (n % 24 + 3) [MOD 24] :=
    ((h.mul (h.add_right 1)).mul (h.add_right 2)).mul (h.add_right 3)
  apply Nat.dvd_of_mod_eq_zero
  have := key (n % 24) (Nat.mod_lt _ (by norm_num))
  unfold Nat.ModEq at h2
  rw [h2]
  exact this

theorem no_sum_three_squares_eight_k_add_seven (x y z k : ℤ) : x ^ 2 + y ^ 2 + z ^ 2 ≠ 8 * k + 7 := by
  intro h
  have sq : ∀ t : ℤ, t ^ 2 % 8 = 0 ∨ t ^ 2 % 8 = 1 ∨ t ^ 2 % 8 = 4 := by
    intro t
    have : t % 8 = 0 ∨ t % 8 = 1 ∨ t % 8 = 2 ∨ t % 8 = 3 ∨ t % 8 = 4 ∨ t % 8 = 5 ∨ t % 8 = 6 ∨ t % 8 = 7 := by omega
    rcases this with h|h|h|h|h|h|h|h <;> simp [pow_two, Int.mul_emod, h]
  have hx := sq x
  have hy := sq y
  have hz := sq z
  omega

theorem three_dvd_sq_add_sq_imp (x y : ℤ) (h : 3 ∣ x ^ 2 + y ^ 2) : 3 ∣ x ∧ 3 ∣ y := by
  have h' : (x ^ 2 + y ^ 2) % 3 = 0 := by omega
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  suffices H : x % 3 = 0 ∧ y % 3 = 0 by
    constructor <;> omega
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    first
    | exact ⟨hx, hy⟩
    | (exfalso
       simp [pow_two, Int.add_emod, Int.mul_emod, hx, hy] at h')

theorem pythagorean_triple_five_dvd_mul (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : 5 ∣ a * b * c := by
  apply Int.dvd_of_emod_eq_zero
  have h5 : (a^2+b^2) % 5 = c^2 % 5 := by rw [h]
  have ha : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
  have hb : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
  have hc : c % 5 = 0 ∨ c % 5 = 1 ∨ c % 5 = 2 ∨ c % 5 = 3 ∨ c % 5 = 4 := by omega
  rcases ha with ha|ha|ha|ha|ha <;> rcases hb with hb|hb|hb|hb|hb <;> rcases hc with hc|hc|hc|hc|hc <;> simp [pow_two, Int.add_emod, Int.mul_emod, ha, hb, hc] at h5 ⊢

theorem odd_sq_add_sq_mod_eight (a b : ℤ) (ha : Odd a) (hb : Odd b) : (a ^ 2 + b ^ 2) % 8 = 2 := by
  have h : ∀ x : ℤ, Odd x → x^2 % 8 = 1 := by
    intro x hx
    obtain ⟨k, hk⟩ := hx
    subst hk
    have h1 : (2*k+1)^2 = 4*(k*(k+1)) + 1 := by ring
    rcases Int.emod_two_eq_zero_or_one k with h2 | h2
    · obtain ⟨j, hj⟩ : ∃ j, k = 2*j := ⟨k/2, by omega⟩
      subst hj
      have : (2*(2*j)+1)^2 = 8*(j*(2*j+1)) + 1 := by ring
      rw [this]
      omega
    · obtain ⟨j, hj⟩ : ∃ j, k = 2*j+1 := ⟨k/2, by omega⟩
      subst hj
      have : (2*(2*j+1)+1)^2 = 8*((2*j+1)*(j+1)) + 1 := by ring
      rw [this]
      omega
  have h1 := h a ha
  have h2 := h b hb
  omega

theorem sum_divisors_twenty_eight : ∑ d ∈ Nat.divisors 28, d = 56 := by
  decide

theorem totient_two_mul_of_odd (n : ℕ) (h : Odd n) : Nat.totient (2 * n) = Nat.totient n := by
  have h2 : Nat.Coprime 2 n := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro hd
    have := Nat.odd_iff.mp h
    omega
  rw [Nat.totient_mul h2, Nat.totient_two, one_mul]

theorem two_pow_mod_three_cases (n : ℕ) : 2 ^ n % 3 = 1 ∨ 2 ^ n % 3 = 2 := by
  induction n with
  | zero => left; norm_num
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h
    · rw [h]; norm_num
    · rw [h]; norm_num

theorem three_dvd_four_pow_sub_one (n : ℕ) : 3 ∣ 4 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : 4 ^ (k + 1) = 4 ^ k * 4 := pow_succ _ _
    have hpos : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
    rw [h1]
    generalize 4 ^ k = m at *
    omega

theorem hundred_thirty_three_dvd_eleven_twelve (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    have h1 : 11 ^ (n + 1 + 2) = 11 ^ (n + 2) * 11 := by
      rw [← pow_succ]
    have h2 : 12 ^ (2 * (n + 1) + 1) = 12 ^ (2 * n + 1) * 144 := by
      have : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by ring
      rw [this, pow_add]
      norm_num
    rw [h1, h2]
    generalize 11 ^ (n + 2) = a at *
    generalize 12 ^ (2 * n + 1) = b at *
    exact ⟨11 * k + b, by omega⟩

theorem seventeen_dvd_five_two_combination (n : ℕ) : 17 ∣ 3 * 5 ^ (2 * n + 1) + 2 ^ (3 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h1 : 3 * 5 ^ (2*(k+1)+1) = 25 * (3 * 5^(2*k+1)) := by ring
    have h2 : 2^(3*(k+1)+1) = 8 * 2^(3*k+1) := by ring
    rw [h1, h2]
    generalize 3 * 5^(2*k+1) = X at ih ⊢
    generalize 2^(3*k+1) = Y at ih ⊢
    omega

theorem ten_pow_modeq_neg_one_pow_eleven (n : ℕ) : (10 : ℤ) ^ n ≡ (-1) ^ n [ZMOD 11] := by
  have h : (10 : ℤ) ≡ -1 [ZMOD 11] := by
    unfold Int.ModEq
    norm_num
  exact h.pow n

theorem not_prime_sq_sub_one (n : ℕ) (h : 3 ≤ n) : ¬ Nat.Prime (n ^ 2 - 1) := by
  intro hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h1 : (m+3)^2 = (m+2)*(m+4) + 1 := by ring
  rw [h1, Nat.add_sub_cancel] at hp
  have hd : (m+2) ∣ (m+2)*(m+4) := Dvd.intro _ rfl
  rcases hp.eq_one_or_self_of_dvd (m+2) hd with h | h
  · omega
  · nlinarith

theorem six_forty_one_dvd_fermat_five : 641 ∣ 2 ^ 32 + 1 := by
  norm_num

theorem euler_polynomial_forty_not_prime : ¬ Nat.Prime (40 ^ 2 + 40 + 41) := by
  norm_num

theorem eight_dvd_even_consecutive_product (n : ℕ) : 8 ∣ (2 * n) * (2 * n + 2) := by
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self n
  refine ⟨k, ?_⟩
  have e : (2*n)*(2*n+2) = 4*(n*(n+1)) := by ring
  rw [e, hk]
  ring

theorem odd_sq_add_self_add_one (n : ℕ) : Odd (n ^ 2 + n + 1) := by
  rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨m, hm⟩
  · exact ⟨2 * r ^ 2 + r, by subst hr; ring⟩
  · exact ⟨2 * m ^ 2 + 3 * m + 1, by subst hm; ring⟩

theorem bezout_nat_coprime (a b : ℕ) (h : Nat.Coprime a b) : ∃ x y : ℤ, (a : ℤ) * x + (b : ℤ) * y = 1 := by
  refine ⟨Nat.gcdA a b, Nat.gcdB a b, ?_⟩
  have h1 := Nat.gcd_eq_gcd_ab a b
  have h2 : Nat.gcd a b = 1 := h
  rw [h2] at h1
  simpa using h1.symm

theorem linear_congruence_solvable_iff (a b n : ℤ) : (∃ x : ℤ, a * x ≡ b [ZMOD n]) ↔ (Int.gcd a n : ℤ) ∣ b := by
  constructor
  · rintro ⟨x, hx⟩
    have h := hx.dvd
    have h1 : (Int.gcd a n : ℤ) ∣ b - a * x := dvd_trans (Int.gcd_dvd_right ..) h
    have h2 : (Int.gcd a n : ℤ) ∣ a * x := Dvd.dvd.mul_right (Int.gcd_dvd_left ..) x
    have h3 := dvd_add h1 h2
    simpa using h3
  · rintro ⟨k, hk⟩
    refine ⟨k * Int.gcdA a n, ?_⟩
    rw [Int.modEq_iff_dvd]
    refine ⟨k * Int.gcdB a n, ?_⟩
    have e := Int.gcd_eq_gcd_ab a n
    rw [hk]
    linear_combination k * e

theorem two_pow_sub_one_dvd_two_pow_mul_sub_one (a b : ℕ) : 2 ^ a - 1 ∣ 2 ^ (a * b) - 1 := by
  induction b with
  | zero => simp
  | succ n ih =>
    have hx : 1 ≤ 2^a := Nat.one_le_two_pow
    have hm : 1 ≤ 2^(a*n) := Nat.one_le_two_pow
    have key : 2^(a*(n+1)) - 1 = 2^(a*n) * (2^a - 1) + (2^(a*n) - 1) := by
      rw [mul_add, mul_one, pow_add]
      generalize 2^a = x at hx ⊢
      generalize 2^(a*n) = m at hm ⊢
      obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have e : (m'+1)*(x'+1) = ((m'+1)*x' + m') + 1 := by ring
      rw [e]
      simp
    rw [key]
    exact Dvd.dvd.add (Dvd.intro_left _ rfl) ih

theorem coprime_factorial_succ_of_le (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) : Nat.Coprime (n.factorial + 1) k := by
  have hk' : k ∣ n.factorial := Nat.dvd_factorial hk hkn
  have h1 : Nat.gcd (n.factorial + 1) k ∣ n.factorial + 1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (n.factorial + 1) k ∣ k := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (n.factorial + 1) k ∣ n.factorial := dvd_trans h2 hk'
  have h4 : Nat.gcd (n.factorial + 1) k ∣ 1 := (Nat.dvd_add_right h3).mp h1
  exact Nat.dvd_one.mp h4

theorem twentyfour_dvd_prime_sq_sub_one (p : ℕ) (hp : p.Prime) (h : 5 ≤ p) : 24 ∣ p ^ 2 - 1 := by
  have h2 : p % 2 = 1 := by
    by_contra hc
    have h' : 2 ∣ p := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h'
    omega
  have h3 : p % 3 ≠ 0 := by
    intro hc
    have h' : 3 ∣ p := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h'
    omega
  have hr : p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11 ∨ p % 24 = 13 ∨ p % 24 = 17 ∨ p % 24 = 19 ∨ p % 24 = 23 := by
    omega
  have key : p ^ 2 % 24 = 1 := by
    rw [Nat.pow_mod]
    rcases hr with h | h | h | h | h | h | h | h <;> simp [h]
  have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
  generalize p ^ 2 = n at key h1 ⊢
  omega

theorem three_dvd_prime_sq_add_two (p : ℕ) (hp : p.Prime) (h : 3 < p) : 3 ∣ p ^ 2 + 2 := by
  have h1 : p % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.Prime.eq_one_or_self_of_dvd hp 3 hd) with h2 | h2 <;> omega
  have h0 : p % 3 = 1 ∨ p % 3 = 2 := by omega
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, Nat.pow_mod]
  rcases h0 with h0 | h0 <;> norm_num [h0]

theorem prime_inverse_exists_int (p : ℕ) (hp : p.Prime) (a : ℤ) (h : ¬ (p : ℤ) ∣ a) : ∃ x : ℤ, a * x ≡ 1 [ZMOD p] := by
  have hirr : Irreducible (p : ℤ) := (Nat.prime_iff_prime_int.mp hp).irreducible
  have hc : IsCoprime (p : ℤ) a := (Irreducible.coprime_iff_not_dvd hirr).mpr h
  obtain ⟨u, v, huv⟩ := hc
  refine ⟨v, ?_⟩
  rw [Int.modEq_iff_dvd]
  exact ⟨u, by linarith⟩

theorem prime_cancel_left_modeq (p : ℕ) (hp : p.Prime) (a b c : ℤ) (ha : ¬ (p : ℤ) ∣ a) (h : a * b ≡ a * c [ZMOD p]) : b ≡ c [ZMOD p] := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h1 : (p : ℤ) ∣ a * c - a * b := (Int.modEq_iff_dvd.mp h)
  have h2 : a * c - a * b = a * (c - b) := by ring
  rw [h2] at h1
  rcases hpz.dvd_or_dvd h1 with h3 | h3
  · exact absurd h3 ha
  · exact Int.modEq_iff_dvd.mpr h3

theorem gcd_self_add_two_dvd_two (n : ℕ) : Nat.gcd n (n + 2) ∣ 2 := by
  have h := Nat.gcd_dvd_left n (n+2)
  have h2 := Nat.gcd_dvd_right n (n+2)
  exact (Nat.dvd_add_right h).mp h2

theorem nat_pow_prime_modeq_self (p a : ℕ) (hp : p.Prime) : a ^ p ≡ a [MOD p] := by
  haveI := Fact.mk hp
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  exact ZMod.pow_card _

theorem crt_exists_lt_mul (m n a b : ℕ) (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) : ∃ x : ℕ, x < m * n ∧ x ≡ a [MOD m] ∧ x ≡ b [MOD n] := by
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder h a b
  refine ⟨k % (m * n), Nat.mod_lt _ (Nat.mul_pos hm hn), ?_, ?_⟩
  · have h1 : k % (m * n) ≡ k [MOD m * n] := Nat.mod_modEq k (m * n)
    exact (Nat.ModEq.of_mul_right n h1).trans hk1
  · have h1 : k % (m * n) ≡ k [MOD m * n] := Nat.mod_modEq k (m * n)
    exact (Nat.ModEq.of_mul_left m h1).trans hk2

theorem lcm_two_of_odd (n : ℕ) (h : Odd n) : Nat.lcm 2 n = 2 * n := by
  have h' : n % 2 = 1 := Nat.odd_iff.mp h
  have hc : Nat.Coprime 2 n := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    omega
  exact Nat.Coprime.lcm_eq_mul hc

theorem gcd_succ_sq_add_one_dvd_two (n : ℕ) : Nat.gcd (n + 1) (n ^ 2 + 1) ∣ 2 := by
  have h1 : Nat.gcd (n + 1) (n ^ 2 + 1) ∣ n + 1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (n + 1) (n ^ 2 + 1) ∣ n ^ 2 + 1 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (n + 1) (n ^ 2 + 1) ∣ (n + 1) * (n + 1) := Dvd.dvd.mul_right h1 _
  have e : (n + 1) * (n + 1) = (n ^ 2 + 1) + 2 * n := by ring
  rw [e] at h3
  have h4 : Nat.gcd (n + 1) (n ^ 2 + 1) ∣ 2 * n := (Nat.dvd_add_right h2).mp h3
  have h5 : Nat.gcd (n + 1) (n ^ 2 + 1) ∣ 2 * (n + 1) := Dvd.dvd.mul_left h1 _
  have e2 : 2 * (n + 1) = 2 * n + 2 := by ring
  rw [e2] at h5
  exact (Nat.dvd_add_right h4).mp h5

theorem card_divisors_twelve : (Nat.divisors 12).card = 6 := by
  first
  | decide
  | rfl
  | simp (config := {decide := true}) [Nat.divisors]

theorem totient_twelve : Nat.totient 12 = 4 := by
  first
    | decide
    | rfl
    | (simp [Nat.totient, Finset.filter, Finset.range]; decide)
    | (rw [show (12:ℕ) = 4 * 3 by norm_num, Nat.totient_mul (by norm_num), Nat.totient_prime (by norm_num : Nat.Prime 3), show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)])

theorem prime_triple_p_add_two_add_four (p : ℕ) (hp : p.Prime) (h2 : (p + 2).Prime) (h4 : (p + 4).Prime) : p = 3 := by
  have h : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h with h | h | h
  · have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    omega
  · have hd : 3 ∣ p + 2 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h2).mp hd
    have hp1 : p = 1 := by omega
    subst hp1
    exact absurd hp (by norm_num)
  · have hd : 3 ∣ p + 4 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h4).mp hd
    omega

theorem prime_sq_add_two_prime_eq_three (p : ℕ) (hp : p.Prime) (h : (p ^ 2 + 2).Prime) : p = 3 := by
  by_contra hne
  have h3 : ¬ 3 ∣ p := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    exact hne this.symm
  have hmod : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hsq : p ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod]
    rcases hmod with h1 | h1 <;> simp [h1]
  have hdiv : 3 ∣ p ^ 2 + 2 := by omega
  have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h).mp hdiv
  have h2 := hp.two_le
  nlinarith

theorem two_pow_three_mul_modeq_one_seven (n : ℕ) : 2 ^ (3 * n) ≡ 1 [MOD 7] := by
  rw [pow_mul]
  have h : (2:ℕ)^3 ≡ 1 [MOD 7] := by
    unfold Nat.ModEq
    norm_num
  simpa using h.pow n

theorem four_dvd_iff_four_dvd_mod_hundred (n : ℕ) : 4 ∣ n ↔ 4 ∣ n % 100 := by
  omega

theorem eight_dvd_iff_eight_dvd_mod_thousand (n : ℕ) : 8 ∣ n ↔ 8 ∣ n % 1000 := by
  omega

theorem sum_divisors_mul_of_coprime (m n : ℕ) (h : Nat.Coprime m n) : ∑ d ∈ (m * n).divisors, d = (∑ d ∈ m.divisors, d) * (∑ d ∈ n.divisors, d) := by
  have := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_one_apply] using this

theorem card_divisors_mul_of_coprime (m n : ℕ) (h : Nat.Coprime m n) : (m * n).divisors.card = m.divisors.card * n.divisors.card := by
  first
  | exact Nat.Coprime.card_divisors_mul h
  | have := (ArithmeticFunction.isMultiplicative_sigma (k := 0)).map_mul_of_coprime h
    simpa [ArithmeticFunction.sigma_zero_apply] using this

theorem odd_prime_mod_four_cases (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p % 4 = 1 ∨ p % 4 = 3 := by
  rcases hp.eq_two_or_odd with h2 | h2
  · exact absurd h2 h
  · omega

theorem eight_dvd_odd_sq_sub_one_nat (n : ℕ) (h : Odd n) : 8 ∣ n ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := h
  have h1 : (2*k+1)^2 = 4*(k*(k+1)) + 1 := by ring
  rw [h1, Nat.add_sub_cancel]
  obtain ⟨r, hr⟩ := Nat.even_mul_succ_self k
  rw [hr]
  exact ⟨r, by ring⟩

theorem nat_modeq_three_digit_sum (n : ℕ) : n ≡ (Nat.digits 10 n).sum [MOD 3] := by
  first
    | exact Nat.modEq_three_digits_sum n
    | exact Nat.modEq_digits_sum 3 10 (by norm_num) n

theorem exists_prime_between_self_and_factorial_succ (n : ℕ) : ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ n.factorial + 1 := by
  have hf := Nat.factorial_pos n
  have hne : n.factorial + 1 ≠ 1 := by omega
  have hp : (n.factorial + 1).minFac.Prime := Nat.minFac_prime hne
  refine ⟨(n.factorial+1).minFac, hp, ?_, Nat.minFac_le (Nat.succ_pos _)⟩
  by_contra h
  push_neg at h
  have h1 : (n.factorial + 1).minFac ∣ n.factorial := Nat.dvd_factorial hp.pos h
  have h2 : (n.factorial + 1).minFac ∣ n.factorial + 1 := Nat.minFac_dvd _
  have h3 : (n.factorial + 1).minFac ∣ 1 := (Nat.dvd_add_right h1).mp h2
  exact hp.one_lt.ne' (Nat.dvd_one.mp h3)

theorem pow_five_modeq_self_ten (n : ℕ) : n ^ 5 ≡ n [MOD 10] := by
  unfold Nat.ModEq
  rw [Nat.pow_mod]
  have h : n % 10 < 10 := Nat.mod_lt _ (by norm_num)
  generalize n % 10 = r at h ⊢
  interval_cases r <;> norm_num

theorem gcd_two_pow_sub_one_eq (a b : ℕ) : Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ (Nat.gcd a b) - 1 := by
  have key : ∀ x k : ℕ, x ∣ (x+1)^k - 1 := by
    intro x k
    induction k with
    | zero => simp
    | succ k ih =>
      have hp : 1 ≤ (x+1)^k := Nat.one_le_pow _ _ (Nat.succ_pos _)
      obtain ⟨c, hc⟩ := ih
      have hk : (x+1)^k = x*c+1 := by omega
      refine ⟨c*(x+1)+1, ?_⟩
      rw [pow_succ, hk]
      apply Nat.sub_eq_of_eq_add
      ring
  induction a, b using Nat.gcd.induction with
  | H0 n => simp
  | H1 m n hm ih =>
    rw [Nat.gcd_rec m n, ← ih]
    have h1 : 2^m - 1 ∣ 2^(m*(n/m)) - 1 := by
      rw [pow_mul]
      have e : 2^m - 1 + 1 = 2^m := Nat.sub_add_cancel Nat.one_le_two_pow
      have := key (2^m - 1) (n/m)
      rw [e] at this
      exact this
    have hsplit : 2^n = 2^(n%m) * 2^(m*(n/m)) := by
      rw [← pow_add, add_comm, Nat.div_add_mod]
    have h2 : 2^n - 1 = 2^(n%m) * (2^(m*(n/m)) - 1) + (2^(n%m) - 1) := by
      rw [hsplit]
      have hx : 1 ≤ 2^(n%m) := Nat.one_le_two_pow
      have hy : 1 ≤ 2^(m*(n/m)) := Nat.one_le_two_pow
      generalize 2^(n%m) = x at hx ⊢
      generalize 2^(m*(n/m)) = y at hy ⊢
      obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
      obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      apply Nat.sub_eq_of_eq_add
      ring
    rw [h2]
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd
      · have hg1 : Nat.gcd (2^m - 1) (2^(n%m) * (2^(m*(n/m)) - 1) + (2^(n%m) - 1)) ∣ 2^(n%m) * (2^(m*(n/m)) - 1) :=
          dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_left _ _) h1) _
        exact (Nat.dvd_add_right hg1).mp (Nat.gcd_dvd_right _ _)
      · exact Nat.gcd_dvd_left _ _
    · apply Nat.dvd_gcd
      · exact Nat.gcd_dvd_right _ _
      · exact dvd_add (dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_right _ _) h1) _) (Nat.gcd_dvd_left _ _)

theorem gcd_two_pow_sub_one_two_pow_add_one (n : ℕ) (hn : 0 < n) : Nat.gcd (2 ^ n - 1) (2 ^ n + 1) = 1 := by
  have hdvd2 : 2 ∣ 2^n := dvd_pow_self 2 hn.ne'
  obtain ⟨k, hk⟩ := hdvd2
  have h1 : 1 ≤ 2^n := Nat.one_le_two_pow
  have h3 : Nat.gcd (2^n - 1) (2^n + 1) ∣ 2^n - 1 := Nat.gcd_dvd_left _ _
  have h4 : Nat.gcd (2^n - 1) (2^n + 1) ∣ 2^n + 1 := Nat.gcd_dvd_right _ _
  have h5 : Nat.gcd (2^n - 1) (2^n + 1) ∣ 2 := by
    have h6 : 2^n + 1 = (2^n - 1) + 2 := by omega
    have h4' : Nat.gcd (2^n - 1) (2^n + 1) ∣ (2^n - 1) + 2 := by
      rw [← h6]
      exact h4
    exact (Nat.dvd_add_right h3).mp h4'
  have hd : Nat.gcd (2^n - 1) (2^n + 1) = 1 ∨ Nat.gcd (2^n - 1) (2^n + 1) = 2 :=
    (Nat.dvd_prime Nat.prime_two).mp h5
  rcases hd with h | h
  · exact h
  · rw [h] at h3
    obtain ⟨m, hm⟩ := h3
    omega

theorem fermat_numbers_coprime (m n : ℕ) (h : m ≠ n) : Nat.Coprime (2 ^ (2 ^ m) + 1) (2 ^ (2 ^ n) + 1) := by
  first
    | exact Nat.coprime_fermatNumber_fermatNumber h
    | exact Nat.coprime_fermatNumber_fermatNumber h.symm
    | exact (Nat.coprime_fermatNumber_fermatNumber h).symm
    | exact (Nat.coprime_fermatNumber_fermatNumber h.symm).symm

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

theorem exponent_power_of_two_of_prime_two_pow_add_one (n : ℕ) (hn : 0 < n) (h : Nat.Prime (2 ^ n + 1)) : ∃ k : ℕ, n = 2 ^ k := by
  first
  | exact Nat.pow_of_pow_add_prime (by norm_num) hn.ne' h
  | (obtain ⟨k, m, hm, hnm⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
     refine ⟨k, ?_⟩
     have hd := Odd.nat_add_dvd_pow_add_pow (2^(2^k)) 1 hm
     rw [one_pow, ← pow_mul, ← hnm] at hd
     rcases (Nat.dvd_prime h).1 hd with h1 | h1
     · have : 0 < 2^(2^k) := by positivity
       omega
     · have h2 : 2^(2^k) = 2^n := by omega
       have := Nat.pow_right_injective (le_refl 2) h2
       exact this.symm)

theorem base_eq_two_of_prime_pow_sub_one (a n : ℕ) (ha : 1 < a) (hn : 1 < n) (h : Nat.Prime (a ^ n - 1)) : a = 2 := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have key : ∀ m : ℕ, b ∣ (b + 1) ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have hpos : 1 ≤ (b + 1) ^ k := Nat.one_le_pow _ _ (by omega)
      have e : (b + 1) ^ (k + 1) - 1 = (b + 1) ^ k * b + ((b + 1) ^ k - 1) := by
        rw [pow_succ, mul_add, mul_one]
        exact Nat.add_sub_assoc hpos _
      rw [e]
      exact dvd_add (dvd_mul_left _ _) ih
  have hd : b ∣ (b + 1) ^ n - 1 := key n
  rcases (Nat.dvd_prime h).1 hd with h1 | h1
  · omega
  · exfalso
    have h2 : b + 1 < (b + 1) ^ n := by
      calc b + 1 = (b + 1) ^ 1 := (pow_one _).symm
        _ < (b + 1) ^ n := Nat.pow_lt_pow_right ha hn
    omega

theorem prime_dvd_sq_add_one_cases (p n : ℕ) (hp : p.Prime) (h : p ∣ n ^ 2 + 1) : p = 2 ∨ p % 4 = 1 := by
  haveI := Fact.mk hp
  have h1 : IsSquare (-1 : ZMod p) := by
    refine ⟨(n : ZMod p), ?_⟩
    obtain ⟨k, hk⟩ := h
    have h2 : ((n ^ 2 + 1 : ℕ) : ZMod p) = 0 := by
      rw [hk]
      push_cast
      simp
    push_cast at h2
    linear_combination -h2
  have h3 := ZMod.exists_sq_eq_neg_one_iff.mp h1
  rcases hp.eq_two_or_odd with h4 | h4
  · left; exact h4
  · right; omega

theorem prime_dvd_sum_range_of_ne_two (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p ∣ ∑ i ∈ Finset.range p, i := by
  have h1 : (∑ i ∈ Finset.range p, i) * 2 = p * (p - 1) := Finset.sum_range_id_mul_two p
  have h2 : p ∣ (∑ i ∈ Finset.range p, i) * 2 := by
    rw [h1]
    exact Dvd.intro _ rfl
  rcases (Nat.Prime.dvd_mul hp).mp h2 with h3 | h3
  · exact h3
  · exfalso
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h3
    have hge : 2 ≤ p := hp.two_le
    exact h (by omega)

theorem exists_prime_dvd_factorial_add_one_gt (n : ℕ) : ∃ p : ℕ, p.Prime ∧ p ∣ n.factorial + 1 ∧ n < p := by
  have hne : n.factorial + 1 ≠ 1 := by
    have := Nat.factorial_pos n
    omega
  have hp := Nat.minFac_prime hne
  refine ⟨(n.factorial + 1).minFac, hp, Nat.minFac_dvd _, ?_⟩
  by_contra hle
  push_neg at hle
  have h1 : (n.factorial + 1).minFac ∣ n.factorial :=
    Nat.dvd_factorial hp.pos hle
  have h2 : (n.factorial + 1).minFac ∣ n.factorial + 1 := Nat.minFac_dvd _
  have h3 : (n.factorial + 1).minFac ∣ 1 := (Nat.dvd_add_right h1).mp h2
  exact hp.ne_one (Nat.dvd_one.mp h3)

theorem card_divisors_mul_distinct_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) : (p * q).divisors.card = 4 := by
  have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 h
  rw [Nat.Coprime.card_divisors_mul hc, Nat.Prime.divisors hp, Nat.Prime.divisors hq]
  rw [Finset.card_pair hp.one_lt.ne, Finset.card_pair hq.one_lt.ne]

theorem sum_divisors_mul_distinct_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) : ∑ d ∈ (p * q).divisors, d = (p + 1) * (q + 1) := by
  have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr h
  have key := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc
  simp only [ArithmeticFunction.sigma_apply, pow_one] at key
  have h1 : ∑ d ∈ p.divisors, d = p + 1 := by
    first
      | rw [Nat.Prime.sum_divisors hp]
      | (rw [Nat.Prime.divisors hp, Finset.sum_pair (by exact (Nat.Prime.one_lt hp).ne')]; ring)
  have h2 : ∑ d ∈ q.divisors, d = q + 1 := by
    first
      | rw [Nat.Prime.sum_divisors hq]
      | (rw [Nat.Prime.divisors hq, Finset.sum_pair (by exact (Nat.Prime.one_lt hq).ne')]; ring)
  rw [key, h1, h2]

theorem totient_mul_distinct_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) : Nat.totient (p * q) = (p - 1) * (q - 1) := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr h), Nat.totient_prime hp, Nat.totient_prime hq]

theorem totient_prime_sq (p : ℕ) (hp : p.Prime) : Nat.totient (p ^ 2) = p * (p - 1) := by
  have h : Nat.totient (p ^ 2) = p ^ 1 * (p - 1) := Nat.totient_prime_pow_succ hp 1
  rw [h, pow_one]

theorem perfect_four_hundred_ninety_six : Nat.Perfect 496 := by
  unfold Nat.Perfect
  constructor
  · decide +kernel
  · norm_num

theorem totient_thirty : Nat.totient 30 = 8 := by
  first
  | decide
  | rfl
  | (have h : (30:ℕ) = 2 * 3 * 5 := by norm_num
     rw [h, Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
       Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num),
       Nat.totient_prime (by norm_num)])

theorem sum_divisors_thirty_six : ∑ d ∈ Nat.divisors 36, d = 91 := by
  first
    | rfl
    | decide
    | (simp [Nat.divisors]; decide)

theorem pseudoprime_341 : 2 ^ 340 ≡ 1 [MOD 341] ∧ ¬ Nat.Prime 341 := by
  constructor
  · have h : 2 ^ 10 ≡ 1 [MOD 341] := by
      unfold Nat.ModEq
      norm_num
    have h2 : (2 ^ 10) ^ 34 ≡ 1 ^ 34 [MOD 341] := h.pow 34
    rw [one_pow, ← pow_mul] at h2
    exact h2
  · norm_num

theorem prime_nine_hundred_ninety_seven : Nat.Prime 997 := by norm_num

theorem exists_three_five_representation (n : ℕ) (h : 8 ≤ n) : ∃ x y : ℕ, 3 * x + 5 * y = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hc : n = 8 ∨ n = 9 ∨ n = 10 ∨ 11 ≤ n := by omega
    rcases hc with h8 | h9 | h10 | h11
    · exact ⟨1, 1, by omega⟩
    · exact ⟨3, 0, by omega⟩
    · exact ⟨0, 2, by omega⟩
    · obtain ⟨x, y, hxy⟩ := ih (n - 3) (by omega) (by omega)
      exact ⟨x + 1, y, by omega⟩

theorem no_three_five_representation_seven (x y : ℕ) : 3 * x + 5 * y ≠ 7 := by
  omega

theorem no_int_solution_six_fifteen_hundred (x y : ℤ) : 6 * x + 15 * y ≠ 100 := by
  omega

theorem int_sq_ne_three_mul_sq_add_two (x y : ℤ) : x ^ 2 ≠ 3 * y ^ 2 + 2 := by
  intro h
  have h1 : x ^ 2 % 3 = 2 := by
    rw [h]
    generalize y ^ 2 = t
    omega
  have h2 : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases h2 with h2 | h2 | h2 <;>
  · rw [pow_two, Int.mul_emod, h2] at h1
    norm_num at h1

theorem seven_dvd_sq_add_sq_imp (x y : ℤ) (h : 7 ∣ x ^ 2 + y ^ 2) : 7 ∣ x ∧ 7 ∣ y := by
  have h' : (x ^ 2 + y ^ 2) % 7 = 0 := Int.emod_eq_zero_of_dvd h
  have hx : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
  have hy : y % 7 = 0 ∨ y % 7 = 1 ∨ y % 7 = 2 ∨ y % 7 = 3 ∨ y % 7 = 4 ∨ y % 7 = 5 ∨ y % 7 = 6 := by omega
  rw [Int.add_emod, pow_two, pow_two, Int.mul_emod x x, Int.mul_emod y y] at h'
  rcases hx with hx | hx | hx | hx | hx | hx | hx <;>
  rcases hy with hy | hy | hy | hy | hy | hy | hy <;>
  simp [hx, hy] at h' <;> omega

theorem int_cube_sum_mod_nine_ne (x y z : ℤ) : (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 4 ∧ (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 5 := by
  have h : ∀ a : ℤ, a^3 % 9 = 0 ∨ a^3 % 9 = 1 ∨ a^3 % 9 = 8 := by
    intro a
    have h0 : 0 ≤ a % 9 := Int.emod_nonneg _ (by norm_num)
    have h1 : a % 9 < 9 := Int.emod_lt_of_pos _ (by norm_num)
    have e : a^3 % 9 = ((a % 9)^3) % 9 := by
      simp [pow_succ, Int.mul_emod]
    rw [e]
    generalize a % 9 = r at h0 h1
    interval_cases r <;> simp
  have hx := h x
  have hy := h y
  have hz := h z
  generalize x^3 = a at *
  generalize y^3 = b at *
  generalize z^3 = c at *
  omega

theorem int_sq_mod_seven (n : ℤ) : n ^ 2 % 7 = 0 ∨ n ^ 2 % 7 = 1 ∨ n ^ 2 % 7 = 2 ∨ n ^ 2 % 7 = 4 := by
  have h : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rcases h with h | h | h | h | h | h | h <;> simp [pow_two, Int.mul_emod, h]

theorem int_cube_mod_seven (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  have h3 : (n % 7) ^ 3 % 7 = n ^ 3 % 7 := ((Int.mod_modEq n 7).pow 3)
  rw [← h3]
  have h : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rcases h with h | h | h | h | h | h | h <;> rw [h] <;> norm_num

theorem odd_int_fourth_pow_mod_sixteen (n : ℤ) (h : Odd n) : n ^ 4 % 16 = 1 := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self k
  have key : (2*k+1)^4 = 1 + 16 * (m * (2*k^2+2*k+1)) := by
    linear_combination (8*(2*k^2+2*k+1)) * hm
  rw [key]
  omega

theorem int_fourth_pow_mod_five_of_not_dvd (n : ℤ) (h : ¬ 5 ∣ n) : n ^ 4 % 5 = 1 := by
  have h0 : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h0 with hr | hr | hr | hr <;>
    simp [pow_succ, Int.mul_emod, hr]

theorem coprime_six_sq_mod_twentyfour (n : ℕ) (h : Nat.Coprime n 6) : n ^ 2 % 24 = 1 := by
  have hg : Nat.gcd n 6 = 1 := Nat.Coprime.gcd_eq_one h
  have h2 : ¬ 2 ∣ n := fun hd => by
    have := Nat.dvd_gcd hd (by norm_num : 2 ∣ 6)
    rw [hg] at this
    omega
  have h3 : ¬ 3 ∣ n := fun hd => by
    have := Nat.dvd_gcd hd (by norm_num : 3 ∣ 6)
    rw [hg] at this
    omega
  have hr : n % 24 < 24 := Nat.mod_lt _ (by norm_num)
  have h2' : (n % 24) % 2 = 1 := by omega
  have h3' : (n % 24) % 3 ≠ 0 := by omega
  rw [Nat.pow_mod]
  generalize n % 24 = r at *
  interval_cases r <;> first | omega | simp_all

theorem six_dvd_sum_squares_product (n : ℕ) : 6 ∣ n * (n + 1) * (2 * n + 1) := by
  apply Nat.dvd_of_mod_eq_zero
  have h : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases hn : n % 6 <;> simp [Nat.mul_mod, Nat.add_mod, hn]

theorem gcd_self_add_dvd_right (n k : ℕ) : Nat.gcd n (n + k) ∣ k := by
  have h1 : Nat.gcd n (n + k) ∣ n := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd n (n + k) ∣ n + k := Nat.gcd_dvd_right _ _
  first
    | exact (Nat.dvd_add_right h1).mp h2
    | exact (Nat.dvd_add_iff_right h1).mpr h2
    | exact (Nat.dvd_add_right_iff_of_dvd h1).mp h2
    | simpa using Nat.dvd_sub h2 h1
    | simpa using Nat.dvd_sub' h2 h1

theorem coprime_two_mul_add_one_self (n : ℕ) : Nat.Coprime (2 * n + 1) n := by
  show Nat.gcd (2*n+1) n = 1
  have h1 : Nat.gcd (2*n+1) n ∣ 2*n+1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (2*n+1) n ∣ 2*n := Dvd.dvd.mul_left (Nat.gcd_dvd_right _ _) 2
  have h3 : Nat.gcd (2*n+1) n ∣ 1 := (Nat.dvd_add_right h2).mp h1
  exact Nat.dvd_one.mp h3

theorem gcd_five_mul_add_three_three_mul_add_two (n : ℕ) : Nat.gcd (5 * n + 3) (3 * n + 2) = 1 := by
  have h1 : Nat.gcd (5 * n + 3) (3 * n + 2) ∣ 5 * n + 3 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (5 * n + 3) (3 * n + 2) ∣ 3 * n + 2 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (5 * n + 3) (3 * n + 2) ∣ 3 * (5 * n + 3) := Dvd.dvd.mul_left h1 3
  have h4 : Nat.gcd (5 * n + 3) (3 * n + 2) ∣ 5 * (3 * n + 2) := Dvd.dvd.mul_left h2 5
  have e : 5 * (3 * n + 2) = 3 * (5 * n + 3) + 1 := by ring
  rw [e] at h4
  have h5 : Nat.gcd (5 * n + 3) (3 * n + 2) ∣ 1 := (Nat.dvd_add_right h3).mp h4
  exact Nat.dvd_one.mp h5

theorem int_gcd_self_succ (n : ℤ) : Int.gcd n (n + 1) = 1 := by
  rw [← Int.isCoprime_iff_gcd_eq_one]
  exact ⟨-1, 1, by ring⟩

theorem lcm_self_add_two_of_odd (n : ℕ) (h : Odd n) : Nat.lcm n (n + 2) = n * (n + 2) := by
  have hg : Nat.gcd n (n+2) = 1 := by
    have a := Nat.gcd_dvd_left n (n+2)
    have b := Nat.gcd_dvd_right n (n+2)
    have h1 : Nat.gcd n (n+2) ∣ 2 := (Nat.dvd_add_right a).mp b
    rcases (Nat.dvd_prime Nat.prime_two).mp h1 with hg | hg
    · exact hg
    · rw [hg] at a
      obtain ⟨k, hk⟩ := h
      omega
  exact Nat.Coprime.lcm_eq_mul hg

theorem twelve_dvd_of_four_dvd_of_three_dvd (n : ℕ) (h4 : 4 ∣ n) (h3 : 3 ∣ n) : 12 ∣ n := by
  omega

theorem five_dvd_iff_mod_ten_cases (n : ℕ) : 5 ∣ n ↔ n % 10 = 0 ∨ n % 10 = 5 := by
  omega

theorem five_pow_mod_eight_cases (n : ℕ) : 5 ^ n % 8 = 1 ∨ 5 ^ n % 8 = 5 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h
    · rw [h]; norm_num
    · rw [h]; norm_num

theorem three_pow_mod_eight_cases (n : ℕ) : 3 ^ n % 8 = 1 ∨ 3 ^ n % 8 = 3 := by
  induction n with
  | zero => left; norm_num
  | succ n ih =>
    rw [pow_succ]
    omega

theorem repunit_sum_modeq_nine (n : ℕ) : ∑ i ∈ Finset.range n, 10 ^ i ≡ n [MOD 9] := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h : 10 ^ k ≡ 1 [MOD 9] := by
      have := Nat.ModEq.pow k (show 10 ≡ 1 [MOD 9] from by decide)
      simpa using this
    exact Nat.ModEq.add ih h

theorem exists_inverse_modeq_iff_int_gcd_eq_one (a n : ℤ) : (∃ x : ℤ, a * x ≡ 1 [ZMOD n]) ↔ Int.gcd a n = 1 := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hx
    have h1 : (Int.gcd a n : ℤ) ∣ a := by
      first
        | exact Int.gcd_dvd_left
        | exact Int.gcd_dvd_left _ _
    have h2 : (Int.gcd a n : ℤ) ∣ n := by
      first
        | exact Int.gcd_dvd_right
        | exact Int.gcd_dvd_right _ _
    have h3 : (Int.gcd a n : ℤ) ∣ 1 := by
      have : (1:ℤ) = a * x + n * k := by linarith
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
    have h4 : (Int.gcd a n : ℤ) ∣ ((1:ℕ):ℤ) := by simpa using h3
    have h5 := Int.natCast_dvd_natCast.mp h4
    exact Nat.dvd_one.mp h5
  · intro h
    refine ⟨Int.gcdA a n, ?_⟩
    have hb := Int.gcd_eq_gcd_ab a n
    rw [h] at hb
    apply Int.modEq_iff_dvd.mpr
    exact ⟨Int.gcdB a n, by push_cast at hb; linarith⟩

theorem prime_idempotent_modeq_cases (p : ℕ) (hp : p.Prime) (x : ℤ) (h : x ^ 2 ≡ x [ZMOD p]) : x ≡ 0 [ZMOD p] ∨ x ≡ 1 [ZMOD p] := by
  have h1 : (p:ℤ) ∣ x - x^2 := (Int.modEq_iff_dvd.mp h)
  have h2 : (p:ℤ) ∣ x * (1 - x) := by
    have : x * (1 - x) = x - x^2 := by ring
    rw [this]; exact h1
  have hp' : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hp'.dvd_or_dvd h2 with h3 | h3
  · left
    exact Int.modEq_zero_iff_dvd.mpr h3
  · right
    exact Int.modEq_iff_dvd.mpr h3

theorem coprime_mul_eq_pow_left_pow (a b c k : ℕ) (h : Nat.Coprime a b) (hab : a * b = c ^ k) : ∃ d : ℕ, a = d ^ k := by
  have hu : IsUnit (gcd a b) := by
    rw [Nat.isUnit_iff]
    first
      | exact h
      | simpa using h
  exact exists_eq_pow_of_mul_eq_pow hu hab

theorem prime_pow_eq_prime_pow_imp (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (ha : 0 < a) (h : p ^ a = q ^ b) : p = q ∧ a = b := by
  have h1 : p ∣ q ^ b := by
    rw [← h]
    exact dvd_pow_self p ha.ne'
  have h2 : p ∣ q := hp.dvd_of_dvd_pow h1
  have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp h2
  subst hpq
  refine ⟨rfl, ?_⟩
  exact Nat.pow_right_injective hp.two_le h

theorem add_dvd_odd_pow_add_pow (a b : ℤ) (n : ℕ) : a + b ∣ a ^ (2 * n + 1) + b ^ (2 * n + 1) := by
  exact Odd.add_dvd_pow_add_pow a b (odd_two_mul_add_one n)

theorem wilson_converse_int_modeq (n : ℕ) (h : 2 ≤ n) (hw : (((n - 1).factorial : ℕ) : ℤ) ≡ -1 [ZMOD n]) : Nat.Prime n := by
  refine (Nat.prime_iff_fac_equiv_neg_one (by omega)).2 ?_
  have := (ZMod.intCast_eq_intCast_iff _ _ n).2 hw
  simpa using this

theorem prime_dvd_imp_not_dvd_succ (p n : ℕ) (hp : p.Prime) (h : p ∣ n) : ¬ p ∣ n + 1 := by
  intro h2
  have h1 : p ∣ 1 := by
    have := Nat.dvd_sub h2 h
    simpa using this
  exact hp.not_dvd_one h1

theorem coprime_sq_add_sq_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a ^ 2 + b ^ 2) (a * b) := by
  have hz : IsCoprime (a:ℤ) (b:ℤ) := Nat.isCoprime_iff_coprime.mpr h
  have h1 : IsCoprime ((a:ℤ)^2 + (b:ℤ)^2) (a:ℤ) := by
    have h2 : IsCoprime ((b:ℤ)^2) (a:ℤ) := hz.symm.pow_left
    obtain ⟨u, v, huv⟩ := h2
    exact ⟨u, v - u * a, by linear_combination huv⟩
  have h2 : IsCoprime ((a:ℤ)^2 + (b:ℤ)^2) (b:ℤ) := by
    have h3 : IsCoprime ((a:ℤ)^2) (b:ℤ) := hz.pow_left
    obtain ⟨u, v, huv⟩ := h3
    exact ⟨u, v - u * b, by linear_combination huv⟩
  have h3 := h1.mul_right h2
  exact Nat.isCoprime_iff_coprime.mp (by push_cast; exact h3)

theorem eleven_dvd_ten_pow_two_mul_sub_one (n : ℕ) : 11 ∣ 10 ^ (2 * n) - 1 := by
  have h2 : (10:ℕ) ^ (2 * n) = 100 ^ n :=
    (pow_mul 10 2 n).trans (by norm_num)
  have h3 : 100 ^ n % 11 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  rw [h2]
  generalize 100 ^ n = x at h3 ⊢
  omega

theorem int_sq_mod_sixteen (n : ℤ) : n ^ 2 % 16 = 0 ∨ n ^ 2 % 16 = 1 ∨ n ^ 2 % 16 = 4 ∨ n ^ 2 % 16 = 9 := by
  have key : n^2 % 16 = ((n%16)^2) % 16 := by
    rw [pow_two, pow_two, Int.mul_emod]
  have h : n % 16 = 0 ∨ n % 16 = 1 ∨ n % 16 = 2 ∨ n % 16 = 3 ∨ n % 16 = 4 ∨ n % 16 = 5 ∨ n % 16 = 6 ∨ n % 16 = 7 ∨ n % 16 = 8 ∨ n % 16 = 9 ∨ n % 16 = 10 ∨ n % 16 = 11 ∨ n % 16 = 12 ∨ n % 16 = 13 ∨ n % 16 = 14 ∨ n % 16 = 15 := by
    omega
  rw [key]
  rcases h with (h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h) <;> rw [h] <;> norm_num

theorem nat_sq_dvd_sq_imp_dvd (a b : ℕ) (h : a ^ 2 ∣ b ^ 2) : a ∣ b := by
  first
    | exact (Nat.pow_dvd_pow_iff (by norm_num)).mp h
    | exact (Nat.pow_dvd_pow_iff_left (by norm_num)).mp h
    | exact (pow_dvd_pow_iff (by norm_num)).mp h

theorem nat_gcd_eq_gcd_sub (a b : ℕ) (h : a ≤ b) : Nat.gcd a b = Nat.gcd a (b - a) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  first
    | simp
    | exact Nat.gcd_self_add_right a c
    | (rw [Nat.gcd_comm, Nat.gcd_comm a c]; simp)

theorem int_gcd_add_mul_self_right (a b k : ℤ) : Int.gcd a (b + k * a) = Int.gcd a b := by
  first
    | exact Int.gcd_add_mul_right_right a b k
    | exact Int.gcd_add_mul_self a b k
    | simp

theorem int_gcd_emod_eq (a b : ℤ) : Int.gcd a (b % a) = Int.gcd a b := by
  apply Nat.dvd_antisymm
  · apply Int.dvd_gcd
    · exact Int.gcd_dvd_left ..
    · have e : a * (b / a) + b % a = b := by
        rw [Int.emod_def]; ring
      have h2 : ((Int.gcd a (b % a) : ℕ) : ℤ) ∣ a * (b / a) + b % a :=
        dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left ..) _) (Int.gcd_dvd_right ..)
      rw [e] at h2
      exact h2
  · apply Int.dvd_gcd
    · exact Int.gcd_dvd_left ..
    · rw [Int.emod_def]
      exact dvd_sub (Int.gcd_dvd_right ..) (dvd_mul_of_dvd_left (Int.gcd_dvd_left ..) _)

theorem sum_totient_divisors (n : ℕ) : ∑ d ∈ n.divisors, Nat.totient d = n := by
  simpa using Nat.sum_totient n

theorem totient_even_of_two_lt (n : ℕ) (h : 2 < n) : Even (Nat.totient n) := by
  exact Nat.totient_even h

theorem euler_theorem_modeq (a n : ℕ) (h : Nat.Coprime a n) : a ^ Nat.totient n ≡ 1 [MOD n] := by
  exact Nat.ModEq.pow_totient h

theorem prime_dvd_factorial_iff (p n : ℕ) (hp : p.Prime) : p ∣ n.factorial ↔ p ≤ n := by
  exact hp.dvd_factorial

theorem factorial_mul_factorial_dvd_factorial_add_nat (i j : ℕ) : i.factorial * j.factorial ∣ (i + j).factorial := by
  first
  | exact Nat.factorial_mul_factorial_dvd_factorial_add i j
  | (have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
     rw [Nat.add_sub_cancel_left] at h
     exact ⟨Nat.choose (i + j) i, by rw [← h]; ring⟩)

theorem fib_gcd_eq_gcd_fib (m n : ℕ) : Nat.fib (Nat.gcd m n) = Nat.gcd (Nat.fib m) (Nat.fib n) := by
  exact Nat.fib_gcd m n

theorem fib_dvd_fib_of_dvd (m n : ℕ) (h : m ∣ n) : Nat.fib m ∣ Nat.fib n := by
  first
  | exact Nat.fib_dvd m n h
  | (obtain ⟨k, rfl⟩ := h
     induction k with
     | zero => simp
     | succ k ih =>
       rcases m with _ | m'
       · simp
       · have e : (m' + 1) * (k + 1) = (m' + 1) * k + m' + 1 := by ring
         rw [e, Nat.fib_add]
         exact dvd_add (Dvd.dvd.mul_right ih _) (Dvd.dvd.mul_left (dvd_refl _) _))

theorem gcd_mul_dvd_mul_gcd_nat (a b c : ℕ) : Nat.gcd a (b * c) ∣ Nat.gcd a b * Nat.gcd a c := by
  first
  | exact Nat.gcd_mul_dvd_mul_gcd a b c
  | exact gcd_mul_dvd_mul_gcd a b c

theorem perfect_two_pow_mul_mersenne (k : ℕ) (h : (mersenne (k + 1)).Prime) : Nat.Perfect (2 ^ k * mersenne (k + 1)) := by
  have hpos : 0 < 2 ^ k * mersenne (k + 1) := Nat.mul_pos (by positivity) h.pos
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hpos]
  have h1 : 0 < 2 ^ k := by positivity
  have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
  have hm1 : mersenne (k + 1) + 1 = 2 ^ (k + 1) := by
    unfold mersenne
    omega
  have hodd : ¬ 2 ∣ mersenne (k + 1) := by
    unfold mersenne
    omega
  have hcop : Nat.Coprime (2 ^ k) (mersenne (k + 1)) :=
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hodd)
  have e : ∀ n : ℕ, ∑ i ∈ n.divisors, i = ArithmeticFunction.sigma 1 n := fun n => by
    rw [ArithmeticFunction.sigma_one_apply]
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
  rw [e, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    ← e (2 ^ k), ← e (mersenne (k + 1)), hsig, hp, hm1]
  ring

theorem int_modeq_cancel_of_gcd_one (a b c m : ℤ) (hc : Int.gcd c m = 1) (h : c * a ≡ c * b [ZMOD m]) : a ≡ b [ZMOD m] := by
  have h1 : m ∣ c * b - c * a := (Int.modEq_iff_dvd.mp h)
  have hcop : IsCoprime m c := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact hc
  have h2 : m ∣ (b - a) * c := by
    have : (b - a) * c = c * b - c * a := by ring
    rw [this]; exact h1
  have h3 : m ∣ b - a := by
    first
      | exact hcop.dvd_of_dvd_mul_right h2
      | exact hcop.dvd_of_dvd_mul_left (by rw [mul_comm]; exact h2)
      | exact hcop.dvd_of_dvd_mul_left h2
  exact Int.modEq_iff_dvd.mpr h3

theorem nat_sq_mod_ten_cases (n : ℕ) : n ^ 2 % 10 = 0 ∨ n ^ 2 % 10 = 1 ∨ n ^ 2 % 10 = 4 ∨ n ^ 2 % 10 = 5 ∨ n ^ 2 % 10 = 6 ∨ n ^ 2 % 10 = 9 := by
  rw [Nat.pow_mod]
  have h : n % 10 < 10 := Nat.mod_lt _ (by norm_num)
  generalize n % 10 = r at *
  interval_cases r <;> simp

theorem prime_sq_mod_twelve (p : ℕ) (hp : p.Prime) (h : 3 < p) : p ^ 2 % 12 = 1 := by
  have h2 : p % 2 ≠ 0 := by
    intro h0
    have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
  have h3 : p % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  have : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  rw [Nat.pow_mod]
  rcases this with h | h | h | h <;> simp [h]

theorem two_pow_mod_seven_cases (n : ℕ) : 2 ^ n % 7 = 1 ∨ 2 ^ n % 7 = 2 ∨ 2 ^ n % 7 = 4 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    generalize 2 ^ n = x at *
    omega

theorem prime_sq_mod_three_of_ne_three (p : ℕ) (hp : p.Prime) (h : p ≠ 3) : p ^ 2 % 3 = 1 := by
  have h0 : p % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    exact h this.symm
  have h3 : p % 3 < 3 := Nat.mod_lt _ (by norm_num)
  rw [Nat.pow_mod]
  interval_cases hr : p % 3
  · exact absurd rfl h0
  · norm_num
  · norm_num

theorem three_not_dvd_sq_add_one (n : ℤ) : ¬ (3 : ℤ) ∣ n ^ 2 + 1 := by
  intro h
  rw [Int.dvd_iff_emod_eq_zero] at h
  have hc : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hc with hc | hc | hc <;>
  · rw [pow_two, Int.add_emod, Int.mul_emod, hc] at h
    norm_num at h

theorem prime_three_mod_four_not_dvd_sq_add_one (p n : ℕ) (hp : p.Prime) (h : p % 4 = 3) : ¬ p ∣ n ^ 2 + 1 := by
  intro hdvd
  haveI := Fact.mk hp
  have h0 : ((n ^ 2 + 1 : ℕ) : ZMod p) = 0 :=
    (CharP.cast_eq_zero_iff (ZMod p) p _).mpr hdvd
  push_cast at h0
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨(n : ZMod p), ?_⟩
    linear_combination -h0
  rw [ZMod.exists_sq_eq_neg_one_iff] at hsq
  exact hsq h

theorem prime_one_mod_four_sum_two_squares (p : ℕ) (hp : p.Prime) (h : p % 4 = 1) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := by
  haveI : Fact p.Prime := ⟨hp⟩
  exact Nat.Prime.sq_add_sq (by omega)

theorem lagrange_four_squares_nat (n : ℕ) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n := by
  exact Nat.sum_four_squares n

theorem totient_lt_self_of_one_lt (n : ℕ) (h : 1 < n) : Nat.totient n < n := by
  exact Nat.totient_lt n h

theorem nine_dvd_iff_nine_dvd_digit_sum (n : ℕ) : 9 ∣ n ↔ 9 ∣ (Nat.digits 10 n).sum := by
  first
  | exact Nat.nine_dvd_iff n
  | exact (Nat.nine_dvd_iff n)
  | exact (by
      have h := Nat.modEq_nine_digits_sum n
      constructor
      · intro h1
        exact (Nat.modEq_zero_iff_dvd).1 (h.symm.trans ((Nat.modEq_zero_iff_dvd).2 h1))
      · intro h1
        exact (Nat.modEq_zero_iff_dvd).1 (h.trans ((Nat.modEq_zero_iff_dvd).2 h1)))

theorem modeq_mul_of_coprime_modeq (m n a b : ℕ) (h : Nat.Coprime m n) (h1 : a ≡ b [MOD m]) (h2 : a ≡ b [MOD n]) : a ≡ b [MOD m * n] := by
  first
  | exact (Nat.modEq_and_modEq_iff_modEq_mul h).1 ⟨h1, h2⟩
  | (rw [Nat.modEq_iff_dvd] at *
     push_cast
     exact IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.mpr h) h1 h2)

theorem totient_dvd_totient_of_dvd (m n : ℕ) (h : m ∣ n) : Nat.totient m ∣ Nat.totient n := by
  exact Nat.totient_dvd_of_dvd h

theorem totient_mul_of_coprime (m n : ℕ) (h : Nat.Coprime m n) : Nat.totient (m * n) = Nat.totient m * Nat.totient n := by
  exact Nat.totient_mul h

theorem exists_prime_between_self_and_double (n : ℕ) (h : n ≠ 0) : ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2 * n := by
  exact Nat.exists_prime_lt_and_le_two_mul n h

theorem modeq_gcd_eq_nat (a b m : ℕ) (h : a ≡ b [MOD m]) : Nat.gcd a m = Nat.gcd b m := by
  have h' : a % m = b % m := h
  rw [Nat.gcd_comm a m, Nat.gcd_comm b m, Nat.gcd_rec m a, Nat.gcd_rec m b, h']

theorem coprime_of_modeq_coprime (a b m : ℕ) (h : a ≡ b [MOD m]) (hc : Nat.Coprime a m) : Nat.Coprime b m := by
  have h' : a % m = b % m := h
  have h1 : Nat.gcd a m = 1 := hc
  show Nat.gcd b m = 1
  rw [Nat.gcd_comm b m, Nat.gcd_rec m b, ← h', ← Nat.gcd_rec m a, Nat.gcd_comm m a]
  exact h1

theorem prime_ne_sq (p k : ℕ) (hp : p.Prime) : p ≠ k ^ 2 := by
  intro h
  have hdvd : k ∣ p := ⟨k, by rw [h]; ring⟩
  have h2 := hp.two_le
  rcases hp.eq_one_or_self_of_dvd k hdvd with h1 | h1
  · subst h1
    nlinarith
  · subst h1
    nlinarith

theorem six_dvd_cube_add_five_mul (n : ℤ) : 6 ∣ n ^ 3 + 5 * n := by
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rw [Int.dvd_iff_emod_eq_zero]
  rcases h with h | h | h | h | h | h <;> simp [pow_succ, Int.add_emod, Int.mul_emod, h]

theorem int_sq_sub_sq_ne_four_mul_add_two (x y k : ℤ) : x ^ 2 - y ^ 2 ≠ 4 * k + 2 := by
  intro h
  have sq : ∀ z : ℤ, z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := by
    intro z
    have : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
    rcases this with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]
  have hx := sq x
  have hy := sq y
  omega

theorem three_dvd_two_pow_add_one_of_odd (n : ℕ) (h : Odd n) : 3 ∣ 2 ^ n + 1 := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h2 : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by ring
    rw [h2]
    generalize 2 ^ (2 * k + 1) = m at ih ⊢
    omega

theorem five_dvd_two_pow_four_mul_add_one_add_three (n : ℕ) : 5 ∣ 2 ^ (4 * n + 1) + 3 := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h : (2:ℕ)^(4*(k+1)+1) = 16 * 2^(4*k+1) := by ring
    rw [h]
    generalize (2:ℕ)^(4*k+1) = x at *
    omega

theorem sq_mul_squarefree_decomp (n : ℕ) : ∃ a b : ℕ, b ^ 2 * a = n ∧ Squarefree a := by
  first
    | exact Nat.sq_mul_squarefree n
    | exact Nat.sq_mul_squarefree_of_pos' n

theorem exists_two_pow_mul_odd (n : ℕ) (h : n ≠ 0) : ∃ k m : ℕ, Odd m ∧ n = 2 ^ k * m := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨j, hj⟩ := he
      have hj0 : j ≠ 0 := by omega
      have hlt : j < n := by omega
      obtain ⟨k, m, hm, hk⟩ := ih j hlt hj0
      refine ⟨k + 1, m, hm, ?_⟩
      rw [hj, hk, pow_succ]
      ring
    · exact ⟨0, n, ho, by simp⟩

theorem prime_of_no_divisor_le_sqrt (n : ℕ) (h2 : 2 ≤ n) (h : ∀ m : ℕ, 2 ≤ m → m * m ≤ n → ¬ m ∣ n) : n.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨h2, fun m hm hms => h m hm ?_⟩
  exact le_trans (Nat.mul_le_mul hms hms) (Nat.sqrt_le n)

theorem even_prime_eq_two (p : ℕ) (hp : p.Prime) (h : Even p) : p = 2 := by
  exact (Nat.Prime.even_iff hp).mp h

theorem prime_dvd_choose_of_lt (p k : ℕ) (hp : p.Prime) (hk0 : k ≠ 0) (hkp : k < p) : p ∣ Nat.choose p k := by
  first
  | exact hp.dvd_choose_self hk0 hkp
  | exact Nat.Prime.dvd_choose_self hk0 hkp
  | (
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h := Nat.succ_mul_choose_eq q j
    have hd : (q + 1) ∣ Nat.choose (q + 1) (j + 1) * (j + 1) := by
      refine ⟨Nat.choose q j, ?_⟩
      simpa [Nat.succ_eq_add_one] using h.symm
    rcases (Nat.Prime.dvd_mul hp).mp hd with h1 | h1
    · exact h1
    · exfalso
      have := Nat.le_of_dvd (by omega) h1
      omega)

theorem brahmagupta_fibonacci_identity (a b c d : ℤ) : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 := by
  ring

theorem totient_eq_pred_iff_prime (p : ℕ) (hp : 0 < p) : Nat.totient p = p - 1 ↔ p.Prime := by
  exact Nat.totient_eq_iff_prime hp

theorem perfect_iff_sum_divisors_eq_two_mul_nat (n : ℕ) (h : 0 < n) : Nat.Perfect n ↔ ∑ d ∈ Nat.divisors n, d = 2 * n := by
  exact Nat.perfect_iff_sum_divisors_eq_two_mul h

theorem three_dvd_of_three_dvd_sq (n : ℤ) (h : (3 : ℤ) ∣ n ^ 2) : (3 : ℤ) ∣ n := by
  have hp : Prime (3 : ℤ) := by
    exact_mod_cast Nat.prime_iff_prime_int.mp Nat.prime_three
  exact hp.dvd_of_dvd_pow h

theorem coprime_mul_iff_left_nat (a b c : ℕ) : Nat.Coprime (a * b) c ↔ Nat.Coprime a c ∧ Nat.Coprime b c := by
  exact Nat.coprime_mul_iff_left

theorem lcm_mul_left_nat (a b c : ℕ) : Nat.lcm (a * b) (a * c) = a * Nat.lcm b c := by
  first
    | exact Nat.lcm_mul_left
    | exact Nat.lcm_mul_left ..
    | (rcases Nat.eq_zero_or_pos a with rfl | ha
       · simp
       · rcases Nat.eq_zero_or_pos (Nat.gcd b c) with hg | hg
         · have hb : b = 0 := Nat.eq_zero_of_gcd_eq_zero_left hg
           have hc : c = 0 := Nat.eq_zero_of_gcd_eq_zero_right hg
           subst hb; subst hc; simp
         · have hpos : 0 < a * Nat.gcd b c := Nat.mul_pos ha hg
           apply Nat.eq_of_mul_eq_mul_left hpos
           have h1 := Nat.gcd_mul_lcm (a * b) (a * c)
           have h2 := Nat.gcd_mul_lcm b c
           rw [Nat.gcd_mul_left] at h1
           rw [h1]
           calc a * b * (a * c) = a * a * (b * c) := by ring
             _ = a * a * (Nat.gcd b c * Nat.lcm b c) := by rw [h2]
             _ = a * Nat.gcd b c * (a * Nat.lcm b c) := by ring)

theorem prime_pow_dvd_prime_pow_iff (p a b : ℕ) (hp : p.Prime) : p ^ a ∣ p ^ b ↔ a ≤ b := by
  first
  | exact Nat.pow_dvd_pow_iff_le_right hp.one_lt
  | constructor
    · intro h
      by_contra hc
      push_neg at hc
      have h1 : p ^ a ≤ p ^ b := Nat.le_of_dvd (pow_pos hp.pos b) h
      have h2 : p ^ b < p ^ a := Nat.pow_lt_pow_right hp.one_lt hc
      omega
    · intro h
      exact pow_dvd_pow p h

theorem dvd_two_pow_iff_exists_pow (d k : ℕ) : d ∣ 2 ^ k ↔ ∃ i : ℕ, i ≤ k ∧ d = 2 ^ i := by
  exact Nat.dvd_prime_pow Nat.prime_two

theorem eight_dvd_odd_sq_sub_one_int (n : ℤ) (h : Odd n) : (8 : ℤ) ∣ n ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨r, hr⟩ := Int.even_mul_succ_self k
  refine ⟨r, ?_⟩
  have h2 : (2*k+1)^2 - 1 = 4*(k*(k+1)) := by ring
  rw [h2, hr]
  ring

theorem exists_prime_gt_modeq_one_nat (n k : ℕ) (hk : k ≠ 0) : ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≡ 1 [MOD k] := by
  exact Nat.exists_prime_gt_modEq_one n hk

theorem sum_first_odd_numbers_eq_sq (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem sum_mul_factorial_add_one_eq_factorial (n : ℕ) : (∑ k ∈ Finset.range n, k * k.factorial) + 1 = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ]
    nlinarith [ih]

theorem prime_three_mod_four_dvd_sq_add_sq_imp (p a b : ℕ) (hp : p.Prime) (h : p % 4 = 3) (hd : p ∣ a ^ 2 + b ^ 2) : p ∣ a ∧ p ∣ b := by
  haveI := Fact.mk hp
  have cast : ∀ n : ℕ, (n : ZMod p) = 0 ↔ p ∣ n := by
    intro n
    first
      | exact ZMod.natCast_zmod_eq_zero_iff_dvd n p
      | exact ZMod.natCast_eq_zero_iff n p
  have h1 : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = 0 := by
    have := (cast (a ^ 2 + b ^ 2)).mpr hd
    push_cast at this
    exact this
  have key : ∀ x y : ZMod p, x ^ 2 + y ^ 2 = 0 → y = 0 := by
    intro x y hxy
    by_contra hy
    have h2 : (x * y⁻¹) * (x * y⁻¹) = -1 := by
      field_simp
      linear_combination hxy
    have hsq : IsSquare (-1 : ZMod p) := ⟨_, h2.symm⟩
    have := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq
    omega
  have hb := key _ _ h1
  have ha := key _ _ (by rw [add_comm]; exact h1)
  exact ⟨(cast a).mp ha, (cast b).mp hb⟩

theorem four_dvd_sq_add_sq_imp (x y : ℤ) (h : 4 ∣ x ^ 2 + y ^ 2) : 2 ∣ x ∧ 2 ∣ y := by
  have h4 : (x ^ 2 + y ^ 2) % 4 = 0 := Int.emod_eq_zero_of_dvd h
  have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  have hy : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
  refine ⟨?_, ?_⟩ <;>
  rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
  first
    | omega
    | (simp [pow_two, Int.add_emod, Int.mul_emod, hx, hy] at h4)

theorem int_sq_ne_five_mul_sq_add_two (x y : ℤ) : x ^ 2 ≠ 5 * y ^ 2 + 2 := by
  intro h
  have h1 : x^2 % 5 = 2 := by omega
  have h2 : x^2 % 5 = (x%5)*(x%5) % 5 := by rw [pow_two, Int.mul_emod]
  have h3 : x%5=0 ∨ x%5=1 ∨ x%5=2 ∨ x%5=3 ∨ x%5=4 := by omega
  rcases h3 with h3|h3|h3|h3|h3 <;> rw [h3] at h2 <;> omega

theorem five_dvd_five_consecutive_product (n : ℤ) : 5 ∣ n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
  have h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h with h | h | h | h | h
  · have h0 : (5:ℤ) ∣ n := by omega
    exact (((h0.mul_right _).mul_right _).mul_right _).mul_right _
  · have h0 : (5:ℤ) ∣ n + 4 := by omega
    exact h0.mul_left _
  · have h0 : (5:ℤ) ∣ n + 3 := by omega
    exact (h0.mul_left _).mul_right _
  · have h0 : (5:ℤ) ∣ n + 2 := by omega
    exact ((h0.mul_left _).mul_right _).mul_right _
  · have h0 : (5:ℤ) ∣ n + 1 := by omega
    exact (((h0.mul_left _).mul_right _).mul_right _).mul_right _

theorem int_pow_six_mod_seven_of_not_dvd (n : ℤ) (h : ¬ (7 : ℤ) ∣ n) : n ^ 6 % 7 = 1 := by
  have h1 : n ^ 6 % 7 = (n % 7) ^ 6 % 7 := by
    have := ((Int.mod_modEq n 7).symm.pow 6)
    exact this
  have h0 : n % 7 ≠ 0 := by
    intro h'
    exact h (Int.dvd_of_emod_eq_zero h')
  have h2 : 0 ≤ n % 7 := Int.emod_nonneg n (by norm_num)
  have h3 : n % 7 < 7 := Int.emod_lt_of_pos n (by norm_num)
  rw [h1]
  generalize n % 7 = r at *
  interval_cases r <;> simp_all

theorem seven_dvd_ten_mul_add_iff (a b : ℤ) : (7 : ℤ) ∣ 10 * a + b ↔ (7 : ℤ) ∣ a - 2 * b := by
  omega

theorem eleven_dvd_ten_mul_add_iff (a b : ℤ) : (11 : ℤ) ∣ 10 * a + b ↔ (11 : ℤ) ∣ a - b := by
  constructor
  · intro h
    have h2 : (11:ℤ) ∣ 11 * a - (10 * a + b) := dvd_sub (dvd_mul_right 11 a) h
    have h3 : 11 * a - (10 * a + b) = a - b := by ring
    rw [h3] at h2
    exact h2
  · intro h
    have h2 : (11:ℤ) ∣ 11 * a - (a - b) := dvd_sub (dvd_mul_right 11 a) h
    have h3 : 11 * a - (a - b) = 10 * a + b := by ring
    rw [h3] at h2
    exact h2

theorem thirteen_dvd_ten_mul_add_iff (a b : ℤ) : (13 : ℤ) ∣ 10 * a + b ↔ (13 : ℤ) ∣ a + 4 * b := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨4 * k - 3 * a, by linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨10 * k - 3 * b, by linarith⟩

theorem thirteen_dvd_four_three_combination (n : ℕ) : 13 ∣ 4 ^ (2 * n + 1) + 3 ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h : 4^(2*(k+1)+1) + 3^(k+1+2) = 3*(4^(2*k+1) + 3^(k+2)) + 13*4^(2*k+1) := by ring
    rw [h]
    exact dvd_add (dvd_mul_of_dvd_right ih 3) (dvd_mul_right 13 _)

theorem int_modeq_inverse_unique (m a x y : ℤ) (hx : a * x ≡ 1 [ZMOD m]) (hy : a * y ≡ 1 [ZMOD m]) : x ≡ y [ZMOD m] := by
  have h1 : x * 1 ≡ x * (a * y) [ZMOD m] := (hy.symm).mul_left x
  have h2 : (a * x) * y ≡ 1 * y [ZMOD m] := hx.mul_right y
  have e1 : x * 1 = x := by ring
  have e2 : x * (a * y) = (a * x) * y := by ring
  have e3 : 1 * y = y := by ring
  rw [e1, e2] at h1
  rw [e3] at h2
  exact h1.trans h2

theorem int_gcd_eq_of_modeq (a b m : ℤ) (h : a ≡ b [ZMOD m]) : Int.gcd a m = Int.gcd b m := by
  obtain ⟨k, hk⟩ := h.symm.dvd
  have h2 : a = b + m * k := by linarith
  subst h2
  first
    | simp
    | simp [mul_comm]
    | simp [Int.gcd_comm, mul_comm]
    | (rw [Int.gcd_comm, Int.gcd_comm b m]; simp [mul_comm])

theorem ten_dvd_factorial_of_five_le (n : ℕ) (h : 5 ≤ n) : 10 ∣ n.factorial := by
  have h1 : Nat.factorial 5 ∣ Nat.factorial n := Nat.factorial_dvd_factorial h
  have h2 : 10 ∣ Nat.factorial 5 := by
    norm_num [Nat.factorial]
  exact Nat.dvd_trans h2 h1

theorem totient_two_pow (k : ℕ) (hk : 0 < k) : Nat.totient (2 ^ k) = 2 ^ (k - 1) := by
  rw [Nat.totient_prime_pow Nat.prime_two hk]
  simp

theorem totient_two_mul_of_even (n : ℕ) (h : Even n) : Nat.totient (2 * n) = 2 * Nat.totient n := by
  exact Nat.totient_mul_of_dvd (even_iff_two_dvd.mp h)

theorem not_squarefree_prime_sq (p : ℕ) (hp : p.Prime) : ¬ Squarefree (p ^ 2) := by
  intro h
  have h1 : IsUnit p := h p (by rw [pow_two])
  exact hp.ne_one (Nat.isUnit_iff.mp h1)

theorem squarefree_mul_distinct_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) : Squarefree (p * q) := by
  rw [Nat.squarefree_mul ((Nat.coprime_primes hp hq).mpr h)]
  constructor
  · first
      | exact hp.squarefree
      | exact Irreducible.squarefree hp.irreducible
  · first
      | exact hq.squarefree
      | exact Irreducible.squarefree hq.irreducible

theorem int_gcd_mul_add_of_gcd_eq_one (a b : ℤ) (h : Int.gcd a b = 1) : Int.gcd (a * b) (a + b) = 1 := by
  have hab : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr h
  obtain ⟨u, v, huv⟩ := hab
  have h1 : IsCoprime a (a + b) := ⟨u - v, v, by linear_combination huv⟩
  have h2 : IsCoprime b (a + b) := ⟨v - u, u, by linear_combination huv⟩
  exact Int.isCoprime_iff_gcd_eq_one.mp (h1.mul_left h2)

theorem pythagorean_triple_not_both_odd (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : ¬ (Odd a ∧ Odd b) := by
  rintro ⟨⟨k, hk⟩, ⟨m, hm⟩⟩
  obtain ⟨n, hn | hn⟩ := Int.even_or_odd' c
  · subst hk hm hn
    have key : 4*(k^2+k+m^2+m) + 2 = 4*n^2 := by nlinarith
    generalize k^2+k+m^2+m = x at key
    generalize n^2 = y at key
    omega
  · subst hk hm hn
    have key : 4*(k^2+k+m^2+m) + 2 = 4*(n^2+n) + 1 := by nlinarith
    generalize k^2+k+m^2+m = x at key
    generalize n^2+n = y at key
    omega

theorem minFac_ninety_one : Nat.minFac 91 = 7 := by
  first
  | norm_num
  | decide
  | (have h1 := Nat.minFac_dvd 91
     have h2 : Nat.minFac 91 ≤ 7 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num : 7 ∣ 91)
     have h3 := (Nat.minFac_prime (by norm_num : 91 ≠ 1)).two_le
     generalize Nat.minFac 91 = p at h1 h2 h3 ⊢
     interval_cases p <;> omega)

theorem prime_one_thousand_nine : Nat.Prime 1009 := by norm_num

theorem gcd_123456_7890 : Nat.gcd 123456 7890 = 6 := by
  norm_num

theorem card_divisors_hundred : (Nat.divisors 100).card = 9 := by
  first
    | decide
    | rfl
    | (simp [Nat.divisors]; decide)

theorem totient_hundred : Nat.totient 100 = 40 := by
  have h4 : Nat.totient (2^2) = 2^(2-1)*(2-1) :=
    Nat.totient_prime_pow Nat.prime_two (by norm_num)
  have h25 : Nat.totient (5^2) = 5^(2-1)*(5-1) :=
    Nat.totient_prime_pow (by norm_num) (by norm_num)
  have hc : Nat.Coprime (2^2) (5^2) := by norm_num
  calc Nat.totient 100 = Nat.totient (2^2 * 5^2) := by norm_num
    _ = Nat.totient (2^2) * Nat.totient (5^2) := Nat.totient_mul hc
    _ = 40 := by
      first
        | (rw [h4, h25]; done)
        | (rw [h4, h25]; norm_num)

theorem lcm_twelve_eighteen : Nat.lcm 12 18 = 36 := by
  decide

theorem carmichael_561_fermat_two : ¬ Nat.Prime 561 ∧ 2 ^ 560 ≡ 1 [MOD 561] := by
  constructor
  · first | norm_num | decide
  · unfold Nat.ModEq
    first
      | (have h : (2:ℕ)^560 = (2^10)^56 := by rw [← pow_mul]
         rw [h, Nat.pow_mod]
         norm_num)
      | decide +kernel

theorem primeFactors_threehundred_sixty : Nat.primeFactors 360 = {2, 3, 5} := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hd, _⟩
    have h : p ∣ 2^3*3^2*5 := by
      norm_num
      exact hd
    rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
      · have := hp.dvd_of_dvd_pow h
        left
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this
      · have := hp.dvd_of_dvd_pow h
        right; left
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 this
    · right; right
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 h
  · rintro (rfl|rfl|rfl) <;> norm_num

theorem coprime_two_pow_three_pow (m n : ℕ) : Nat.Coprime (2 ^ m) (3 ^ n) := by
  exact Nat.Coprime.pow m n (by norm_num)

theorem five_pow_modeq_one_four (n : ℕ) : 5 ^ n ≡ 1 [MOD 4] := by
  have h : 5 ≡ 1 [MOD 4] := by decide
  have := h.pow n
  rwa [one_pow] at this

theorem two_pow_succ_mod_ten_cases (n : ℕ) : 2 ^ (n + 1) % 10 = 2 ∨ 2 ^ (n + 1) % 10 = 4 ∨ 2 ^ (n + 1) % 10 = 6 ∨ 2 ^ (n + 1) % 10 = 8 := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) * 2 := pow_succ 2 (k + 1)
    rw [h]
    generalize 2 ^ (k + 1) = x at ih ⊢
    omega

theorem three_pow_four_mul_modeq_one_ten (n : ℕ) : 3 ^ (4 * n) ≡ 1 [MOD 10] := by
  rw [pow_mul]
  have h : (3^4 : ℕ) ≡ 1 [MOD 10] := by
    unfold Nat.ModEq
    norm_num
  have h2 := h.pow n
  rwa [one_pow] at h2

theorem not_three_dvd_two_pow (n : ℕ) : ¬ 3 ∣ 2 ^ n := by
  intro h
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h
  omega

theorem coprime_two_mul_add_one_mul_self_succ (n : ℕ) : Nat.Coprime (2 * n + 1) (n * (n + 1)) := by
  have h1 : Nat.Coprime (2*n+1) n := by
    have h : Nat.gcd (2*n+1) n ∣ 1 := by
      have a := Nat.gcd_dvd_left (2*n+1) n
      have b := Nat.gcd_dvd_right (2*n+1) n
      have c : Nat.gcd (2*n+1) n ∣ 2*n := Dvd.dvd.mul_left b 2
      exact (Nat.dvd_add_right c).mp a
    exact Nat.dvd_one.mp h
  have h2 : Nat.Coprime (2*n+1) (n+1) := by
    have h : Nat.gcd (2*n+1) (n+1) ∣ 1 := by
      have a := Nat.gcd_dvd_left (2*n+1) (n+1)
      have b := Nat.gcd_dvd_right (2*n+1) (n+1)
      have c : Nat.gcd (2*n+1) (n+1) ∣ 2*n+1+1 := by
        have := Dvd.dvd.mul_left b 2
        rwa [show 2*(n+1) = 2*n+1+1 by ring] at this
      exact (Nat.dvd_add_right a).mp c
    exact Nat.dvd_one.mp h
  exact Nat.Coprime.mul_right h1 h2

theorem add_one_dvd_pow_two_mul_sub_one (a : ℤ) (n : ℕ) : a + 1 ∣ a ^ (2 * n) - 1 := by
  have h : a^2 - 1 ∣ (a^2)^n - 1^n := sub_dvd_pow_sub_pow _ _ _
  rw [one_pow, ← pow_mul] at h
  have h2 : a + 1 ∣ a^2 - 1 := ⟨a - 1, by ring⟩
  exact h2.trans h

theorem forty_two_dvd_pow_seven_sub_self (n : ℤ) : 42 ∣ n ^ 7 - n := by
  have h : ∀ x : ZMod 42, x ^ 7 - x = 0 := by decide
  have h2 := h (n : ZMod 42)
  have h3 : ((n ^ 7 - n : ℤ) : ZMod 42) = 0 := by
    push_cast
    exact h2
  have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 7 - n) 42).mp h3
  exact_mod_cast h4

theorem primeCounting_ten : Nat.primeCounting 10 = 4 := by
  first
  | norm_num [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
  | decide
  | rfl
  | (simp [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]; norm_num)

theorem prime_sum_two_squares_cases (p x y : ℕ) (hp : p.Prime) (h : x ^ 2 + y ^ 2 = p) : p = 2 ∨ p % 4 = 1 := by
  rcases hp.eq_two_or_odd with h2 | h2
  · left; exact h2
  · right
    have hx : x^2 % 4 = 0 ∨ x^2 % 4 = 1 := by
      have : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
      rcases this with h | h | h | h <;> simp [pow_two, Nat.mul_mod, h]
    have hy : y^2 % 4 = 0 ∨ y^2 % 4 = 1 := by
      have : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
      rcases this with h | h | h | h <;> simp [pow_two, Nat.mul_mod, h]
    generalize x^2 = a at *
    generalize y^2 = b at *
    omega

theorem sophie_germain_identity (a b : ℤ) : a ^ 4 + 4 * b ^ 4 = (a ^ 2 + 2 * a * b + 2 * b ^ 2) * (a ^ 2 - 2 * a * b + 2 * b ^ 2) := by
  ring

theorem nat_fourth_pow_mod_ten_cases (n : ℕ) : n ^ 4 % 10 = 0 ∨ n ^ 4 % 10 = 1 ∨ n ^ 4 % 10 = 5 ∨ n ^ 4 % 10 = 6 := by
  have h : n ^ 4 % 10 = (n % 10) ^ 4 % 10 := Nat.pow_mod n 4 10
  have hk : n % 10 < 10 := Nat.mod_lt _ (by norm_num)
  rw [h]
  generalize n % 10 = k at *
  interval_cases k <;> first | decide | norm_num

theorem cube_injective_zmod_ten : ∀ a b : ZMod 10, a ^ 3 = b ^ 3 → a = b := by
  first
  | decide
  | (intro a b
     revert a b
     decide)
  | (intro a b
     fin_cases a <;> fin_cases b <;> decide)

theorem perfect_twenty_eight : Nat.Perfect 28 := by
  refine ⟨?_, by norm_num⟩
  first
    | decide
    | rfl
    | (simp [Nat.properDivisors]; decide)
    | (rw [show Nat.properDivisors 28 = {1, 2, 4, 7, 14} from by decide]; rfl)

theorem amicable_220_284 : ∑ d ∈ Nat.properDivisors 220, d = 284 ∧ ∑ d ∈ Nat.properDivisors 284, d = 220 := by
  constructor
  · first | decide +kernel | decide | rfl
  · first | decide +kernel | decide | rfl

theorem mersenne_primality_examples : Nat.Prime (2 ^ 13 - 1) ∧ ¬ Nat.Prime (2 ^ 11 - 1) := by
  refine ⟨?_, ?_⟩
  · norm_num
  · norm_num

theorem int_eq_or_eq_neg_of_dvd_dvd (a b : ℤ) (h1 : a ∣ b) (h2 : b ∣ a) : a = b ∨ a = -b := by
  have h : a.natAbs = b.natAbs :=
    Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr h1) (Int.natAbs_dvd_natAbs.mpr h2)
  exact Int.natAbs_eq_natAbs_iff.mp h

theorem dvd_sub_of_dvd_sub_sub (n a b c : ℤ) (h1 : n ∣ a - b) (h2 : n ∣ a - c) : n ∣ b - c := by
  have : b - c = (a - c) - (a - b) := by ring
  rw [this]
  exact dvd_sub h2 h1

theorem coprime_sq_add_self_add_one_mul_self_succ (n : ℕ) : Nat.Coprime (n ^ 2 + n + 1) (n * (n + 1)) := by
  have h : n^2+n+1 = n*(n+1)+1 := by ring
  rw [h]
  generalize n*(n+1) = m
  show Nat.gcd (m+1) m = 1
  exact Nat.dvd_one.mp ((Nat.dvd_add_right (Nat.gcd_dvd_right _ _)).mp (Nat.gcd_dvd_left _ _))

theorem sum_divisors_two_pow (k : ℕ) : ∑ d ∈ Nat.divisors (2 ^ k), d = 2 ^ (k + 1) - 1 := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, 2^i = 2^n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have : 0 < 2^n := by positivity
      omega
  rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
  first
    | exact h (k+1)
    | simpa using h (k+1)

theorem int_sq_mod_nine (n : ℤ) : n ^ 2 % 9 = 0 ∨ n ^ 2 % 9 = 1 ∨ n ^ 2 % 9 = 4 ∨ n ^ 2 % 9 = 7 := by
  have key : n ^ 2 % 9 = ((n % 9) * (n % 9)) % 9 := by
    rw [pow_two, Int.mul_emod]
  have h : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 6 ∨ n % 9 = 7 ∨ n % 9 = 8 := by
    omega
  rw [key]
  rcases h with h | h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num

theorem int_sq_add_sq_mod_four (x y : ℤ) : (x ^ 2 + y ^ 2) % 4 = 0 ∨ (x ^ 2 + y ^ 2) % 4 = 1 ∨ (x ^ 2 + y ^ 2) % 4 = 2 := by
  have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  have hy : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
  rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, hx, hy]

theorem prime_mod_three_cases (p : ℕ) (hp : p.Prime) (h : p ≠ 3) : p % 3 = 1 ∨ p % 3 = 2 := by
  by_contra hc
  push_neg at hc
  have h0 : p % 3 = 0 := by omega
  have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
  exact h this.symm

theorem prime_mod_five_cases (p : ℕ) (hp : p.Prime) (h : p ≠ 5) : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by
  by_cases h0 : p % 5 = 0
  · exfalso
    have hd : 5 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp hd
    exact h this.symm
  · omega

theorem two_dvd_fib_iff_three_dvd (n : ℕ) : 2 ∣ Nat.fib n ↔ 3 ∣ n := by
  have h := Nat.fib_gcd 3 n
  have e : Nat.fib 3 = 2 := by decide
  constructor
  · intro h2
    have hg : Nat.gcd (Nat.fib 3) (Nat.fib n) = 2 := by
      rw [e]; exact Nat.gcd_eq_left h2
    rw [← h] at hg
    have hd : Nat.gcd 3 n ∣ 3 := Nat.gcd_dvd_left 3 n
    have hc : Nat.gcd 3 n = 1 ∨ Nat.gcd 3 n = 3 := (Nat.dvd_prime Nat.prime_three).1 hd
    rcases hc with h1 | h3
    · rw [h1] at hg
      simp at hg
    · rw [← h3]; exact Nat.gcd_dvd_right 3 n
  · intro h3
    have hg : Nat.gcd 3 n = 3 := Nat.gcd_eq_left h3
    rw [hg] at h
    have hd : Nat.gcd (Nat.fib 3) (Nat.fib n) ∣ Nat.fib n := Nat.gcd_dvd_right _ _
    rw [← h, e] at hd
    exact hd

theorem thirteen_dvd_int_pow_twelve_sub_one (n : ℤ) (h : ¬ (13 : ℤ) ∣ n) : (13 : ℤ) ∣ n ^ 12 - 1 := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have h1 : ((n : ZMod 13)) ≠ 0 := by
    intro h0
    apply h
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd n 13).mp h0
    exact_mod_cast this
  have h2 := ZMod.pow_card_sub_one_eq_one h1
  have h3 : ((n^12 - 1 : ℤ) : ZMod 13) = 0 := by
    push_cast
    have h4 : (n:ZMod 13)^12 = 1 := by simpa using h2
    rw [h4]; simp
  have h5 := (ZMod.intCast_zmod_eq_zero_iff_dvd (n^12-1) 13).mp h3
  exact_mod_cast h5

theorem twentyfour_dvd_odd_cube_sub_self (n : ℤ) (h : Odd n) : (24 : ℤ) ∣ n ^ 3 - n := by
  obtain ⟨k, hk⟩ := h
  have h2 : n % 2 = 1 := by omega
  have h24 : n % 24 = 0 ∨ n % 24 = 1 ∨ n % 24 = 2 ∨ n % 24 = 3 ∨ n % 24 = 4 ∨ n % 24 = 5 ∨ n % 24 = 6 ∨ n % 24 = 7 ∨ n % 24 = 8 ∨ n % 24 = 9 ∨ n % 24 = 10 ∨ n % 24 = 11 ∨ n % 24 = 12 ∨ n % 24 = 13 ∨ n % 24 = 14 ∨ n % 24 = 15 ∨ n % 24 = 16 ∨ n % 24 = 17 ∨ n % 24 = 18 ∨ n % 24 = 19 ∨ n % 24 = 20 ∨ n % 24 = 21 ∨ n % 24 = 22 ∨ n % 24 = 23 := by omega
  rw [Int.dvd_iff_emod_eq_zero]
  rcases h24 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals first
    | (exfalso; omega)
    | (simp [h, pow_succ, Int.sub_emod, Int.mul_emod])

theorem two_dvd_choose_two_mul_self (n : ℕ) (hn : 0 < n) : 2 ∣ Nat.choose (2 * n) n := by
  first
  | exact Nat.two_dvd_centralBinom_of_one_le hn
  | simpa [Nat.centralBinom_eq_two_mul_choose] using Nat.two_dvd_centralBinom_of_one_le hn

theorem card_divisors_sixty : (Nat.divisors 60).card = 12 := by
  first
    | decide
    | rfl
    | simp [Nat.divisors]

theorem sum_divisors_twelve : ∑ d ∈ Nat.divisors 12, d = 28 := by
  first
    | decide
    | rfl
    | (simp [Nat.divisors]; decide)

theorem gcd_1071_462 : Nat.gcd 1071 462 = 21 := by
  norm_num

theorem lcm_eighty_four_ninety : Nat.lcm 84 90 = 1260 := by
  decide

theorem linear_congruence_three_four_mod_seven (x : ℤ) : 3 * x ≡ 4 [ZMOD 7] ↔ x ≡ 6 [ZMOD 7] := by
  unfold Int.ModEq
  omega

theorem crt_three_five_iff_mod_fifteen (x : ℤ) : (x ≡ 2 [ZMOD 3] ∧ x ≡ 3 [ZMOD 5]) ↔ x ≡ 8 [ZMOD 15] := by
  simp only [Int.ModEq]
  omega

theorem prime_seven_thousand_nine_hundred_nineteen : Nat.Prime 7919 := by
  norm_num

theorem primeCounting_twenty : Nat.primeCounting 20 = 8 := by
  first
    | decide
    | rfl
    | norm_num [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]

theorem add_dvd_pow_two_mul_sub_pow_two_mul (a b : ℤ) (n : ℕ) : a + b ∣ a ^ (2 * n) - b ^ (2 * n) := by
  rw [pow_mul, pow_mul]
  have h : a^2 - b^2 ∣ (a^2)^n - (b^2)^n := sub_dvd_pow_sub_pow _ _ _
  have h2 : a + b ∣ a^2 - b^2 := Dvd.intro (a - b) (by ring)
  exact h2.trans h

theorem nine_dvd_four_pow_add_fifteen_mul_sub_one (n : ℕ) : (9 : ℤ) ∣ 4 ^ n + 15 * (n : ℤ) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨4 * k + 2 - 5 * (n : ℤ), ?_⟩
    push_cast
    rw [pow_succ]
    linarith

theorem sixty_four_dvd_nine_pow_sub_eight_mul_sub_one (n : ℕ) : (64 : ℤ) ∣ 9 ^ n - 8 * (n : ℤ) - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨9 * c + k, by push_cast; rw [pow_succ]; linarith⟩

theorem prime_dvd_two_pow_pred_sub_one (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : (p : ℤ) ∣ 2 ^ (p - 1) - 1 := by
  have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm h)
  have hcop : IsCoprime (2:ℤ) (p:ℤ) := by
    have := Nat.isCoprime_iff_coprime.mpr hc
    exact_mod_cast this
  have h2 := Int.ModEq.pow_card_sub_one_eq_one hp hcop
  exact (Int.modEq_iff_dvd.mp h2.symm)

theorem exists_sq_modeq_neg_one_of_prime_one_mod_four (p : ℕ) (hp : p.Prime) (h : p % 4 = 1) : ∃ x : ℤ, x ^ 2 ≡ -1 [ZMOD p] := by
  haveI := Fact.mk hp
  have h1 : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  obtain ⟨y, hy⟩ := h1
  refine ⟨(y.val : ℤ), ?_⟩
  have this : ((y.val : ℤ) : ZMod p) = y := by simp
  apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
  rw [Int.cast_pow, this, Int.cast_neg, Int.cast_one, pow_two]
  exact hy.symm

theorem totient_two_mul_prime (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : Nat.totient (2 * p) = p - 1 := by
  have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm h)
  rw [Nat.totient_mul hc, Nat.totient_prime hp, Nat.totient_two, one_mul]

theorem not_prime_pow_four_add_sq_add_one (n : ℕ) (h : 1 < n) : ¬ Nat.Prime (n ^ 4 + n ^ 2 + 1) := by
  intro hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : 1 ≤ m := by omega
  have eq : (m+1)^4 + (m+1)^2 + 1 = (m^2 + 3*m + 3) * (m^2 + m + 1) := by ring
  rw [eq] at hp
  rcases Nat.prime_mul_iff.mp hp with ⟨_, h2⟩ | ⟨_, h2⟩
  · nlinarith
  · nlinarith

theorem not_prime_cube_add_one (n : ℕ) (h : 1 < n) : ¬ Nat.Prime (n ^ 3 + 1) := by
  intro hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hd : (m + 2 + 1) ∣ (m + 2) ^ 3 + 1 := ⟨m^2 + 3*m + 3, by ring⟩
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h2
  · omega
  · have h3 : 0 ≤ m ^ 3 := Nat.zero_le _
    have h4 : 0 ≤ m ^ 2 := Nat.zero_le _
    nlinarith [h3, h4]

theorem eq_succ_of_prime_sq_sub_sq (a b : ℕ) (h : Nat.Prime (a ^ 2 - b ^ 2)) : a = b + 1 := by
  have hlt : b < a := by
    by_contra hn
    push_neg at hn
    have h1 : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hn 2
    have h2 : a ^ 2 - b ^ 2 = 0 := by omega
    rw [h2] at h
    exact Nat.not_prime_zero h
  obtain ⟨k, hk⟩ : ∃ k, a = b + k := ⟨a - b, by omega⟩
  subst hk
  have h3 : (b + k) ^ 2 - b ^ 2 = k * (2 * b + k) := by
    have h4 : (b + k) ^ 2 = b ^ 2 + k * (2 * b + k) := by ring
    omega
  rw [h3] at h
  rcases Nat.prime_mul_iff.mp h with ⟨hp, h5⟩ | ⟨hp, h5⟩
  · have := hp.two_le
    omega
  · omega

theorem not_perfect_of_prime (p : ℕ) (hp : p.Prime) : ¬ Nat.Perfect p := by
  intro h
  obtain ⟨h1, h2⟩ := h
  rw [Nat.Prime.properDivisors hp, Finset.sum_singleton] at h1
  exact hp.one_lt.ne h1

theorem abundant_twelve : 12 < ∑ d ∈ Nat.properDivisors 12, d := by
  decide

theorem zmod_thirteen_cube_cases (x : ZMod 13) : x ^ 3 = 0 ∨ x ^ 3 = 1 ∨ x ^ 3 = 5 ∨ x ^ 3 = 8 ∨ x ^ 3 = 12 := by
  revert x
  first
    | decide
    | (intro x; fin_cases x <;> decide)
    | (intro x; fin_cases x <;> simp <;> decide)

theorem exists_diff_of_squares_iff (n : ℤ) : (∃ a b : ℤ, a ^ 2 - b ^ 2 = n) ↔ n % 4 ≠ 2 := by
  constructor
  · rintro ⟨a, b, rfl⟩
    have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    have h1 : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
      rcases ha with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]
    have h2 : b ^ 2 % 4 = 0 ∨ b ^ 2 % 4 = 1 := by
      rcases hb with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]
    omega
  · intro h
    have : n % 2 = 1 ∨ n % 4 = 0 := by omega
    rcases this with h1 | h1
    · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      subst hk
      exact ⟨k + 1, k, by ring⟩
    · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k := ⟨n / 4, by omega⟩
      subst hk
      exact ⟨k + 1, k - 1, by ring⟩

theorem pow_totient_add_pow_totient_modeq_one (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (h : Nat.Coprime a b) : a ^ Nat.totient b + b ^ Nat.totient a ≡ 1 [MOD a * b] := by
  have hpa : 0 < Nat.totient a := by
    first | exact Nat.totient_pos.2 ha | exact Nat.totient_pos ha
  have hpb : 0 < Nat.totient b := by
    first | exact Nat.totient_pos.2 hb | exact Nat.totient_pos hb
  have h1 : a ^ Nat.totient b + b ^ Nat.totient a ≡ 1 [MOD a] := by
    have e : b ^ Nat.totient a ≡ 1 [MOD a] := Nat.ModEq.pow_totient h.symm
    have z : a ^ Nat.totient b ≡ 0 [MOD a] :=
      Nat.modEq_zero_iff_dvd.2 (dvd_pow_self a hpb.ne')
    simpa using z.add e
  have h2 : a ^ Nat.totient b + b ^ Nat.totient a ≡ 1 [MOD b] := by
    have e : a ^ Nat.totient b ≡ 1 [MOD b] := Nat.ModEq.pow_totient h
    have z : b ^ Nat.totient a ≡ 0 [MOD b] :=
      Nat.modEq_zero_iff_dvd.2 (dvd_pow_self b hpa.ne')
    simpa using e.add z
  exact (Nat.modEq_and_modEq_iff_modEq_mul h).1 ⟨h1, h2⟩

theorem generalized_crt_int_iff (a b m n : ℤ) : (∃ x : ℤ, x ≡ a [ZMOD m] ∧ x ≡ b [ZMOD n]) ↔ (Int.gcd m n : ℤ) ∣ a - b := by
  constructor
  · rintro ⟨x, hx1, hx2⟩
    have h1 : (Int.gcd m n : ℤ) ∣ m := Int.gcd_dvd_left ..
    have h2 : (Int.gcd m n : ℤ) ∣ n := Int.gcd_dvd_right ..
    have h3 : m ∣ a - x := Int.modEq_iff_dvd.mp hx1
    have h4 : n ∣ b - x := Int.modEq_iff_dvd.mp hx2
    have h5 := dvd_sub (dvd_trans h1 h3) (dvd_trans h2 h4)
    have : a - x - (b - x) = a - b := by ring
    rw [this] at h5
    exact h5
  · intro h
    obtain ⟨k, hk⟩ := h
    have hg := Int.gcd_eq_gcd_ab m n
    have this : a - b = (m * Int.gcdA m n + n * Int.gcdB m n) * k := by
      rw [← hg]; exact hk
    refine ⟨a - m * Int.gcdA m n * k, ?_, ?_⟩
    · apply Int.modEq_iff_dvd.mpr
      exact ⟨Int.gcdA m n * k, by ring⟩
    · apply Int.modEq_iff_dvd.mpr
      refine ⟨-(Int.gcdB m n * k), ?_⟩
      linear_combination (-1 : ℤ) * this

theorem coprime_iff_no_common_prime_divisor (a b : ℕ) : Nat.Coprime a b ↔ ∀ p : ℕ, p.Prime → p ∣ a → ¬ p ∣ b := by
  constructor
  · intro h p hp hpa hpb
    have h1 : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
    have h2 : Nat.gcd a b = 1 := Nat.Coprime.gcd_eq_one h
    rw [h2] at h1
    exact hp.not_dvd_one h1
  · intro h
    exact Nat.coprime_of_dvd h

theorem int_gcd_add_sub_dvd_two_mul_gcd (a b : ℤ) : Int.gcd (a + b) (a - b) ∣ 2 * Int.gcd a b := by
  have ha : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ a + b := Int.gcd_dvd_left ..
  have hb : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ a - b := Int.gcd_dvd_right ..
  have h1 : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ 2 * a := by
    have := dvd_add ha hb
    have e : a + b + (a - b) = 2 * a := by ring
    rwa [e] at this
  have h2 : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ 2 * b := by
    have := dvd_sub ha hb
    have e : a + b - (a - b) = 2 * b := by ring
    rwa [e] at this
  have h3 : Int.gcd (a+b) (a-b) ∣ Int.gcd (2*a) (2*b) :=
    Int.dvd_gcd h1 h2
  rw [Int.gcd_mul_left] at h3
  simpa using h3

theorem four_dvd_sum_three_squares_imp (x y z : ℤ) (h : 4 ∣ x ^ 2 + y ^ 2 + z ^ 2) : 2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z := by
  have key : ∀ a : ℤ, (a % 2 = 0 ∧ a^2 % 4 = 0) ∨ (a % 2 = 1 ∧ a^2 % 4 = 1) := by
    intro a
    rcases Int.emod_two_eq_zero_or_one a with h0 | h1
    · left
      refine ⟨h0, ?_⟩
      obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h0
      have : a^2 = 4*(k*k) := by rw [hk]; ring
      rw [this]
      exact Int.mul_emod_right 4 (k*k)
    · right
      refine ⟨h1, ?_⟩
      have hk : a = 2*(a/2) + 1 := by omega
      have : a^2 = 4*((a/2)*(a/2) + a/2) + 1 := by
        conv_lhs => rw [hk]
        ring
      rw [this]
      generalize (a/2)*(a/2) + a/2 = m
      omega
  have hx := key x
  have hy := key y
  have hz := key z
  have h' : (x^2 + y^2 + z^2) % 4 = 0 := Int.emod_eq_zero_of_dvd h
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem not_sq_mul_self_succ (n : ℕ) (hn : 0 < n) : ¬ ∃ k : ℕ, k ^ 2 = n * (n + 1) := by
  rintro ⟨k, hk⟩
  have h1 : n < k := by
    by_contra h
    push_neg at h
    have := Nat.mul_le_mul h h
    nlinarith
  have h2 : k < n + 1 := by
    by_contra h
    push_neg at h
    have := Nat.mul_le_mul h h
    nlinarith
  omega

theorem prime_pow_modeq_pow_imp_modeq (p : ℕ) (hp : p.Prime) (a b : ℤ) (h : a ^ p ≡ b ^ p [ZMOD p]) : a ≡ b [ZMOD p] := by
  haveI := Fact.mk hp
  rw [← ZMod.intCast_eq_intCast_iff] at h ⊢
  push_cast at h
  rwa [ZMod.pow_card, ZMod.pow_card] at h

theorem mul_pow_pred_pred_modeq_one (p : ℕ) (hp : p.Prime) (a : ℤ) (h : ¬ (p : ℤ) ∣ a) : a * a ^ (p - 2) ≡ 1 [ZMOD p] := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpi : Irreducible (p : ℤ) := (Nat.prime_iff_prime_int.mp hp).irreducible
  have hcop : IsCoprime a (p : ℤ) := (hpi.coprime_iff_not_dvd.mpr h).symm
  have e : p - 1 = (p - 2) + 1 := by omega
  have h2 : a * a ^ (p - 2) = a ^ (p - 1) := by
    rw [e, pow_succ, mul_comm]
  rw [h2]
  exact Int.ModEq.pow_card_sub_one_eq_one hp hcop

theorem wilson_factorial_sub_two_modeq_one (p : ℕ) (hp : p.Prime) : (((p - 2).factorial : ℕ) : ℤ) ≡ 1 [ZMOD p] := by
  haveI := Fact.mk hp
  have h := ZMod.wilsons_lemma (p := p)
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  have e : q + 2 - 1 = q + 1 := by omega
  have e2 : q + 2 - 2 = q := by omega
  rw [e, Nat.factorial_succ] at h
  push_cast at h
  have h2 : ((q : ZMod (q+2)) + 1) = -1 := by
    have := ZMod.natCast_self (q+2)
    push_cast at this
    linear_combination this
  rw [e2, ← ZMod.intCast_eq_intCast_iff]
  push_cast
  linear_combination (-1) * h + ((q.factorial : ℕ) : ZMod (q+2)) * h2

theorem primeFactors_mul_of_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) : (p * q).primeFactors = {p, q} := by
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
  all_goals (ext x; simp)

theorem not_seven_dvd_two_pow_add_one (n : ℕ) : ¬ 7 ∣ 2 ^ n + 1 := by
  have h : ∀ n : ℕ, 2 ^ n % 7 = 1 ∨ 2 ^ n % 7 = 2 ∨ 2 ^ n % 7 = 4 := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      omega
  intro hd
  have := h n
  omega

theorem three_pow_six_mul_modeq_one_seven (n : ℕ) : 3 ^ (6 * n) ≡ 1 [MOD 7] := by
  have h : 3 ^ 6 ≡ 1 [MOD 7] := by
    unfold Nat.ModEq
    norm_num
  rw [pow_mul]
  have h2 := h.pow n
  rw [one_pow] at h2
  exact h2

theorem seven_pow_four_mul_succ_mod_ten (n : ℕ) : 7 ^ (4 * n + 1) % 10 = 7 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : 4 * (n+1) + 1 = (4*n+1) + 4 := by ring
    rw [h, pow_add, Nat.mul_mod, ih]
    norm_num

theorem sum_two_squares_mul_closed (m n : ℤ) (hm : ∃ a b : ℤ, a ^ 2 + b ^ 2 = m) (hn : ∃ c d : ℤ, c ^ 2 + d ^ 2 = n) : ∃ e f : ℤ, e ^ 2 + f ^ 2 = m * n := by
  obtain ⟨a, b, rfl⟩ := hm
  obtain ⟨c, d, rfl⟩ := hn
  exact ⟨a*c - b*d, a*d + b*c, by ring⟩

theorem odd_int_sq_mod_sixteen (n : ℤ) (h : Odd n) : n ^ 2 % 16 = 1 ∨ n ^ 2 % 16 = 9 := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self k
  have h2 : (2*k+1)^2 = 8*m+1 := by nlinarith [hm]
  rw [h2]
  omega

theorem int_pow_six_mod_nine_of_not_dvd_three (n : ℤ) (h : ¬ (3 : ℤ) ∣ n) : n ^ 6 % 9 = 1 := by
  have h3 : n % 3 ≠ 0 := fun h0 => h (Int.dvd_of_emod_eq_zero h0)
  have h9 : n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
  have key : n ^ 6 % 9 = (n % 9) ^ 6 % 9 := by
    have := (Int.mod_modEq n 9).symm.pow 6
    exact this
  rw [key]
  rcases h9 with h | h | h | h | h | h <;> rw [h] <;> norm_num

theorem odd_prime_mod_eight_cases (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
  have h2 : ¬ 2 ∣ p := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 2 hd with h1 | h1 <;> omega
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
    have h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases h with h|h|h|h|h <;> simp [h, pow_succ, Int.sub_emod, Int.mul_emod]
  have h7 : (7:ℤ) ∣ n^13 - n := by
    rw [Int.dvd_iff_emod_eq_zero]
    have h : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
    rcases h with h|h|h|h|h|h|h <;> simp [h, pow_succ, Int.sub_emod, Int.mul_emod]
  have h13 : (13:ℤ) ∣ n^13 - n := by
    rw [Int.dvd_iff_emod_eq_zero]
    have h : n % 13 = 0 ∨ n % 13 = 1 ∨ n % 13 = 2 ∨ n % 13 = 3 ∨ n % 13 = 4 ∨ n % 13 = 5 ∨ n % 13 = 6 ∨ n % 13 = 7 ∨ n % 13 = 8 ∨ n % 13 = 9 ∨ n % 13 = 10 ∨ n % 13 = 11 ∨ n % 13 = 12 := by omega
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h <;> simp [h, pow_succ, Int.sub_emod, Int.mul_emod]
  generalize n^13 - n = x at *
  omega

theorem totient_thirty_six : Nat.totient 36 = 12 := by
  first
  | decide
  | rfl
  | (have h : Nat.totient 36 = Nat.totient 4 * Nat.totient 9 := by
       have := Nat.totient_mul (m := 4) (n := 9) (by norm_num)
       simpa using this
     have h4 : Nat.totient 4 = 2 := by
       have := Nat.totient_prime_pow (p := 2) Nat.prime_two (n := 2) (by norm_num)
       simpa using this
     have h9 : Nat.totient 9 = 6 := by
       have := Nat.totient_prime_pow (p := 3) Nat.prime_three (n := 2) (by norm_num)
       simpa using this
     rw [h, h4, h9])

end NumberTheory
