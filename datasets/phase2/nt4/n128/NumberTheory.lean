import Mathlib

namespace NumberTheory

theorem sq_mod_four_zero_or_one (n : ℤ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rw [pow_two, Int.mul_emod]
  rcases h with h | h | h | h <;> simp [h]

theorem cube_mod_nine_cases (n : ℤ) : n ^ 3 % 9 = 0 ∨ n ^ 3 % 9 = 1 ∨ n ^ 3 % 9 = 8 := by
  have h : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 6 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
  have e : n ^ 3 % 9 = ((n % 9) * (n % 9) % 9 * (n % 9)) % 9 := by
    rw [pow_succ, pow_two, Int.mul_emod, Int.mul_emod n n]
  rw [e]
  rcases h with h|h|h|h|h|h|h|h|h <;> rw [h] <;> norm_num

theorem sum_two_squares_ne_four_mul_add_three (x y k : ℤ) : x ^ 2 + y ^ 2 ≠ 4 * k + 3 := by
  intro h
  obtain ⟨a, ha | ha⟩ := Int.even_or_odd' x <;>
  obtain ⟨b, hb | hb⟩ := Int.even_or_odd' y <;>
  subst ha hb
  · have h1 : 4 * (a^2 + b^2 - k) = 3 := by linarith
    generalize a^2 + b^2 - k = t at h1
    omega
  · have h1 : 4 * (a^2 + b^2 + b - k) = 2 := by nlinarith
    generalize a^2 + b^2 + b - k = t at h1
    omega
  · have h1 : 4 * (a^2 + a + b^2 - k) = 2 := by nlinarith
    generalize a^2 + a + b^2 - k = t at h1
    omega
  · have h1 : 4 * (a^2 + a + b^2 + b - k) = 1 := by nlinarith
    generalize a^2 + a + b^2 + b - k = t at h1
    omega

theorem prime_mod_six_of_gt_three (p : ℕ) (hp : Nat.Prime p) (h : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    omega
  have h3 : ¬ 3 ∣ p := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    omega
  omega

theorem prime_sq_mod_24_of_gt_three (p : ℕ) (hp : Nat.Prime p) (h : 3 < p) : p ^ 2 % 24 = 1 := by
  have h2 : p % 2 = 1 := by
    by_contra hc
    have hd : 2 ∣ p := by omega
    rcases (Nat.Prime.eq_one_or_self_of_dvd hp 2 hd) with h' | h' <;> omega
  have h3 : p % 3 ≠ 0 := by
    intro hc
    have hd : 3 ∣ p := by omega
    rcases (Nat.Prime.eq_one_or_self_of_dvd hp 3 hd) with h' | h' <;> omega
  have key : p^2 % 24 = (p%24)^2 % 24 := Nat.pow_mod p 2 24
  have hr : p % 24 < 24 := Nat.mod_lt _ (by norm_num)
  have a : (p%24) % 2 = 1 := by omega
  have b : (p%24) % 3 ≠ 0 := by omega
  rw [key]
  clear key h2 h3
  generalize p % 24 = r at *
  interval_cases r <;> first | omega | simp_all

theorem coprime_add_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a + b) (a * b) := by
  have h1 : Nat.Coprime (a + b) b := by
    first
    | exact Nat.coprime_add_self_left.mpr h
    | simpa using h
  have h2 : Nat.Coprime (a + b) a := by
    have : Nat.Coprime (b + a) a := by
      first
      | exact Nat.coprime_add_self_left.mpr h.symm
      | simpa using h.symm
    rwa [add_comm] at this
  exact Nat.Coprime.mul_right h2 h1

theorem gcd_add_mul_right_eq (a b k : ℕ) : Nat.gcd (a + k * b) b = Nat.gcd a b := by
  calc Nat.gcd (a + k*b) b = Nat.gcd b (a + k*b) := Nat.gcd_comm _ _
    _ = Nat.gcd ((a + k*b) % b) b := Nat.gcd_rec _ _
    _ = Nat.gcd (a % b) b := by rw [Nat.add_mul_mod_self_right]
    _ = Nat.gcd b a := (Nat.gcd_rec _ _).symm
    _ = Nat.gcd a b := Nat.gcd_comm _ _

theorem int_gcd_add_self_right (a b : ℤ) : Int.gcd a (a + b) = Int.gcd a b := by
  first
  | exact Int.gcd_self_add_right a b
  | (apply Nat.dvd_antisymm
     · rw [← Int.natCast_dvd_natCast]
       have h1 : ((Int.gcd a (a + b) : ℕ) : ℤ) ∣ a := Int.gcd_dvd_left ..
       have h2 : ((Int.gcd a (a + b) : ℕ) : ℤ) ∣ a + b := Int.gcd_dvd_right ..
       have h3 : ((Int.gcd a (a + b) : ℕ) : ℤ) ∣ b := by
         have := dvd_sub h2 h1
         simpa using this
       exact Int.dvd_gcd h1 h3
     · rw [← Int.natCast_dvd_natCast]
       have h1 : ((Int.gcd a b : ℕ) : ℤ) ∣ a := Int.gcd_dvd_left ..
       have h2 : ((Int.gcd a b : ℕ) : ℤ) ∣ b := Int.gcd_dvd_right ..
       exact Int.dvd_gcd h1 (dvd_add h1 h2))

theorem int_gcd_eq_of_modeq (a b : ℤ) (n : ℕ) (h : Int.ModEq (n : ℤ) a b) : Int.gcd a n = Int.gcd b n := by
  have key : ∀ x y : ℤ, (n:ℤ) ∣ y - x → Int.gcd x n ∣ Int.gcd y n := by
    intro x y hd
    have h1 : ((Int.gcd x n : ℕ):ℤ) ∣ x := by
      first | exact Int.gcd_dvd_left | exact Int.gcd_dvd_left _ _
    have h2 : ((Int.gcd x n : ℕ):ℤ) ∣ (n:ℤ) := by
      first | exact Int.gcd_dvd_right | exact Int.gcd_dvd_right _ _
    have h3 : ((Int.gcd x n : ℕ):ℤ) ∣ y := by
      have := dvd_add h1 (dvd_trans h2 hd)
      simpa using this
    have h4 : ((Int.gcd x n : ℕ):ℤ) ∣ ((Int.gcd y n : ℕ):ℤ) := by
      first | exact Int.dvd_gcd h3 h2 | exact Int.dvd_coe_gcd h3 h2
    exact Int.natCast_dvd_natCast.mp h4
  apply Nat.dvd_antisymm
  · exact key a b (Int.modEq_iff_dvd.mp h)
  · exact key b a (Int.modEq_iff_dvd.mp h.symm)

theorem int_bezout_exists (a b : ℤ) : ∃ x y : ℤ, (Int.gcd a b : ℤ) = a * x + b * y := by
  exact ⟨Int.gcdA a b, Int.gcdB a b, Int.gcd_eq_gcd_ab a b⟩

theorem gcd_two_pow_sub_one (a b : ℕ) : Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ (Nat.gcd a b) - 1 := by
  have key : ∀ m x t : ℕ, Nat.gcd m (x + m * t) = Nat.gcd m x := by
    intro m x t
    apply Nat.dvd_antisymm
    · have h1 : Nat.gcd m (x + m * t) ∣ m := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd m (x + m * t) ∣ x + m * t := Nat.gcd_dvd_right _ _
      have h3 : Nat.gcd m (x + m * t) ∣ m * t := Dvd.dvd.mul_right h1 t
      have h2' : Nat.gcd m (x + m * t) ∣ m * t + x := by
        rw [Nat.add_comm (m * t) x]
        exact h2
      have h4 : Nat.gcd m (x + m * t) ∣ x := (Nat.dvd_add_right h3).mp h2'
      exact Nat.dvd_gcd h1 h4
    · have h1 : Nat.gcd m x ∣ m := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd m x ∣ x := Nat.gcd_dvd_right _ _
      exact Nat.dvd_gcd h1 (dvd_add h2 (Dvd.dvd.mul_right h1 t))
  have aux : ∀ c q : ℕ, ∃ k, (c + 1) ^ q = c * k + 1 := by
    intro c q
    induction q with
    | zero => exact ⟨0, by simp⟩
    | succ q ihq =>
      obtain ⟨k, hk⟩ := ihq
      exact ⟨k * (c + 1) + 1, by rw [pow_succ, hk]; ring⟩
  induction a, b using Nat.gcd.induction with
  | H0 n => simp
  | H1 m n hm ih =>
    rw [Nat.gcd_rec m n, ← ih, Nat.gcd_comm (2 ^ (n % m) - 1)]
    have hc : 2 ^ m - 1 + 1 = 2 ^ m := Nat.sub_add_cancel (Nat.one_le_two_pow)
    obtain ⟨k, hk⟩ := aux (2 ^ m - 1) (n / m)
    rw [hc] at hk
    have h2 : 2 ^ n = 2 ^ (n % m) * (2 ^ m) ^ (n / m) := by
      conv_lhs => rw [← Nat.mod_add_div n m]
      rw [pow_add, pow_mul]
    have hY : 1 ≤ 2 ^ (n % m) := Nat.one_le_two_pow
    have hb : 2 ^ n - 1 = (2 ^ (n % m) - 1) + (2 ^ m - 1) * (2 ^ (n % m) * k) := by
      rw [h2, hk]
      generalize 2 ^ m - 1 = c
      generalize 2 ^ (n % m) = Y at hY ⊢
      have e : Y * (c * k + 1) = Y * (c * k) + Y := by ring
      have e2 : c * (Y * k) = Y * (c * k) := by ring
      rw [e, e2]
      generalize Y * (c * k) = Z
      omega
    rw [hb, key]

theorem card_divisors_of_prime (p : ℕ) (hp : Nat.Prime p) : (Nat.divisors p).card = 2 := by
  rw [Nat.Prime.divisors hp]
  exact Finset.card_pair hp.one_lt.ne

theorem wilson_int_modeq (p : ℕ) (hp : Nat.Prime p) : Int.ModEq (p : ℤ) (Nat.factorial (p - 1) : ℤ) (-1) := by
  haveI := Fact.mk hp
  apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
  have h := ZMod.wilsons_lemma (p := p)
  simpa using h

theorem three_dvd_iff_three_dvd_digit_sum (n : ℕ) : 3 ∣ n ↔ 3 ∣ (Nat.digits 10 n).sum := by
  first
    | exact Nat.three_dvd_iff n
    | exact (Nat.ModEq.dvd_iff (Nat.modEq_three_digits_sum n) (dvd_refl 3))

theorem gcd_dvd_lcm (a b : ℕ) : Nat.gcd a b ∣ Nat.lcm a b := by
  exact dvd_trans (Nat.gcd_dvd_left a b) (Nat.dvd_lcm_left a b)

theorem dvd_pow_totient_sub_one (a n : ℕ) (h : Nat.Coprime a n) : n ∣ a ^ Nat.totient n - 1 := by
  have h1 : a ^ Nat.totient n ≡ 1 [MOD n] := Nat.ModEq.pow_totient h
  by_cases h0 : a ^ Nat.totient n = 0
  · rw [h0]
    simp
  · have hpos : 1 ≤ a ^ Nat.totient n := Nat.one_le_iff_ne_zero.mpr h0
    exact (Nat.modEq_iff_dvd' hpos).mp h1.symm

theorem prime_not_dvd_both_consecutive (p n : ℕ) (hp : Nat.Prime p) : ¬ (p ∣ n ∧ p ∣ n + 1) := by
  rintro ⟨h1, h2⟩
  have h3 : p ∣ 1 := (Nat.dvd_add_right h1).mp h2
  exact hp.not_dvd_one h3

theorem distinct_primes_coprime (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Nat.Coprime p q := by
  exact (Nat.coprime_primes hp hq).mpr h

theorem sum_three_cubes_mod_nine (x y z : ℤ) : (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 4 ∧ (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 5 := by
  have h : ∀ a : ℤ, a^3 % 9 = 0 ∨ a^3 % 9 = 1 ∨ a^3 % 9 = 8 := by
    intro a
    have : a % 9 = 0 ∨ a % 9 = 1 ∨ a % 9 = 2 ∨ a % 9 = 3 ∨ a % 9 = 4 ∨ a % 9 = 5 ∨ a % 9 = 6 ∨ a % 9 = 7 ∨ a % 9 = 8 := by omega
    rcases this with h|h|h|h|h|h|h|h|h <;> simp [pow_succ, Int.mul_emod, h]
  have hx := h x
  have hy := h y
  have hz := h z
  generalize x^3 = a at *
  generalize y^3 = b at *
  generalize z^3 = c at *
  omega

theorem three_dvd_pythagorean_leg_product (x y z : ℤ) (h : x ^ 2 + y ^ 2 = z ^ 2) : 3 ∣ x * y := by
  have h1 : (x*x + y*y) % 3 = (z*z) % 3 := by
    have : x*x + y*y = z*z := by nlinarith [h]
    rw [this]
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  have hz : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
  rw [Int.dvd_iff_emod_eq_zero]
  rw [Int.add_emod, Int.mul_emod x x, Int.mul_emod y y, Int.mul_emod z z] at h1
  rw [Int.mul_emod]
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rcases hz with hz | hz | hz <;>
    simp [hx, hy, hz] at h1 ⊢

theorem not_three_dvd_sq_add_one (n : ℤ) : ¬ ((3 : ℤ) ∣ n ^ 2 + 1) := by
  intro h
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (n^2+1) 3).mpr h
  push_cast at h2
  generalize (n : ZMod 3) = x at h2
  revert x
  decide

theorem three_dvd_two_pow_add_one_of_odd (n : ℕ) (h : Odd n) : 3 ∣ 2 ^ n + 1 := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h2 : 2^(2*(k+1)+1) = 4 * 2^(2*k+1) := by ring
    rw [h2]
    generalize 2^(2*k+1) = x at ih ⊢
    omega

theorem gcd_self_add_two_dvd_two (n : ℕ) : Nat.gcd n (n + 2) ∣ 2 := by
  exact (Nat.dvd_add_right (Nat.gcd_dvd_left n (n+2))).mp (Nat.gcd_dvd_right n (n+2))

theorem coprime_self_sq_add_one (n : ℕ) : Nat.Coprime n (n ^ 2 + 1) := by
  have h1 : Nat.gcd n (n^2+1) ∣ n := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd n (n^2+1) ∣ n^2+1 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd n (n^2+1) ∣ n^2 := Dvd.dvd.pow h1 (by norm_num)
  have h4 : Nat.gcd n (n^2+1) ∣ 1 := (Nat.dvd_add_right h3).mp h2
  exact Nat.dvd_one.mp h4

theorem coprime_factorial_add_one_of_le (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) : Nat.Coprime (Nat.factorial n + 1) k := by
  have h : k ∣ Nat.factorial n := Nat.dvd_factorial hk hkn
  have h1 : Nat.gcd (Nat.factorial n + 1) k ∣ Nat.factorial n + 1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (Nat.factorial n + 1) k ∣ Nat.factorial n :=
    dvd_trans (Nat.gcd_dvd_right _ _) h
  have h3 : Nat.gcd (Nat.factorial n + 1) k ∣ 1 := (Nat.dvd_add_right h2).mp h1
  exact Nat.dvd_one.mp h3

theorem linear_congruence_solvable_of_gcd_dvd (a b : ℤ) (n : ℕ) (h : (Int.gcd a (n : ℤ) : ℤ) ∣ b) : ∃ x : ℤ, Int.ModEq (n : ℤ) (a * x) b := by
  obtain ⟨k, hk⟩ := h
  refine ⟨Int.gcdA a n * k, ?_⟩
  rw [Int.modEq_iff_dvd]
  refine ⟨Int.gcdB a n * k, ?_⟩
  have h2 := Int.gcd_eq_gcd_ab a (n : ℤ)
  linear_combination hk + k * h2

theorem card_divisors_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : (Nat.divisors (p * q)).card = 4 := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 h
  have hm := (ArithmeticFunction.isMultiplicative_sigma (k := 0)).map_mul_of_coprime hcop
  rw [ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply] at hm
  rw [hm, Nat.Prime.divisors hp, Nat.Prime.divisors hq,
    Finset.card_pair hp.one_lt.ne, Finset.card_pair hq.one_lt.ne]
  norm_num

theorem card_divisors_prime_pow (p k : ℕ) (hp : Nat.Prime p) : (Nat.divisors (p ^ k)).card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

theorem sum_divisors_prime (p : ℕ) (hp : Nat.Prime p) : ∑ d ∈ Nat.divisors p, d = p + 1 := by
  rw [Nat.Prime.divisors hp, Finset.sum_pair hp.one_lt.ne]
  exact add_comm _ _

theorem divisors_prime_sq (p : ℕ) (hp : Nat.Prime p) : Nat.divisors (p ^ 2) = {1, p, p ^ 2} := by
  ext d
  rw [Nat.mem_divisors]
  constructor
  · rintro ⟨h, _⟩
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).1 h
    interval_cases i <;> simp
  · intro h
    refine ⟨?_, pow_ne_zero 2 hp.ne_zero⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · rw [h]; exact one_dvd _
    · rw [h]; exact dvd_pow_self p two_ne_zero
    · rw [h]

theorem card_divisors_thirty_six : (Nat.divisors 36).card = 9 := by
  first
    | rfl
    | decide
    | simp [Nat.divisors]

theorem totient_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Nat.totient (p * q) = (p - 1) * (q - 1) := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr h), Nat.totient_prime hp, Nat.totient_prime hq]

theorem totient_two_mul_of_odd (n : ℕ) (h : Odd n) : Nat.totient (2 * n) = Nat.totient n := by
  have hc : Nat.Coprime 2 n := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro hd
    obtain ⟨k, hk⟩ := h
    omega
  rw [Nat.totient_mul hc, Nat.totient_two, one_mul]

theorem prime_triple_p_add_two_add_four_eq_three (p : ℕ) (h1 : Nat.Prime p) (h2 : Nat.Prime (p + 2)) (h3 : Nat.Prime (p + 4)) : p = 3 := by
  have h : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h with h | h | h
  · have h3' : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h1).mp h3'
    omega
  · have h3' : 3 ∣ p + 2 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h2).mp h3'
    have hp : p = 1 := by omega
    rw [hp] at h1
    exact absurd h1 Nat.not_prime_one
  · have h3' : 3 ∣ p + 4 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h3).mp h3'
    omega

theorem not_prime_pow_four_add_four (n : ℕ) (h : 2 ≤ n) : ¬ Nat.Prime (n ^ 4 + 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have key : (m + 2) ^ 4 + 4 = ((m + 2) ^ 2 + 2 * (m + 2) + 2) * (m ^ 2 + 2 * m + 2) := by
    ring
  rw [key]
  intro hp
  rcases (Nat.prime_mul_iff).1 hp with ⟨_, h⟩ | ⟨_, h⟩
  · nlinarith [sq_nonneg m]
  · nlinarith [sq_nonneg m]

theorem prime_sq_sub_sq_imp_succ (a b : ℕ) (h : b < a) (hp : Nat.Prime (a ^ 2 - b ^ 2)) : a = b + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = b + k + 1 := ⟨a - b - 1, by omega⟩
  have e : (b + k + 1) ^ 2 - b ^ 2 = (k + 1) * (2 * b + k + 1) := by
    have h2 : (b + k + 1) ^ 2 = b ^ 2 + (k + 1) * (2 * b + k + 1) := by ring
    rw [h2]
    exact Nat.add_sub_cancel_left _ _
  rw [e] at hp
  rcases Nat.prime_mul_iff.mp hp with ⟨_, h1⟩ | ⟨_, h1⟩
  · omega
  · omega

theorem prime_dvd_sq_sub_sq_int (p : ℕ) (a b : ℤ) (hp : Nat.Prime p) (h : (p : ℤ) ∣ a ^ 2 - b ^ 2) : (p : ℤ) ∣ a - b ∨ (p : ℤ) ∣ a + b := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h2 : (p : ℤ) ∣ (a - b) * (a + b) := by
    have : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
    rw [this]; exact h
  exact hp'.dvd_or_dvd h2

theorem exists_prime_gt_le_factorial_add_one (n : ℕ) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ Nat.factorial n + 1 := by
  have hne : n.factorial + 1 ≠ 1 := by
    have := Nat.factorial_pos n
    omega
  have hp : Nat.Prime (Nat.minFac (n.factorial + 1)) := Nat.minFac_prime hne
  refine ⟨Nat.minFac (n.factorial + 1), hp, ?_, ?_⟩
  · by_contra hlt
    push_neg at hlt
    have h1 : Nat.minFac (n.factorial + 1) ∣ n.factorial :=
      Nat.dvd_factorial hp.pos hlt
    have h2 : Nat.minFac (n.factorial + 1) ∣ n.factorial + 1 := Nat.minFac_dvd _
    have h3 : Nat.minFac (n.factorial + 1) ∣ 1 := (Nat.dvd_add_right h1).mp h2
    exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
  · exact Nat.le_of_dvd (Nat.succ_pos _) (Nat.minFac_dvd _)

theorem three_dvd_cube_add_two_mul (n : ℕ) : 3 ∣ n ^ 3 + 2 * n := by
  apply Nat.dvd_of_mod_eq_zero
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;>
    simp [Nat.add_mod, Nat.pow_mod, Nat.mul_mod, h]

theorem eight_dvd_odd_sq_sub_one (n : ℤ) (h : Odd n) : 8 ∣ n ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := h
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · exact ⟨2*m^2 + m, by ring⟩
  · exact ⟨2*m^2 + 3*m + 1, by ring⟩

theorem sq_mod_five_cases (n : ℤ) : n ^ 2 % 5 = 0 ∨ n ^ 2 % 5 = 1 ∨ n ^ 2 % 5 = 4 := by
  have h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  have h2 : n ^ 2 % 5 = ((n % 5) * (n % 5)) % 5 := by
    rw [pow_two, Int.mul_emod]
  rcases h with h | h | h | h | h <;> rw [h2, h] <;> norm_num

theorem int_gcd_sub_self_left (a b : ℤ) : Int.gcd (a - b) b = Int.gcd a b := by
  have h1 : Int.gcd (a-b) b ∣ Int.gcd a b := by
    apply Int.dvd_gcd
    · have h2 : (Int.gcd (a-b) b : ℤ) ∣ a - b := Int.gcd_dvd_left ..
      have h3 : (Int.gcd (a-b) b : ℤ) ∣ b := Int.gcd_dvd_right ..
      have := dvd_add h2 h3
      rwa [sub_add_cancel] at this
    · exact Int.gcd_dvd_right ..
  have h2 : Int.gcd a b ∣ Int.gcd (a-b) b := by
    apply Int.dvd_gcd
    · have h2 : (Int.gcd a b : ℤ) ∣ a := Int.gcd_dvd_left ..
      have h3 : (Int.gcd a b : ℤ) ∣ b := Int.gcd_dvd_right ..
      exact dvd_sub h2 h3
    · exact Int.gcd_dvd_right ..
  exact Nat.dvd_antisymm h1 h2

theorem int_gcd_add_sub_dvd_two (a b : ℤ) (h : Int.gcd a b = 1) : Int.gcd (a + b) (a - b) ∣ 2 := by
  have h1 : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ a + b := Int.gcd_dvd_left ..
  have h2 : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ a - b := Int.gcd_dvd_right ..
  have h3 : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ 2 * a := by
    have e : (2:ℤ) * a = (a + b) + (a - b) := by ring
    rw [e]
    exact dvd_add h1 h2
  have h4 : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ 2 * b := by
    have e : (2:ℤ) * b = (a + b) - (a - b) := by ring
    rw [e]
    exact dvd_sub h1 h2
  have hb := Int.gcd_eq_gcd_ab a b
  rw [h] at hb
  push_cast at hb
  have e2 : (2:ℤ) = (2 * a) * Int.gcdA a b + (2 * b) * Int.gcdB a b := by
    linear_combination 2 * hb
  have key : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ (2 * a) * Int.gcdA a b + (2 * b) * Int.gcdB a b :=
    dvd_add (dvd_mul_of_dvd_left h3 _) (dvd_mul_of_dvd_left h4 _)
  rw [← e2] at key
  exact_mod_cast key

theorem twin_prime_six_dvd_succ (p : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime (p + 2)) (h : 3 < p) : 6 ∣ p + 1 := by
  have h2 : p % 2 ≠ 0 := fun hd => by
    have hd' : 2 ∣ p := Nat.dvd_of_mod_eq_zero hd
    rcases (Nat.Prime.eq_one_or_self_of_dvd hp 2 hd') with h' | h' <;> omega
  have h3 : p % 3 ≠ 0 := fun hd => by
    have hd' : 3 ∣ p := Nat.dvd_of_mod_eq_zero hd
    rcases (Nat.Prime.eq_one_or_self_of_dvd hp 3 hd') with h' | h' <;> omega
  have h4 : (p + 2) % 3 ≠ 0 := fun hd => by
    have hd' : 3 ∣ p + 2 := Nat.dvd_of_mod_eq_zero hd
    rcases (Nat.Prime.eq_one_or_self_of_dvd hq 3 hd') with h' | h' <;> omega
  have h5 : p % 2 = 1 := by omega
  have h6 : p % 3 = 2 := by omega
  have h7 : (p + 1) % 6 = 0 := by omega
  exact Nat.dvd_of_mod_eq_zero h7

theorem prime_dvd_sq_add_one_mod_four_ne_three (p n : ℕ) (hp : Nat.Prime p) (h : p ∣ n ^ 2 + 1) : p % 4 ≠ 3 := by
  haveI := Fact.mk hp
  rw [← ZMod.exists_sq_eq_neg_one_iff]
  refine ⟨(n : ZMod p), ?_⟩
  have h2 : ((n ^ 2 + 1 : ℕ) : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p _).mpr h
  push_cast at h2
  linear_combination (-1 : ZMod p) * h2

theorem exists_twelve_eighteen_combination_eq_six : ∃ x y : ℤ, 12 * x + 18 * y = 6 := by
  exact ⟨-1, 1, by norm_num⟩

theorem twenty_four_dvd_sq_sub_one_of_coprime_six (n : ℤ) (h2 : ¬ (2 : ℤ) ∣ n) (h3 : ¬ (3 : ℤ) ∣ n) : (24 : ℤ) ∣ n ^ 2 - 1 := by
  have h2' : n % 2 ≠ 0 := by omega
  have h3' : n % 3 ≠ 0 := by omega
  have h : n % 24 = 0 ∨ n % 24 = 1 ∨ n % 24 = 2 ∨ n % 24 = 3 ∨ n % 24 = 4 ∨ n % 24 = 5 ∨ n % 24 = 6 ∨ n % 24 = 7 ∨ n % 24 = 8 ∨ n % 24 = 9 ∨ n % 24 = 10 ∨ n % 24 = 11 ∨ n % 24 = 12 ∨ n % 24 = 13 ∨ n % 24 = 14 ∨ n % 24 = 15 ∨ n % 24 = 16 ∨ n % 24 = 17 ∨ n % 24 = 18 ∨ n % 24 = 19 ∨ n % 24 = 20 ∨ n % 24 = 21 ∨ n % 24 = 22 ∨ n % 24 = 23 := by omega
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
  first
  | omega
  | (apply Int.dvd_of_emod_eq_zero
     rw [Int.sub_emod, pow_two, Int.mul_emod, h]
     norm_num)

theorem add_pow_prime_int_modeq (p : ℕ) (a b : ℤ) (hp : Nat.Prime p) : Int.ModEq (p : ℤ) ((a + b) ^ p) (a ^ p + b ^ p) := by
  have := Fact.mk hp
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  exact add_pow_char (a : ZMod p) (b : ZMod p) p

theorem dvd_sum_range_of_odd (n : ℕ) (h : Odd n) : n ∣ ∑ i ∈ Finset.range n, i := by
  obtain ⟨k, rfl⟩ := h
  have h1 := Finset.sum_range_id_mul_two (2*k+1)
  have e : 2*k+1-1 = 2*k := by omega
  rw [e] at h1
  have h2 : (∑ i ∈ Finset.range (2*k+1), i) = (2*k+1)*k := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by norm_num)
    rw [h1]; ring
  rw [h2]
  exact Dvd.intro k rfl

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

theorem prime_seven_nine_one_nine : Nat.Prime 7919 := by
  norm_num

theorem primeFactors_mul_of_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) : Nat.primeFactors (p * q) = {p, q} := by
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
  first | rfl | simp [Finset.insert_eq] | simp

theorem card_primeFactors_prime_pow (p k : ℕ) (hp : Nat.Prime p) (hk : k ≠ 0) : (Nat.primeFactors (p ^ k)).card = 1 := by
  first
    | rw [Nat.primeFactors_prime_pow hk hp]; simp
    | rw [Nat.primeFactors_pow _ hk, hp.primeFactors]; simp

theorem squarefree_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Squarefree (p * q) := by
  have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr h
  first
    | exact Nat.squarefree_mul_iff.mpr ⟨hc, hp.squarefree, hq.squarefree⟩
    | exact (Nat.squarefree_mul hc).mpr ⟨hp.squarefree, hq.squarefree⟩

theorem coprime_sq_add_sq_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a ^ 2 + b ^ 2) (a * b) := by
  have hc : Nat.Coprime (a^2) (b^2) := Nat.Coprime.pow 2 2 h
  have h1 : Nat.Coprime (a^2+b^2) a := by
    have d1 : Nat.gcd (a^2+b^2) a ∣ a^2 :=
      Dvd.dvd.pow (Nat.gcd_dvd_right _ _) (by norm_num)
    have d2 : Nat.gcd (a^2+b^2) a ∣ a^2+b^2 := Nat.gcd_dvd_left _ _
    have d3 : Nat.gcd (a^2+b^2) a ∣ b^2 := (Nat.dvd_add_right d1).mp d2
    have := Nat.dvd_gcd d1 d3
    rw [hc.gcd_eq_one] at this
    exact Nat.dvd_one.mp this
  have h2 : Nat.Coprime (a^2+b^2) b := by
    have d1 : Nat.gcd (a^2+b^2) b ∣ b^2 :=
      Dvd.dvd.pow (Nat.gcd_dvd_right _ _) (by norm_num)
    have d2 : Nat.gcd (a^2+b^2) b ∣ a^2+b^2 := Nat.gcd_dvd_left _ _
    have d3 : Nat.gcd (a^2+b^2) b ∣ a^2 := (Nat.dvd_add_left d1).mp d2
    have := Nat.dvd_gcd d3 d1
    rw [hc.gcd_eq_one] at this
    exact Nat.dvd_one.mp this
  exact Nat.Coprime.mul_right h1 h2

theorem prime_dvd_two_pow_sub_two (p : ℕ) (hp : Nat.Prime p) : p ∣ 2 ^ p - 2 := by
  haveI := Fact.mk hp
  have h2 : 2 ≤ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp.pos
  have h : (2 : ZMod p) ^ p = 2 := ZMod.pow_card (2 : ZMod p)
  have this : ((2 ^ p - 2 : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_sub h2]
    push_cast
    rw [h]
    ring
  first
    | exact (ZMod.natCast_eq_zero_iff _ _).mp this
    | exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp this
    | exact (ZMod.natCast_self_eq_zero).mp this

theorem odd_prime_dvd_two_pow_pred_sub_one (p : ℕ) (hp : Nat.Prime p) (h2 : p ≠ 2) : p ∣ 2 ^ (p - 1) - 1 := by
  haveI := Fact.mk hp
  have h0 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2:ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  have h1 := ZMod.pow_card_sub_one_eq_one h0
  rw [← ZMod.natCast_eq_zero_iff]
  have hle : 1 ≤ 2 ^ (p-1) := Nat.one_le_two_pow
  rw [Nat.cast_sub hle]
  push_cast
  rw [h1]; simp

theorem nat_modeq_pow_self_of_prime (p a : ℕ) (hp : Nat.Prime p) : Nat.ModEq p (a ^ p) a := by
  haveI := Fact.mk hp
  first
    | exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [Nat.cast_pow]; exact ZMod.pow_card _)
    | exact (ZMod.eq_iff_modEq_nat _).mp (by rw [Nat.cast_pow]; exact ZMod.pow_card _)

theorem exists_four_seven_representation (n : ℕ) (h : 18 ≤ n) : ∃ a b : ℕ, n = 4 * a + 7 * b := by
  have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h4 with h0 | h1 | h2 | h3
  · exact ⟨n / 4, 0, by omega⟩
  · exact ⟨(n - 21) / 4, 3, by omega⟩
  · exact ⟨(n - 14) / 4, 2, by omega⟩
  · exact ⟨(n - 7) / 4, 1, by omega⟩

theorem cube_mod_seven_cases (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  have h : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  have e : n ^ 3 = n * n * n := by ring
  rw [e]
  rcases h with h | h | h | h | h | h | h <;>
  · rw [Int.mul_emod, Int.mul_emod n n, h]
    norm_num

theorem fourth_power_mod_five_of_not_dvd (n : ℤ) (h : ¬ (5 : ℤ) ∣ n) : n ^ 4 % 5 = 1 := by
  have h5 : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h5 with hr | hr | hr | hr <;>
    simp [pow_succ, Int.mul_emod, hr]

theorem not_five_dvd_sq_add_self_add_one (n : ℤ) : ¬ ((5 : ℤ) ∣ n ^ 2 + n + 1) := by
  intro h
  have h1 : (n ^ 2 + n + 1) % 5 = 0 := Int.emod_eq_zero_of_dvd h
  have h2 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h2 with h3 | h3 | h3 | h3 | h3 <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, h3] at h1

theorem nat_gcd_fib_eq_fib_gcd (m n : ℕ) : Nat.gcd (Nat.fib m) (Nat.fib n) = Nat.fib (Nat.gcd m n) := by
  exact (Nat.fib_gcd m n).symm

theorem sum_divisors_twelve : ∑ d ∈ Nat.divisors 12, d = 28 := by
  first
  | decide
  | rfl
  | simp [Nat.divisors, Finset.sum_filter, Finset.sum_Ico_succ_top]

theorem totient_thirty_six : Nat.totient 36 = 12 := by
  first
    | decide
    | rfl
    | (have h : Nat.totient 36 = Nat.totient 4 * Nat.totient 9 := by
         rw [← Nat.totient_mul (by norm_num)]
       rw [h]
       decide)

theorem primeFactors_sixty : Nat.primeFactors 60 = {2, 3, 5} := by
  have h : (60:ℕ) = 2^2*3*5 := by norm_num
  rw [h, Nat.primeFactors_mul (a := 2^2*3) (b := 5) (by norm_num) (by norm_num),
    Nat.primeFactors_mul (a := 2^2) (b := 3) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (by norm_num : (2:ℕ) ≠ 0) Nat.prime_two,
    Nat.prime_three.primeFactors, Nat.prime_five.primeFactors]
  decide

theorem zmod_thirteen_exists_sq_eq_neg_one : ∃ x : ZMod 13, x ^ 2 = -1 := by
  exact ⟨5, by decide⟩

theorem zmod_seven_no_sq_eq_neg_one : ¬ ∃ x : ZMod 7, x ^ 2 = -1 := by
  have h : ∀ x : ZMod 7, x ^ 2 ≠ -1 := by decide
  rintro ⟨x, hx⟩
  exact h x hx

theorem orderOf_two_zmod_eleven : orderOf (2 : ZMod 11) = 10 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> first | decide | simp | norm_num

theorem three_pow_hundred_mod_seven : (3 : ℕ) ^ 100 % 7 = 4 := by
  norm_num

theorem nat_modeq_nine_digits_sum (n : ℕ) : Nat.ModEq 9 n (Nat.digits 10 n).sum := by
  first
  | exact Nat.modEq_nine_digits_sum n
  | exact Nat.modEq_digits_sum 9 10 (by decide) n

theorem nat_gcd_two_pow_two_pow (a b : ℕ) : Nat.gcd (2 ^ a) (2 ^ b) = 2 ^ (min a b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]; exact Nat.gcd_eq_left (pow_dvd_pow 2 h)
  · rw [min_eq_right h]; exact Nat.gcd_eq_right (pow_dvd_pow 2 h)

theorem not_prime_eight_mul_add_one_of_prime_eight_mul_sub_one (p : ℕ) (hp : Nat.Prime p) (h : Nat.Prime (8 * p - 1)) : ¬ Nat.Prime (8 * p + 1) := by
  have h2 := hp.two_le
  by_contra hq
  have : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases this with h0|h1|h2'
  · have h3 : 3 ∣ p := by omega
    have : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3).symm
    subst this
    norm_num at hq
  · have h3 : 3 ∣ 8*p+1 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3
    omega
  · have h3 : 3 ∣ 8*p-1 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h).mp h3
    omega

theorem not_prime_cube_add_one (n : ℕ) (h : 2 ≤ n) : ¬ Nat.Prime (n ^ 3 + 1) := by
  intro hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hd : (m + 1) + 1 ∣ (m + 1) ^ 3 + 1 := ⟨m ^ 2 + m + 1, by ring⟩
  rcases (Nat.Prime.eq_one_or_self_of_dvd hp _ hd) with h1 | h1
  · omega
  · have hm : 1 ≤ m := by omega
    nlinarith [sq_nonneg m, Nat.mul_le_mul hm hm, pow_pos (by omega : 0 < m) 3]

theorem irrational_sqrt_of_prime (p : ℕ) (hp : Nat.Prime p) : Irrational (Real.sqrt (p : ℝ)) := by
  first
  | exact hp.irrational_sqrt
  | exact (irrational_sqrt_natCast_iff.mpr (by
      rintro ⟨r, hr⟩
      have hd : r ∣ p := ⟨r, hr⟩
      rcases (Nat.dvd_prime hp).mp hd with h | h
      · subst h
        simp at hr
        exact hp.one_lt.ne' hr
      · subst h
        have h2 := hp.two_le
        nlinarith))

theorem not_exists_three_five_representation_seven : ¬ ∃ a b : ℕ, 7 = 3 * a + 5 * b := by
  rintro ⟨a, b, h⟩
  omega

theorem exists_four_five_representation (n : ℕ) (h : 12 ≤ n) : ∃ a b : ℕ, n = 4 * a + 5 * b := by
  have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h4 with h0 | h1 | h2 | h3
  · exact ⟨n / 4, 0, by omega⟩
  · exact ⟨n / 4 - 1, 1, by omega⟩
  · exact ⟨n / 4 - 2, 2, by omega⟩
  · exact ⟨n / 4 - 3, 3, by omega⟩

theorem exists_prime_gt_modeq_one (k n : ℕ) (hk : k ≠ 0) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ Nat.ModEq k p 1 := by
  first
    | exact Nat.exists_prime_gt_modEq_one n hk
    | exact Nat.exists_prime_gt_modEq_one hk n

theorem not_prime_sq (n : ℕ) : ¬ Nat.Prime (n ^ 2) := by
  intro h
  have hd : n ∣ n^2 := dvd_pow_self n (by norm_num)
  rcases (Nat.dvd_prime h).mp hd with h1 | h1
  · subst h1
    norm_num at h
  · have hp : Nat.Prime n := by
      have := h
      rwa [← h1] at this
    have h2 := hp.two_le
    nlinarith

theorem not_prime_mul_of_two_le (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) : ¬ Nat.Prime (a * b) := by
  intro h
  rw [Nat.prime_mul_iff] at h
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

theorem coprime_sq_succ_sq (n : ℕ) : Nat.Coprime (n ^ 2) ((n + 1) ^ 2) := by
  have h : Nat.Coprime n (n+1) := by
    first
      | simp
      | exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
      | (show Nat.gcd n (n+1) = 1
         rw [Nat.gcd_comm, Nat.gcd_succ]
         simp)
  exact Nat.Coprime.pow 2 2 h

theorem coprime_sq_add_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a ^ 2) (a + b) := by
  have h2 : Nat.Coprime a (a + b) := by
    rw [add_comm]
    exact Nat.coprime_add_self_right.mpr h
  exact h2.pow_left 2

theorem exists_sq_sub_sq_of_odd (n : ℤ) (h : Odd n) : ∃ a b : ℤ, n = a ^ 2 - b ^ 2 := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, k, by subst hk; ring⟩

theorem exists_sq_sub_sq_of_four_dvd (n : ℤ) (h : 4 ∣ n) : ∃ a b : ℤ, n = a ^ 2 - b ^ 2 := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, k - 1, by rw [hk]; ring⟩

theorem sum_four_squares_nat (n : ℕ) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n := by
  first
  | exact Nat.sum_four_squares n
  | simpa using Nat.sum_four_squares n

theorem prime_sum_two_squares_of_mod_four_eq_one (p : ℕ) (hp : Nat.Prime p) (h : p % 4 = 1) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := by
  haveI : Fact p.Prime := ⟨hp⟩
  exact Nat.Prime.sq_add_sq (by omega)

theorem zmod_isSquare_neg_one_iff (p : ℕ) [Fact p.Prime] : IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3 := by
  exact ZMod.exists_sq_eq_neg_one_iff

theorem zmod_prime_sq_eq_one_iff (p : ℕ) [Fact p.Prime] (a : ZMod p) : a ^ 2 = 1 ↔ a = 1 ∨ a = -1 := by
  constructor
  · intro h
    have h2 : (a - 1) * (a + 1) = 0 := by
      have : (a - 1) * (a + 1) = a ^ 2 - 1 := by ring
      rw [this, h]; ring
    rcases mul_eq_zero.mp h2 with h3 | h3
    · left
      exact sub_eq_zero.mp h3
    · right
      exact eq_neg_of_add_eq_zero_left h3
  · rintro (h | h)
    · rw [h]; norm_num
    · rw [h]; norm_num

theorem nat_lcm_eq_mul_iff_coprime (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : Nat.lcm a b = a * b ↔ Nat.Coprime a b := by
  constructor
  · intro h
    have h1 := Nat.gcd_mul_lcm a b
    rw [h] at h1
    have hpos : 0 < a * b := Nat.mul_pos ha hb
    have h2 : Nat.gcd a b * (a * b) = 1 * (a * b) := by
      rw [one_mul]; exact h1
    exact Nat.eq_of_mul_eq_mul_right hpos h2
  · intro h
    exact Nat.Coprime.lcm_eq_mul h

theorem coprime_two_pow_add_one_two_pow_sub_one (n : ℕ) (hn : 1 ≤ n) : Nat.Coprime (2 ^ n + 1) (2 ^ n - 1) := by
  have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  unfold Nat.Coprime
  have h1 : Nat.gcd (2^n+1) (2^n-1) ∣ 2^n+1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (2^n+1) (2^n-1) ∣ 2^n-1 := Nat.gcd_dvd_right _ _
  have e1 : 2^n+1 = (2^n-1)+2 := by omega
  have e2 : 2^n = (2^n-1)+1 := by omega
  have h1' : Nat.gcd (2^n+1) (2^n-1) ∣ (2^n-1)+2 := by
    rw [← e1]; exact h1
  have h3 : Nat.gcd (2^n+1) (2^n-1) ∣ 2 := (Nat.dvd_add_right h2).mp h1'
  have h4 : Nat.gcd (2^n+1) (2^n-1) ∣ 2^n :=
    dvd_trans h3 (dvd_pow_self 2 (by omega))
  have h4' : Nat.gcd (2^n+1) (2^n-1) ∣ (2^n-1)+1 := by
    rw [← e2]; exact h4
  have h6 : Nat.gcd (2^n+1) (2^n-1) ∣ 1 := (Nat.dvd_add_right h2).mp h4'
  exact Nat.dvd_one.mp h6

theorem totient_mul_of_coprime (m n : ℕ) (h : Nat.Coprime m n) : Nat.totient (m * n) = Nat.totient m * Nat.totient n := by
  exact Nat.totient_mul h

theorem totient_prime_pow_succ (p k : ℕ) (hp : Nat.Prime p) : Nat.totient (p ^ (k + 1)) = p ^ k * (p - 1) := by
  rw [Nat.totient_prime_pow hp (Nat.succ_pos k)]
  simp

theorem totient_even_of_two_lt (n : ℕ) (h : 2 < n) : Even (Nat.totient n) := by
  exact Nat.totient_even h

theorem not_prime_two_pow_add_one_of_odd (n : ℕ) (hodd : Odd n) (h : 1 < n) : ¬ Nat.Prime (2 ^ n + 1) := by
  intro hp
  have h3 : 3 ∣ 2^n + 1 := by
    have := Odd.nat_add_dvd_pow_add_pow 2 1 hodd
    rw [one_pow] at this
    exact this
  have h4 : 3 = 2^n+1 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3
  have h5 : 2^2 ≤ 2^n := Nat.pow_le_pow_right (by norm_num) h
  omega

theorem prime_succ_prime_imp_eq_two (p : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime (p + 1)) : p = 2 := by
  rcases hp.eq_two_or_odd' with h | h
  · exact h
  · obtain ⟨k, hk⟩ := h
    have he : Even (p + 1) := ⟨k + 1, by omega⟩
    have h2 := (hq.even_iff).mp he
    have := hp.two_le
    omega

theorem nine_dvd_iff_nine_dvd_digit_sum (n : ℕ) : 9 ∣ n ↔ 9 ∣ (Nat.digits 10 n).sum := by
  first
  | exact Nat.nine_dvd_iff n
  | (have h := Nat.modEq_nine_digits_sum n
     unfold Nat.ModEq at h
     rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, h])

theorem eight_dvd_iff_eight_dvd_mod_thousand (n : ℕ) : 8 ∣ n ↔ 8 ∣ n % 1000 := by
  omega

theorem six_dvd_three_consecutive_product (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  rw [Nat.dvd_iff_mod_eq_zero]
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;>
    simp [h, Nat.mul_mod, Nat.add_mod]

theorem prime_dvd_factorial_iff_le (p n : ℕ) (hp : Nat.Prime p) : p ∣ Nat.factorial n ↔ p ≤ n := by
  exact hp.dvd_factorial

theorem int_gcd_neg_forty_eight_eighteen : Int.gcd (-48) 18 = 6 := by
  first | norm_num | decide | rfl

theorem five_pow_hundred_mod_thirteen : (5 : ℕ) ^ 100 % 13 = 1 := by
  norm_num

theorem coprime_two_mul_add_one_self (n : ℕ) : Nat.Coprime (2 * n + 1) n := by
  show Nat.gcd (2*n+1) n = 1
  have h1 : Nat.gcd (2*n+1) n ∣ 2*n+1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (2*n+1) n ∣ n := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (2*n+1) n ∣ 2*n := Dvd.dvd.mul_left h2 2
  have h4 : Nat.gcd (2*n+1) n ∣ 1 := (Nat.dvd_add_right h3).mp h1
  exact Nat.dvd_one.mp h4

theorem gcd_mul_of_coprime_left (a b c : ℕ) (h : Nat.Coprime a b) : Nat.gcd a (b * c) = Nat.gcd a c := by
  first
    | exact Nat.Coprime.gcd_mul_left_cancel_right c h.symm
    | exact
      Nat.dvd_antisymm
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
          (Nat.Coprime.dvd_of_dvd_mul_left
            (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left a (b*c)) h)
            (Nat.gcd_dvd_right a (b*c))))
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
          (Dvd.dvd.mul_left (Nat.gcd_dvd_right a c) b))

theorem lcm_odd_self_add_two (n : ℕ) (h : Odd n) : Nat.lcm n (n + 2) = n * (n + 2) := by
  have hcop : Nat.Coprime n (n + 2) := by
    obtain ⟨d, hd⟩ : ∃ d, d = Nat.gcd n (n+2) := ⟨_, rfl⟩
    have h1 : d ∣ n := hd ▸ Nat.gcd_dvd_left n (n+2)
    have h2 : d ∣ n + 2 := hd ▸ Nat.gcd_dvd_right n (n+2)
    have h3 : d ∣ 2 := (Nat.dvd_add_right h1).mp h2
    have h4 : d ≤ 2 := Nat.le_of_dvd (by norm_num) h3
    unfold Nat.Coprime
    rw [← hd]
    interval_cases d
    · simp at h3
    · rfl
    · exfalso
      obtain ⟨k, hk⟩ := h
      obtain ⟨m, hm⟩ := h1
      omega
  exact Nat.Coprime.lcm_eq_mul hcop

theorem not_seven_dvd_sq_add_one (n : ℤ) : ¬ ((7 : ℤ) ∣ n ^ 2 + 1) := by
  intro h
  have h1 : (n ^ 2 + 1) % 7 = 0 := Int.emod_eq_zero_of_dvd h
  have h2 : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, h2] at h1

theorem two_dvd_both_of_four_dvd_sum_two_squares (x y : ℤ) (h : (4 : ℤ) ∣ x ^ 2 + y ^ 2) : (2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨a, ha | ha⟩ := Int.even_or_odd' x <;>
  obtain ⟨b, hb | hb⟩ := Int.even_or_odd' y
  · exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  · exfalso
    subst ha hb
    have h1 : 4 * (a^2 + b^2 + b) + 1 = 4 * c := by nlinarith
    generalize a^2 + b^2 + b = t at h1
    omega
  · exfalso
    subst ha hb
    have h1 : 4 * (a^2 + a + b^2) + 1 = 4 * c := by nlinarith
    generalize a^2 + a + b^2 = t at h1
    omega
  · exfalso
    subst ha hb
    have h1 : 4 * (a^2 + a + b^2 + b) + 2 = 4 * c := by nlinarith
    generalize a^2 + a + b^2 + b = t at h1
    omega

theorem even_sq_add_sq_iff (a b : ℤ) : Even (a ^ 2 + b ^ 2) ↔ (Even a ↔ Even b) := by
  rw [Int.even_add, Int.even_pow, Int.even_pow]
  simp

theorem two_dvd_iff_four_dvd_sq (n : ℤ) : (2 : ℤ) ∣ n ↔ (4 : ℤ) ∣ n ^ 2 := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k^2, by ring⟩
  · intro h
    have h2 : (2:ℤ) ∣ n^2 := dvd_trans (by norm_num) h
    exact Int.prime_two.dvd_of_dvd_pow h2

theorem two_pow_succ_dvd_three_pow_two_pow_sub_one (n : ℕ) : (2 : ℤ) ^ (n + 1) ∣ 3 ^ (2 ^ n) - 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    have h : (3:ℤ)^(2^n) = 2^(n+1)*k+1 := by linarith
    have h2 : (3:ℤ)^(2^(n+1)) = (3^(2^n))^2 := by
      rw [← pow_mul, ← pow_succ]
    refine ⟨k*(2^n*k+1), ?_⟩
    rw [h2, h]
    ring

theorem not_squarefree_prime_sq (p : ℕ) (hp : Nat.Prime p) : ¬ Squarefree (p ^ 2) := by
  intro h
  have h1 : IsUnit p := h p ⟨1, by ring⟩
  rw [Nat.isUnit_iff] at h1
  have := hp.one_lt
  omega

theorem factorial_sub_two_modeq_one (p : ℕ) (hp : Nat.Prime p) : Nat.ModEq p (Nat.factorial (p - 2)) 1 := by
  have hfact : Fact (Nat.Prime p) := Fact.mk hp
  have h2 := hp.two_le
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have w := ZMod.wilsons_lemma (p := k + 2)
  rw [show k + 2 - 1 = k + 1 by omega, Nat.factorial_succ] at w
  push_cast at w
  have h : ((k : ZMod (k + 2)) + 2) = 0 := by
    have := ZMod.natCast_self (k + 2)
    push_cast at this
    exact this
  push_cast
  linear_combination ((Nat.factorial k : ℕ) : ZMod (k + 2)) * h - w

theorem totient_two_mul_odd_prime (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : Nat.totient (2 * p) = p - 1 := by
  have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (fun e => h e.symm)
  rw [Nat.totient_mul hc, Nat.totient_two, Nat.totient_prime hp, one_mul]

theorem not_exists_four_mul_modeq_three_mod_six : ¬ ∃ x : ℤ, Int.ModEq 6 (4 * x) 3 := by
  rintro ⟨x, hx⟩
  unfold Int.ModEq at hx
  omega

theorem prime_dvd_choose_prime_self (p k : ℕ) (hp : Nat.Prime p) (hk0 : 0 < k) (hkp : k < p) : p ∣ Nat.choose p k := by
  exact Nat.Prime.dvd_choose_self hp hk0.ne' hkp

theorem gcd_two_mul_two_mul_add_two (n : ℕ) : Nat.gcd (2 * n) (2 * n + 2) = 2 := by
  have h : 2 * n + 2 = 2 * (n + 1) := by ring
  rw [h, Nat.gcd_mul_left]
  have h2 : Nat.gcd n (n + 1) = 1 := by
    first
      | simp
      | exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n))
      | (rw [Nat.gcd_comm, Nat.gcd_succ]; simp)
  rw [h2]

theorem prime_sq_add_one_imp_one_or_even (n : ℕ) (h : Nat.Prime (n ^ 2 + 1)) : n = 1 ∨ Even n := by
  by_cases he : Even n
  · exact Or.inr he
  · left
    have ho : Odd n := Nat.not_even_iff_odd.mp he
    have h2 : Odd (n ^ 2) := ho.pow
    have h3 : Even (n ^ 2 + 1) := Odd.add_odd h2 odd_one
    have h4 : n ^ 2 + 1 = 2 := (Nat.Prime.even_iff h).mp h3
    have h5 : n ≤ 1 := by nlinarith
    interval_cases n
    · exfalso
      exact he (by decide)
    · rfl

theorem three_dvd_odd_step_triple_product (n : ℕ) : 3 ∣ n * (n + 2) * (n + 4) := by
  apply Nat.dvd_of_mod_eq_zero
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem prime_two_pow_thirteen_sub_one_and_not_prime_two_pow_nine_sub_one : Nat.Prime (2 ^ 13 - 1) ∧ ¬ Nat.Prime (2 ^ 9 - 1) := by
  constructor
  · norm_num
  · norm_num

theorem gcd_one_zero_seven_one_four_six_two : Nat.gcd 1071 462 = 21 := by
  first
    | norm_num
    | rfl
    | decide

theorem zmod_eleven_not_sq_eq_two : ¬ ∃ x : ZMod 11, x ^ 2 = 2 := by
  rintro ⟨x, hx⟩
  revert x
  decide

theorem twenty_five_dvd_iff_twenty_five_dvd_mod_hundred (n : ℕ) : 25 ∣ n ↔ 25 ∣ n % 100 := by
  omega

theorem nineteen_dvd_iff_truncate_add_two_last (n : ℕ) : 19 ∣ n ↔ 19 ∣ n / 10 + 2 * (n % 10) := by
  omega

end NumberTheory
