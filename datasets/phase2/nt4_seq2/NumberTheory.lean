import Mathlib

namespace NumberTheory

theorem prime_sum_two_squares_of_mod_four_eq_one (p : ℕ) (hp : Nat.Prime p) (h : p % 4 = 1) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := by
  haveI : Fact p.Prime := ⟨hp⟩
  exact Nat.Prime.sq_add_sq (by omega)

theorem three_dvd_pythagorean_leg_product (x y z : ℤ) (h : x ^ 2 + y ^ 2 = z ^ 2) : 3 ∣ x * y := by
  have key : ∀ a b c : ZMod 3, a ^ 2 + b ^ 2 = c ^ 2 → a * b = 0 := by decide
  have h3 : ((x : ZMod 3)) ^ 2 + (y : ZMod 3) ^ 2 = (z : ZMod 3) ^ 2 := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 3) h
  have h4 := key _ _ _ h3
  have h5 : ((x * y : ℤ) : ZMod 3) = 0 := by
    push_cast
    exact h4
  have h6 := (ZMod.intCast_zmod_eq_zero_iff_dvd (x * y) 3).mp h5
  exact_mod_cast h6

theorem seven_dvd_two_pow_three_mul_sub_one (n : ℕ) : 7 ∣ 2 ^ (3 * n) - 1 := by
  have h : 8 ^ n ≡ 1 ^ n [MOD 7] := Nat.ModEq.pow n (by decide)
  rw [one_pow] at h
  have h1 : 1 ≤ 8 ^ n := Nat.one_le_pow _ _ (by norm_num)
  have h2 := (Nat.modEq_iff_dvd' h1).mp h.symm
  have e : 2 ^ (3 * n) = 8 ^ n := by rw [pow_mul]; norm_num
  rw [e]
  exact h2

theorem prime_two_pow_thirteen_sub_one_and_not_prime_two_pow_nine_sub_one : Nat.Prime (2 ^ 13 - 1) ∧ ¬ Nat.Prime (2 ^ 9 - 1) := by
  constructor
  · norm_num
  · norm_num

theorem three_pow_hundred_mod_seven : (3 : ℕ) ^ 100 % 7 = 4 := by
  norm_num

theorem not_prime_mul_of_two_le (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) : ¬ Nat.Prime (a * b) := by
  intro h
  have := (Nat.prime_mul_iff.mp h)
  omega

theorem nat_lcm_eq_mul_iff_coprime (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : Nat.lcm a b = a * b ↔ Nat.Coprime a b := by
  constructor
  · intro h
    have h1 := Nat.gcd_mul_lcm a b
    rw [h] at h1
    have hpos : 0 < a * b := Nat.mul_pos ha hb
    have h2 : Nat.gcd a b = 1 :=
      Nat.eq_of_mul_eq_mul_right hpos (by rw [one_mul]; exact h1)
    exact h2
  · intro h
    exact Nat.Coprime.lcm_eq_mul h

theorem prime_dvd_sq_sub_sq_int (p : ℕ) (a b : ℤ) (hp : Nat.Prime p) (h : (p : ℤ) ∣ a ^ 2 - b ^ 2) : (p : ℤ) ∣ a - b ∨ (p : ℤ) ∣ a + b := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have e : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
  rw [e] at h
  exact hp'.dvd_or_dvd h

theorem prime_dvd_choose_prime_self (p k : ℕ) (hp : Nat.Prime p) (hk0 : 0 < k) (hkp : k < p) : p ∣ Nat.choose p k := by
  exact Nat.Prime.dvd_choose_self hp hk0.ne' hkp

theorem three_dvd_iff_three_dvd_digit_sum (n : ℕ) : 3 ∣ n ↔ 3 ∣ (Nat.digits 10 n).sum := by
  first
  | exact Nat.three_dvd_iff n
  | exact (Nat.modEq_three_digits_sum n).dvd_iff (dvd_refl 3)

theorem totient_thirty_six : Nat.totient 36 = 12 := by
  decide

theorem squarefree_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Squarefree (p * q) := by
  rw [Nat.squarefree_mul_iff]
  refine ⟨(Nat.coprime_primes hp hq).mpr h, ?_, ?_⟩
  · exact Irreducible.squarefree hp.prime.irreducible
  · exact Irreducible.squarefree hq.prime.irreducible

theorem dvd_sum_range_of_odd (n : ℕ) (h : Odd n) : n ∣ ∑ i ∈ Finset.range n, i := by
  obtain ⟨k, hk⟩ := h
  subst hk
  have h1 := Finset.sum_range_id_mul_two (2 * k + 1)
  have e : 2 * k + 1 - 1 = 2 * k := by omega
  rw [e] at h1
  exact ⟨k, by linarith⟩

theorem exists_sq_sub_sq_of_odd (n : ℤ) (h : Odd n) : ∃ a b : ℤ, n = a ^ 2 - b ^ 2 := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, k, by rw [hk]; ring⟩

theorem gcd_self_add_two_dvd_two (n : ℕ) : Nat.gcd n (n + 2) ∣ 2 := by
  have h1 : Nat.gcd n (n + 2) ∣ n := Nat.gcd_dvd_left n (n + 2)
  have h2 : Nat.gcd n (n + 2) ∣ n + 2 := Nat.gcd_dvd_right n (n + 2)
  first
  | exact (Nat.dvd_add_right h1).mp h2
  | exact (dvd_add_right h1).mp h2
  | simpa using Nat.dvd_sub h2 h1
  | simpa using Nat.dvd_sub (by omega) h2 h1

theorem card_divisors_prime_pow (p k : ℕ) (hp : Nat.Prime p) : (Nat.divisors (p ^ k)).card = k + 1 := by
  first
  | (rw [Nat.divisors_prime_pow hp k]; simp)
  | (rw [← ArithmeticFunction.sigma_zero_apply]; exact ArithmeticFunction.sigma_zero_apply_prime_pow hp)
  | simp [Nat.divisors_prime_pow hp k]

theorem card_divisors_of_prime (p : ℕ) (hp : Nat.Prime p) : (Nat.divisors p).card = 2 := by
  rw [Nat.Prime.divisors hp]
  have : 1 ≠ p := hp.one_lt.ne
  simp [this]

theorem not_seven_dvd_sq_add_one (n : ℤ) : ¬ ((7 : ℤ) ∣ n ^ 2 + 1) := by
  have key : ∀ a : ZMod 7, a ^ 2 + 1 ≠ 0 := by decide
  intro h
  have h' : ((7 : ℕ) : ℤ) ∣ n ^ 2 + 1 := by exact_mod_cast h
  have h5 := (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 2 + 1) 7).mpr h'
  push_cast at h5
  exact key _ h5

theorem int_bezout_exists (a b : ℤ) : ∃ x y : ℤ, (Int.gcd a b : ℤ) = a * x + b * y := by
  exact ⟨Int.gcdA a b, Int.gcdB a b, Int.gcd_eq_gcd_ab a b⟩

theorem five_pow_hundred_mod_thirteen : (5 : ℕ) ^ 100 % 13 = 1 := by
  first
  | norm_num
  | (have h : (5:ℕ)^100 = (5^4)^25 := by norm_num
     rw [h, Nat.pow_mod]
     norm_num)

lemma cube_mod_nine_aux (x : ℤ) : x ^ 3 % 9 = 0 ∨ x ^ 3 % 9 = 1 ∨ x ^ 3 % 9 = 8 := by
  have h : x % 9 = 0 ∨ x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 3 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨ x % 9 = 6 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
  rcases h with h | h | h | h | h | h | h | h | h <;> simp [pow_succ, Int.mul_emod, h]

theorem sum_three_cubes_mod_nine (x y z : ℤ) : (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 4 ∧ (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 5 := by
  have hx := cube_mod_nine_aux x
  have hy := cube_mod_nine_aux y
  have hz := cube_mod_nine_aux z
  generalize x ^ 3 = a at *
  generalize y ^ 3 = b at *
  generalize z ^ 3 = c at *
  omega

theorem two_dvd_both_of_four_dvd_sum_two_squares (x y : ℤ) (h : (4 : ℤ) ∣ x ^ 2 + y ^ 2) : (2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ y := by
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' x <;>
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' y
  · exact ⟨⟨k, by omega⟩, ⟨m, by omega⟩⟩
  · exfalso
    have e : x ^ 2 + y ^ 2 = 4 * (k * k + m * m + m) + 1 := by
      subst hk; subst hm; ring
    rw [e] at h
    generalize k * k + m * m + m = t at h
    omega
  · exfalso
    have e : x ^ 2 + y ^ 2 = 4 * (k * k + k + m * m) + 1 := by
      subst hk; subst hm; ring
    rw [e] at h
    generalize k * k + k + m * m = t at h
    omega
  · exfalso
    have e : x ^ 2 + y ^ 2 = 4 * (k * k + k + m * m + m) + 2 := by
      subst hk; subst hm; ring
    rw [e] at h
    generalize k * k + k + m * m + m = t at h
    omega

theorem totient_two_mul_odd_prime (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : Nat.totient (2 * p) = p - 1 := by
  have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr h.symm
  rw [Nat.totient_mul hc, Nat.totient_prime hp, Nat.totient_prime Nat.prime_two]
  simp

theorem not_prime_two_pow_add_one_of_odd (n : ℕ) (hodd : Odd n) (h : 1 < n) : ¬ Nat.Prime (2 ^ n + 1) := by
  obtain ⟨k, rfl⟩ := hodd
  have h4 : 4 ^ k % 3 = 1 := by
    rw [Nat.pow_mod]; norm_num
  have e : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_succ, pow_mul]; ring
  have h3 : 3 ∣ 2 ^ (2 * k + 1) + 1 := by
    rw [e]; omega
  intro hprime
  have h5 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hprime).mp h3
  have hge : 8 ≤ 2 ^ (2 * k + 1) := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  generalize 2 ^ (2 * k + 1) = N at h5 hge
  omega

theorem three_dvd_odd_step_triple_product (n : ℕ) : 3 ∣ n * (n + 2) * (n + 4) := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h
  · have h1 : 3 ∣ n := by omega
    exact (h1.mul_right (n+2)).mul_right (n+4)
  · have h1 : 3 ∣ n + 2 := by omega
    exact (h1.mul_left n).mul_right (n+4)
  · have h1 : 3 ∣ n + 4 := by omega
    exact h1.mul_left (n * (n+2))

theorem zmod_isSquare_neg_one_iff (p : ℕ) [Fact p.Prime] : IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3 := by
  exact ZMod.exists_sq_eq_neg_one_iff

theorem not_exists_three_five_representation_seven : ¬ ∃ a b : ℕ, 7 = 3 * a + 5 * b := by
  rintro ⟨a, b, h⟩
  omega

theorem cube_mod_seven_cases (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  have h : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rcases h with h | h | h | h | h | h | h <;> simp [pow_succ, Int.mul_emod, h]

theorem twenty_five_dvd_iff_twenty_five_dvd_mod_hundred (n : ℕ) : 25 ∣ n ↔ 25 ∣ n % 100 := by
  omega

theorem not_three_dvd_sq_add_one (n : ℤ) : ¬ ((3 : ℤ) ∣ n ^ 2 + 1) := by
  have key : ∀ a : ZMod 3, a ^ 2 + 1 ≠ 0 := by decide
  intro h
  have h' : ((3 : ℕ) : ℤ) ∣ n ^ 2 + 1 := by exact_mod_cast h
  have h5 := (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 2 + 1) 3).mpr h'
  push_cast at h5
  exact key _ h5

theorem not_seven_dvd_two_pow_add_one (n : ℕ) : ¬ 7 ∣ 2 ^ n + 1 := by
  have hq : 8 ^ (n/3) % 7 = 1 := by
    rw [Nat.pow_mod]; norm_num
  have e : 2 ^ n = 8 ^ (n/3) * 2 ^ (n%3) := by
    conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul]
    norm_num
  have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  intro hd
  rw [e] at hd
  generalize 8 ^ (n/3) = A at hd hq
  rcases hr with hr | hr | hr
  · rw [hr] at hd
    have : A * 2 ^ 0 + 1 = A + 1 := by norm_num
    rw [this] at hd
    omega
  · rw [hr] at hd
    have : A * 2 ^ 1 + 1 = 2 * A + 1 := by norm_num; ring
    rw [this] at hd
    omega
  · rw [hr] at hd
    have : A * 2 ^ 2 + 1 = 4 * A + 1 := by norm_num; ring
    rw [this] at hd
    omega

end NumberTheory
