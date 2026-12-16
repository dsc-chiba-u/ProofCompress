import Mathlib

namespace NumberTheory

theorem three_dvd_iff_three_dvd_digit_sum (n : ℕ) : 3 ∣ n ↔ 3 ∣ (Nat.digits 10 n).sum := by
  have h := Nat.modEq_three_digits_sum n
  unfold Nat.ModEq at h
  omega

theorem not_three_dvd_sq_add_one (n : ℤ) : ¬ ((3 : ℤ) ∣ n ^ 2 + 1) := by
  intro h
  have h1 : (n^2+1) % 3 = 0 := Int.emod_eq_zero_of_dvd h
  have h2 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h2 with hr | hr | hr <;>
  simp [pow_two, Int.add_emod, Int.mul_emod, hr] at h1

theorem zmod_isSquare_neg_one_iff (p : ℕ) [Fact p.Prime] : IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3 := by
  exact ZMod.exists_sq_eq_neg_one_iff

theorem not_seven_dvd_sq_add_one (n : ℤ) : ¬ ((7 : ℤ) ∣ n ^ 2 + 1) := by
  intro h
  have h1 : (n^2+1) % 7 = 0 := Int.emod_eq_zero_of_dvd h
  have h2 : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rcases h2 with hr | hr | hr | hr | hr | hr | hr <;>
  simp [pow_two, Int.add_emod, Int.mul_emod, hr] at h1

lemma cube_mod_nine_aux (x : ℤ) : x ^ 3 % 9 = 0 ∨ x ^ 3 % 9 = 1 ∨ x ^ 3 % 9 = 8 := by
  have h2 : x % 9 = 0 ∨ x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 3 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨ x % 9 = 6 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
  rcases h2 with hr | hr | hr | hr | hr | hr | hr | hr | hr <;>
  simp [pow_succ, Int.mul_emod, hr]

theorem sum_three_cubes_mod_nine (x y z : ℤ) : (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 4 ∧ (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 5 := by
  have hx := cube_mod_nine_aux x
  have hy := cube_mod_nine_aux y
  have hz := cube_mod_nine_aux z
  generalize x ^ 3 = a at *
  generalize y ^ 3 = b at *
  generalize z ^ 3 = c at *
  omega

theorem card_divisors_prime_pow (p k : ℕ) (hp : Nat.Prime p) : (Nat.divisors (p ^ k)).card = k + 1 := by
  rw [Nat.divisors_prime_pow hp]
  simp

theorem prime_dvd_sq_sub_sq_int (p : ℕ) (a b : ℤ) (hp : Nat.Prime p) (h : (p : ℤ) ∣ a ^ 2 - b ^ 2) : (p : ℤ) ∣ a - b ∨ (p : ℤ) ∣ a + b := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h' : (p : ℤ) ∣ (a + b) * (a - b) := by
    have : a ^ 2 - b ^ 2 = (a + b) * (a - b) := by ring
    rw [← this]; exact h
  rcases hp'.dvd_or_dvd h' with h1 | h1
  · exact Or.inr h1
  · exact Or.inl h1

theorem prime_two_pow_thirteen_sub_one_and_not_prime_two_pow_nine_sub_one : Nat.Prime (2 ^ 13 - 1) ∧ ¬ Nat.Prime (2 ^ 9 - 1) := by
  constructor
  · norm_num
  · norm_num

theorem prime_dvd_choose_prime_self (p k : ℕ) (hp : Nat.Prime p) (hk0 : 0 < k) (hkp : k < p) : p ∣ Nat.choose p k := by
  first
    | exact hp.dvd_choose_self (by omega) hkp
    | exact hp.dvd_choose_self hk0.ne' hkp

theorem totient_two_mul_odd_prime (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : Nat.totient (2 * p) = p - 1 := by
  have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm h)
  rw [Nat.totient_mul hc, Nat.totient_two, Nat.totient_prime hp, one_mul]

lemma sq_mod_three_aux_xx (x : ℤ) : (x % 3 = 0 ∧ x^2 % 3 = 0) ∨ (x % 3 ≠ 0 ∧ x^2 % 3 = 1) := by
  have h2 : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases h2 with hr | hr | hr <;>
  simp [pow_two, Int.mul_emod, hr]

theorem three_dvd_pythagorean_leg_product (x y z : ℤ) (h : x ^ 2 + y ^ 2 = z ^ 2) : 3 ∣ x * y := by
  have hx := sq_mod_three_aux_xx x
  have hy := sq_mod_three_aux_xx y
  have hz := sq_mod_three_aux_xx z
  by_cases h1 : x % 3 = 0
  · exact Dvd.dvd.mul_right (by omega : (3:ℤ) ∣ x) y
  · by_cases h2 : y % 3 = 0
    · exact Dvd.dvd.mul_left (by omega : (3:ℤ) ∣ y) x
    · exfalso
      generalize x ^ 2 = a at *
      generalize y ^ 2 = b at *
      generalize z ^ 2 = c at *
      omega

theorem gcd_self_add_two_dvd_two (n : ℕ) : Nat.gcd n (n + 2) ∣ 2 := by
  have h1 : Nat.gcd n (n + 2) ∣ n := Nat.gcd_dvd_left n (n+2)
  have h2 : Nat.gcd n (n + 2) ∣ n + 2 := Nat.gcd_dvd_right n (n+2)
  exact (Nat.dvd_add_right h1).mp h2

theorem three_pow_hundred_mod_seven : (3 : ℕ) ^ 100 % 7 = 4 := by
  norm_num

theorem not_prime_two_pow_add_one_of_odd (n : ℕ) (hodd : Odd n) (h : 1 < n) : ¬ Nat.Prime (2 ^ n + 1) := by
  intro hp
  have h3 : 3 ∣ 2 ^ n + 1 := by
    simpa using Odd.nat_add_dvd_pow_add_pow 2 1 hodd
  have h4 : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h
  have h5 := hp.eq_one_or_self_of_dvd 3 h3
  omega

theorem five_pow_hundred_mod_thirteen : (5 : ℕ) ^ 100 % 13 = 1 := by
  norm_num

theorem exists_sq_sub_sq_of_odd (n : ℤ) (h : Odd n) : ∃ a b : ℤ, n = a ^ 2 - b ^ 2 := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, k, by rw [hk]; ring⟩

theorem twenty_five_dvd_iff_twenty_five_dvd_mod_hundred (n : ℕ) : 25 ∣ n ↔ 25 ∣ n % 100 := by
  omega

theorem not_prime_mul_of_two_le (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) : ¬ Nat.Prime (a * b) := by
  intro hp
  have h1 := (Nat.prime_mul_iff.mp hp)
  omega

theorem not_exists_three_five_representation_seven : ¬ ∃ a b : ℕ, 7 = 3 * a + 5 * b := by
  rintro ⟨a, b, h⟩
  omega

theorem int_bezout_exists (a b : ℤ) : ∃ x y : ℤ, (Int.gcd a b : ℤ) = a * x + b * y := by
  first
    | exact ⟨Int.gcdA a b, Int.gcdB a b, Int.gcd_eq_gcd_ab a b⟩
    | exact ⟨Int.gcdA a b, Int.gcdB a b, Int.gcd_eq_gcdA_gcdB a b⟩
    | exact ⟨Int.gcdA a b, Int.gcdB a b, by simpa using Int.gcd_eq_gcd_ab a b⟩

theorem squarefree_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Squarefree (p * q) := by
  rw [Nat.squarefree_mul_iff]
  refine ⟨(Nat.coprime_primes hp hq).mpr h, ?_, ?_⟩
  · exact (Nat.Prime.prime hp).squarefree
  · exact (Nat.Prime.prime hq).squarefree

lemma two_pow_mod_seven_aux (n : ℕ) : 2 ^ n % 7 = 1 ∨ 2 ^ n % 7 = 2 ∨ 2 ^ n % 7 = 4 := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

theorem not_seven_dvd_two_pow_add_one (n : ℕ) : ¬ 7 ∣ 2 ^ n + 1 := by
  intro h
  have := two_pow_mod_seven_aux n
  omega

theorem card_divisors_of_prime (p : ℕ) (hp : Nat.Prime p) : (Nat.divisors p).card = 2 := by
  rw [Nat.Prime.divisors hp]
  have : (1:ℕ) ≠ p := hp.one_lt.ne
  simp [Finset.card_insert_of_notMem, this]

lemma sq_mod_four_aux_xx (x : ℤ) : (x % 2 = 0 ∧ x^2 % 4 = 0) ∨ (x % 2 = 1 ∧ x^2 % 4 = 1) := by
  have h2 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases h2 with hr | hr | hr | hr
  · have : x % 2 = 0 := by omega
    left
    refine ⟨this, ?_⟩
    simp [pow_two, Int.mul_emod, hr]
  · have : x % 2 = 1 := by omega
    right
    refine ⟨this, ?_⟩
    simp [pow_two, Int.mul_emod, hr]
  · have : x % 2 = 0 := by omega
    left
    refine ⟨this, ?_⟩
    simp [pow_two, Int.mul_emod, hr]
  · have : x % 2 = 1 := by omega
    right
    refine ⟨this, ?_⟩
    simp [pow_two, Int.mul_emod, hr]

theorem two_dvd_both_of_four_dvd_sum_two_squares (x y : ℤ) (h : (4 : ℤ) ∣ x ^ 2 + y ^ 2) : (2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ y := by
  have hx := sq_mod_four_aux_xx x
  have hy := sq_mod_four_aux_xx y
  generalize x ^ 2 = a at *
  generalize y ^ 2 = b at *
  omega

theorem nat_lcm_eq_mul_iff_coprime (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : Nat.lcm a b = a * b ↔ Nat.Coprime a b := by
  constructor
  · intro h
    have h1 := Nat.gcd_mul_lcm a b
    rw [h] at h1
    have hpos : 0 < a * b := Nat.mul_pos ha hb
    have h2 : Nat.gcd a b = 1 :=
      Nat.eq_of_mul_eq_mul_right hpos (h1.trans (one_mul _).symm)
    exact h2
  · intro h
    exact Nat.Coprime.lcm_eq_mul h

theorem prime_sum_two_squares_of_mod_four_eq_one (p : ℕ) (hp : Nat.Prime p) (h : p % 4 = 1) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := by
  haveI : Fact p.Prime := ⟨hp⟩
  exact Nat.Prime.sq_add_sq (by omega)

theorem seven_dvd_two_pow_three_mul_sub_one (n : ℕ) : 7 ∣ 2 ^ (3 * n) - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h8 : (2:ℕ) ^ (3 * (k + 1)) = 8 * 2 ^ (3 * k) := by ring
    have h1 : 1 ≤ (2:ℕ) ^ (3 * k) := Nat.one_le_two_pow
    rw [h8]
    omega

theorem dvd_sum_range_of_odd (n : ℕ) (h : Odd n) : n ∣ ∑ i ∈ Finset.range n, i := by
  obtain ⟨k, hk⟩ := h
  have h := Finset.sum_range_id_mul_two n
  subst hk
  have h3 : 2 * k + 1 - 1 = 2 * k := by omega
  rw [h3] at h
  exact ⟨k, by nlinarith [h]⟩

theorem three_dvd_odd_step_triple_product (n : ℕ) : 3 ∣ n * (n + 2) * (n + 4) := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h
  · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (by omega : 3 ∣ n) _) _
  · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (by omega : 3 ∣ n + 2) _) _
  · exact Dvd.dvd.mul_left (by omega : 3 ∣ n + 4) _

end NumberTheory
