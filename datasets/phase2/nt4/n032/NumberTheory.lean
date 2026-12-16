import Mathlib

namespace NumberTheory

theorem int_bezout_exists (a b : ℤ) : ∃ x y : ℤ, (Int.gcd a b : ℤ) = a * x + b * y := by
  exact ⟨Int.gcdA a b, Int.gcdB a b, Int.gcd_eq_gcd_ab a b⟩

theorem card_divisors_of_prime (p : ℕ) (hp : Nat.Prime p) : (Nat.divisors p).card = 2 := by
  rw [Nat.Prime.divisors hp]
  exact Finset.card_pair hp.one_lt.ne

theorem three_dvd_iff_three_dvd_digit_sum (n : ℕ) : 3 ∣ n ↔ 3 ∣ (Nat.digits 10 n).sum := by
  first
    | exact Nat.three_dvd_iff n
    | exact (Nat.ModEq.dvd_iff (Nat.modEq_three_digits_sum n) (dvd_refl 3))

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

theorem gcd_self_add_two_dvd_two (n : ℕ) : Nat.gcd n (n + 2) ∣ 2 := by
  exact (Nat.dvd_add_right (Nat.gcd_dvd_left n (n+2))).mp (Nat.gcd_dvd_right n (n+2))

theorem card_divisors_prime_pow (p k : ℕ) (hp : Nat.Prime p) : (Nat.divisors (p ^ k)).card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

theorem prime_dvd_sq_sub_sq_int (p : ℕ) (a b : ℤ) (hp : Nat.Prime p) (h : (p : ℤ) ∣ a ^ 2 - b ^ 2) : (p : ℤ) ∣ a - b ∨ (p : ℤ) ∣ a + b := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h2 : (p : ℤ) ∣ (a - b) * (a + b) := by
    have : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
    rw [this]; exact h
  exact hp'.dvd_or_dvd h2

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

theorem squarefree_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Squarefree (p * q) := by
  have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr h
  first
    | exact Nat.squarefree_mul_iff.mpr ⟨hc, hp.squarefree, hq.squarefree⟩
    | exact (Nat.squarefree_mul hc).mpr ⟨hp.squarefree, hq.squarefree⟩

theorem cube_mod_seven_cases (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  have h : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  have e : n ^ 3 = n * n * n := by ring
  rw [e]
  rcases h with h | h | h | h | h | h | h <;>
  · rw [Int.mul_emod, Int.mul_emod n n, h]
    norm_num

theorem totient_thirty_six : Nat.totient 36 = 12 := by
  first
    | decide
    | rfl
    | (have h : Nat.totient 36 = Nat.totient 4 * Nat.totient 9 := by
         rw [← Nat.totient_mul (by norm_num)]
       rw [h]
       decide)

theorem three_pow_hundred_mod_seven : (3 : ℕ) ^ 100 % 7 = 4 := by
  norm_num

theorem not_exists_three_five_representation_seven : ¬ ∃ a b : ℕ, 7 = 3 * a + 5 * b := by
  rintro ⟨a, b, h⟩
  omega

theorem not_prime_mul_of_two_le (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) : ¬ Nat.Prime (a * b) := by
  intro h
  rw [Nat.prime_mul_iff] at h
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

theorem exists_sq_sub_sq_of_odd (n : ℤ) (h : Odd n) : ∃ a b : ℤ, n = a ^ 2 - b ^ 2 := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, k, by subst hk; ring⟩

theorem prime_sum_two_squares_of_mod_four_eq_one (p : ℕ) (hp : Nat.Prime p) (h : p % 4 = 1) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := by
  haveI : Fact p.Prime := ⟨hp⟩
  exact Nat.Prime.sq_add_sq (by omega)

theorem zmod_isSquare_neg_one_iff (p : ℕ) [Fact p.Prime] : IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3 := by
  exact ZMod.exists_sq_eq_neg_one_iff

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

theorem not_prime_two_pow_add_one_of_odd (n : ℕ) (hodd : Odd n) (h : 1 < n) : ¬ Nat.Prime (2 ^ n + 1) := by
  intro hp
  have h3 : 3 ∣ 2^n + 1 := by
    have := Odd.nat_add_dvd_pow_add_pow 2 1 hodd
    rw [one_pow] at this
    exact this
  have h4 : 3 = 2^n+1 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3
  have h5 : 2^2 ≤ 2^n := Nat.pow_le_pow_right (by norm_num) h
  omega

theorem five_pow_hundred_mod_thirteen : (5 : ℕ) ^ 100 % 13 = 1 := by
  norm_num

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

theorem totient_two_mul_odd_prime (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : Nat.totient (2 * p) = p - 1 := by
  have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (fun e => h e.symm)
  rw [Nat.totient_mul hc, Nat.totient_two, Nat.totient_prime hp, one_mul]

theorem prime_dvd_choose_prime_self (p k : ℕ) (hp : Nat.Prime p) (hk0 : 0 < k) (hkp : k < p) : p ∣ Nat.choose p k := by
  exact Nat.Prime.dvd_choose_self hp hk0.ne' hkp

theorem three_dvd_odd_step_triple_product (n : ℕ) : 3 ∣ n * (n + 2) * (n + 4) := by
  apply Nat.dvd_of_mod_eq_zero
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem prime_two_pow_thirteen_sub_one_and_not_prime_two_pow_nine_sub_one : Nat.Prime (2 ^ 13 - 1) ∧ ¬ Nat.Prime (2 ^ 9 - 1) := by
  constructor
  · norm_num
  · norm_num

theorem twenty_five_dvd_iff_twenty_five_dvd_mod_hundred (n : ℕ) : 25 ∣ n ↔ 25 ∣ n % 100 := by
  omega

end NumberTheory
