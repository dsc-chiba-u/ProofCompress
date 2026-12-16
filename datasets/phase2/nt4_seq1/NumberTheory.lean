import Mathlib

namespace NumberTheory

theorem card_divisors_prime_pow (p k : ℕ) (hp : Nat.Prime p) : (Nat.divisors (p ^ k)).card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

theorem not_prime_mul_of_two_le (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) : ¬ Nat.Prime (a * b) := by
  intro h
  rw [Nat.prime_mul_iff] at h
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

theorem padicValNat_prime_factorial (p : ℕ) (hp : Nat.Prime p) : padicValNat p (Nat.factorial p) = 1 := by
  have h1 : ¬ p ∣ (p - 1).factorial := by
    rw [hp.dvd_factorial]
    have := hp.two_le
    omega
  have h2 : Nat.factorial p = p * (p - 1).factorial := (Nat.mul_factorial_pred hp.ne_zero).symm
  have h4 : (p * (p - 1).factorial).factorization p = 1 + 0 := by
    rw [Nat.factorization_mul hp.ne_zero (Nat.factorial_ne_zero _),
      Finsupp.add_apply, hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd h1]
  have h5 := Nat.factorization_def (p * (p - 1).factorial) hp
  rw [h2]
  rw [h4] at h5
  first
    | (have h6 := h5.symm; omega)
    | exact h5.symm
    | simpa using h5.symm
    | (simp [padicValNat] at h5 ⊢; omega)

theorem three_dvd_odd_step_triple_product (n : ℕ) : 3 ∣ n * (n + 2) * (n + 4) := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h
  · have h3 : 3 ∣ n := by omega
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h3 _) _
  · have h3 : 3 ∣ n + 2 := by omega
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left h3 _) _
  · have h3 : 3 ∣ n + 4 := by omega
    exact Dvd.dvd.mul_left h3 _

theorem prime_dvd_sq_sub_sq_int (p : ℕ) (a b : ℤ) (hp : Nat.Prime p) (h : (p : ℤ) ∣ a ^ 2 - b ^ 2) : (p : ℤ) ∣ a - b ∨ (p : ℤ) ∣ a + b := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have e : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
  rw [e] at h
  exact hp'.dvd_or_dvd h

theorem nat_lcm_eq_mul_iff_coprime (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : Nat.lcm a b = a * b ↔ Nat.Coprime a b := by
  constructor
  · intro h
    have h1 := Nat.gcd_mul_lcm a b
    rw [h] at h1
    have hab : 0 < a * b := Nat.mul_pos ha hb
    have h2 : Nat.gcd a b * (a * b) = 1 * (a * b) := by rw [one_mul]; exact h1
    exact Nat.eq_of_mul_eq_mul_right hab h2
  · intro h
    exact Nat.Coprime.lcm_eq_mul h

theorem int_bezout_exists (a b : ℤ) : ∃ x y : ℤ, (Int.gcd a b : ℤ) = a * x + b * y := by
  exact ⟨a.gcdA b, a.gcdB b, Int.gcd_eq_gcd_ab a b⟩

theorem prime_dvd_choose_prime_self (p k : ℕ) (hp : Nat.Prime p) (hk0 : 0 < k) (hkp : k < p) : p ∣ Nat.choose p k := by
  first
    | exact Nat.Prime.dvd_choose_self hp (Nat.pos_iff_ne_zero.mp hk0) hkp
    | exact hp.dvd_choose_self (by omega) hkp

theorem not_seven_dvd_two_pow_add_one (n : ℕ) : ¬ 7 ∣ 2 ^ n + 1 := by
  have h : ∀ m : ℕ, 2 ^ m % 7 = 1 ∨ 2 ^ m % 7 = 2 ∨ 2 ^ m % 7 = 4 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [pow_succ]; omega
  intro hd
  have := h n
  omega

theorem totient_thirty_six : Nat.totient 36 = 12 := by
  first
    | decide
    | rfl
    | (have h : (36:ℕ) = 2^2 * 3^2 := by norm_num
       rw [h, Nat.totient_mul (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]
       norm_num)

theorem prime_two_pow_thirteen_sub_one_and_not_prime_two_pow_nine_sub_one : Nat.Prime (2 ^ 13 - 1) ∧ ¬ Nat.Prime (2 ^ 9 - 1) := by
  constructor
  · norm_num
  · first
      | norm_num
      | (have h : (2 ^ 9 - 1 : ℕ) = 7 * 73 := by norm_num
         rw [h]
         exact not_prime_mul_of_two_le 7 73 (by norm_num) (by norm_num))

theorem seven_dvd_two_pow_three_mul_sub_one (n : ℕ) : 7 ∣ 2 ^ (3 * n) - 1 := by
  have h : ∀ m : ℕ, 2 ^ (3 * m) % 7 = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have e : 2 ^ (3 * (k + 1)) = 2 ^ (3 * k) * 8 := by
        rw [show 3 * (k + 1) = 3 * k + 3 by ring, pow_add]
        norm_num
      rw [e]
      omega
  have := h n
  omega

theorem five_pow_hundred_mod_thirteen : (5 : ℕ) ^ 100 % 13 = 1 := by
  first
    | norm_num
    | decide
    | rfl

theorem exists_sq_sub_sq_of_odd (n : ℤ) (h : Odd n) : ∃ a b : ℤ, n = a ^ 2 - b ^ 2 := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k + 1, k, ?_⟩
  rw [hk]
  ring

theorem totient_two_mul_odd_prime (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : Nat.totient (2 * p) = p - 1 := by
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (fun e => h e.symm)
  rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_two, one_mul]

theorem not_prime_two_pow_add_one_of_odd (n : ℕ) (hodd : Odd n) (h : 1 < n) : ¬ Nat.Prime (2 ^ n + 1) := by
  obtain ⟨k, hk⟩ := hodd
  have h4 : ∀ m : ℕ, 4 ^ m % 3 = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ j ih => rw [pow_succ]; omega
  have e : 2 ^ n = 4 ^ k * 2 := by
    rw [hk, pow_succ, pow_mul]
    norm_num
  have hk4 := h4 k
  have h3 : 3 ∣ 2 ^ n + 1 := by omega
  intro hp
  have h5 := (Nat.Prime.eq_one_or_self_of_dvd hp 3 h3)
  have h6 : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h
  have h7 : (2:ℕ) ^ 2 = 4 := by norm_num
  omega

theorem three_dvd_iff_three_dvd_digit_sum (n : ℕ) : 3 ∣ n ↔ 3 ∣ (Nat.digits 10 n).sum := by
  first
    | exact Nat.three_dvd_iff n
    | exact (Nat.modEq_three_digits_sum n).dvd_iff (dvd_refl 3)
    | (have h := Nat.modEq_three_digits_sum n
       unfold Nat.ModEq at h
       omega)

theorem three_dvd_pythagorean_leg_product (x y z : ℤ) (h : x ^ 2 + y ^ 2 = z ^ 2) : 3 ∣ x * y := by
  have key : ∀ a b c : ZMod 3, a ^ 2 + b ^ 2 = c ^ 2 → a * b = 0 := by decide
  have h1 : (x : ZMod 3) ^ 2 + (y : ZMod 3) ^ 2 = (z : ZMod 3) ^ 2 := by
    have := congrArg (Int.cast : ℤ → ZMod 3) h
    push_cast at this
    exact this
  have h2 : (((x * y : ℤ)) : ZMod 3) = 0 := by
    push_cast
    exact key _ _ _ h1
  have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd (x * y) 3).mp h2
  exact_mod_cast h3

theorem not_three_dvd_sq_add_one (n : ℤ) : ¬ ((3 : ℤ) ∣ n ^ 2 + 1) := by
  intro hd
  have key : ∀ a : ZMod 3, a ^ 2 + 1 ≠ 0 := by decide
  have h3 : (3 : ℤ) ∣ n ^ 2 + 1 := hd
  have h4 : ((3 : ℕ) : ℤ) ∣ n ^ 2 + 1 := by exact_mod_cast h3
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 2 + 1) 3).mpr h4
  push_cast at h2
  exact key _ h2

theorem squarefree_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Squarefree (p * q) := by
  have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr h
  first
    | exact (Nat.squarefree_mul_iff.mpr ⟨hc, hp.squarefree, hq.squarefree⟩)
    | exact (Nat.squarefree_mul hc).mpr ⟨hp.squarefree, hq.squarefree⟩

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
  constructor <;> omega

theorem card_divisors_of_prime (p : ℕ) (hp : Nat.Prime p) : (Nat.divisors p).card = 2 := by
  rw [Nat.Prime.divisors hp]
  have h : (1 : ℕ) ≠ p := by
    have := hp.two_le
    omega
  rw [Finset.card_pair h]

theorem gcd_self_add_two_dvd_two (n : ℕ) : Nat.gcd n (n + 2) ∣ 2 := by
  have hg1 : Nat.gcd n (n + 2) ∣ n := Nat.gcd_dvd_left n (n + 2)
  have hg2 : Nat.gcd n (n + 2) ∣ n + 2 := Nat.gcd_dvd_right n (n + 2)
  first
    | exact (Nat.dvd_add_right hg1).mp hg2
    | exact (Nat.dvd_add_iff_right hg1).mpr hg2
    | exact (Nat.dvd_add_right_iff_of_dvd hg1).mp hg2

lemma sq_mod_four_aux_two (x : ℤ) : (x % 2 = 0 ∧ x ^ 2 % 4 = 0) ∨ (x % 2 = 1 ∧ x ^ 2 % 4 = 1) := by
  have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases h with h | h | h | h
  · left
    refine ⟨by omega, ?_⟩
    simp [pow_succ, Int.mul_emod, h]
  · right
    refine ⟨by omega, ?_⟩
    simp [pow_succ, Int.mul_emod, h]
  · left
    refine ⟨by omega, ?_⟩
    simp [pow_succ, Int.mul_emod, h]
  · right
    refine ⟨by omega, ?_⟩
    simp [pow_succ, Int.mul_emod, h]

theorem two_dvd_both_of_four_dvd_sum_two_squares (x y : ℤ) (h : (4 : ℤ) ∣ x ^ 2 + y ^ 2) : (2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ y := by
  have hx := sq_mod_four_aux_two x
  have hy := sq_mod_four_aux_two y
  generalize x ^ 2 = a at *
  generalize y ^ 2 = b at *
  omega

theorem not_exists_three_five_representation_seven : ¬ ∃ a b : ℕ, 7 = 3 * a + 5 * b := by
  rintro ⟨a, b, h⟩
  omega

theorem cube_mod_seven_cases (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  have h : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rcases h with h | h | h | h | h | h | h <;> simp [pow_succ, Int.mul_emod, h]

theorem prime_sum_two_squares_of_mod_four_eq_one (p : ℕ) (hp : Nat.Prime p) (h : p % 4 = 1) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := by
  haveI : Fact p.Prime := ⟨hp⟩
  exact Nat.Prime.sq_add_sq (by omega)

theorem twenty_five_dvd_iff_twenty_five_dvd_mod_hundred (n : ℕ) : 25 ∣ n ↔ 25 ∣ n % 100 := by
  omega

theorem three_pow_hundred_mod_seven : (3 : ℕ) ^ 100 % 7 = 4 := by
  first
    | norm_num
    | decide
    | rfl
    | (have e : (3:ℕ) ^ 100 = (3 ^ 6) ^ 16 * 3 ^ 4 := by
         rw [← pow_mul, ← pow_add]
       rw [e, Nat.mul_mod, Nat.pow_mod]
       norm_num)

theorem not_seven_dvd_sq_add_one (n : ℤ) : ¬ ((7 : ℤ) ∣ n ^ 2 + 1) := by
  intro hd
  have hs : n ^ 2 % 7 = 0 ∨ n ^ 2 % 7 = 1 ∨ n ^ 2 % 7 = 2 ∨ n ^ 2 % 7 = 4 := by
    have h : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
    rcases h with h | h | h | h | h | h | h <;> simp [pow_succ, Int.mul_emod, h]
  generalize n ^ 2 = a at *
  omega

theorem dvd_sum_range_of_odd (n : ℕ) (h : Odd n) : n ∣ ∑ i ∈ Finset.range n, i := by
  obtain ⟨k, hk⟩ := h
  subst hk
  have h1 := Finset.sum_range_id_mul_two (2 * k + 1)
  have h2 : (2 * k + 1) * (2 * k + 1 - 1) = (2 * k + 1) * k * 2 := by
    have : 2 * k + 1 - 1 = 2 * k := by omega
    rw [this]; ring
  rw [h2] at h1
  have h3 := Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2) h1
  rw [h3]
  exact Dvd.intro k rfl

theorem zmod_isSquare_neg_one_iff (p : ℕ) [Fact p.Prime] : IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3 := by
  first
    | exact ZMod.exists_sq_eq_neg_one_iff
    | exact ZMod.isSquare_neg_one_iff (by exact Fact.out)

end NumberTheory
