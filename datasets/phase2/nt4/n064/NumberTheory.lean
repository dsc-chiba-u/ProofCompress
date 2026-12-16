import Mathlib

namespace NumberTheory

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

theorem card_divisors_of_prime (p : ℕ) (hp : Nat.Prime p) : (Nat.divisors p).card = 2 := by
  rw [Nat.Prime.divisors hp]
  exact Finset.card_pair hp.one_lt.ne

theorem three_dvd_iff_three_dvd_digit_sum (n : ℕ) : 3 ∣ n ↔ 3 ∣ (Nat.digits 10 n).sum := by
  first
    | exact Nat.three_dvd_iff n
    | exact (Nat.ModEq.dvd_iff (Nat.modEq_three_digits_sum n) (dvd_refl 3))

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

theorem gcd_self_add_two_dvd_two (n : ℕ) : Nat.gcd n (n + 2) ∣ 2 := by
  exact (Nat.dvd_add_right (Nat.gcd_dvd_left n (n+2))).mp (Nat.gcd_dvd_right n (n+2))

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

theorem totient_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Nat.totient (p * q) = (p - 1) * (q - 1) := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr h), Nat.totient_prime hp, Nat.totient_prime hq]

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

theorem eight_dvd_odd_sq_sub_one (n : ℤ) (h : Odd n) : 8 ∣ n ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := h
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · exact ⟨2*m^2 + m, by ring⟩
  · exact ⟨2*m^2 + 3*m + 1, by ring⟩

theorem prime_dvd_sq_add_one_mod_four_ne_three (p n : ℕ) (hp : Nat.Prime p) (h : p ∣ n ^ 2 + 1) : p % 4 ≠ 3 := by
  haveI := Fact.mk hp
  rw [← ZMod.exists_sq_eq_neg_one_iff]
  refine ⟨(n : ZMod p), ?_⟩
  have h2 : ((n ^ 2 + 1 : ℕ) : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p _).mpr h
  push_cast at h2
  linear_combination (-1 : ZMod p) * h2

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

theorem card_primeFactors_prime_pow (p k : ℕ) (hp : Nat.Prime p) (hk : k ≠ 0) : (Nat.primeFactors (p ^ k)).card = 1 := by
  first
    | rw [Nat.primeFactors_prime_pow hk hp]; simp
    | rw [Nat.primeFactors_pow _ hk, hp.primeFactors]; simp

theorem squarefree_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Squarefree (p * q) := by
  have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr h
  first
    | exact Nat.squarefree_mul_iff.mpr ⟨hc, hp.squarefree, hq.squarefree⟩
    | exact (Nat.squarefree_mul hc).mpr ⟨hp.squarefree, hq.squarefree⟩

theorem nat_modeq_pow_self_of_prime (p a : ℕ) (hp : Nat.Prime p) : Nat.ModEq p (a ^ p) a := by
  haveI := Fact.mk hp
  first
    | exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [Nat.cast_pow]; exact ZMod.pow_card _)
    | exact (ZMod.eq_iff_modEq_nat _).mp (by rw [Nat.cast_pow]; exact ZMod.pow_card _)

theorem cube_mod_seven_cases (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  have h : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  have e : n ^ 3 = n * n * n := by ring
  rw [e]
  rcases h with h | h | h | h | h | h | h <;>
  · rw [Int.mul_emod, Int.mul_emod n n, h]
    norm_num

theorem not_five_dvd_sq_add_self_add_one (n : ℤ) : ¬ ((5 : ℤ) ∣ n ^ 2 + n + 1) := by
  intro h
  have h1 : (n ^ 2 + n + 1) % 5 = 0 := Int.emod_eq_zero_of_dvd h
  have h2 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h2 with h3 | h3 | h3 | h3 | h3 <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, h3] at h1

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

theorem not_prime_cube_add_one (n : ℕ) (h : 2 ≤ n) : ¬ Nat.Prime (n ^ 3 + 1) := by
  intro hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hd : (m + 1) + 1 ∣ (m + 1) ^ 3 + 1 := ⟨m ^ 2 + m + 1, by ring⟩
  rcases (Nat.Prime.eq_one_or_self_of_dvd hp _ hd) with h1 | h1
  · omega
  · have hm : 1 ≤ m := by omega
    nlinarith [sq_nonneg m, Nat.mul_le_mul hm hm, pow_pos (by omega : 0 < m) 3]

theorem not_exists_three_five_representation_seven : ¬ ∃ a b : ℕ, 7 = 3 * a + 5 * b := by
  rintro ⟨a, b, h⟩
  omega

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

theorem six_dvd_three_consecutive_product (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  rw [Nat.dvd_iff_mod_eq_zero]
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;>
    simp [h, Nat.mul_mod, Nat.add_mod]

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

theorem two_dvd_iff_four_dvd_sq (n : ℤ) : (2 : ℤ) ∣ n ↔ (4 : ℤ) ∣ n ^ 2 := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k^2, by ring⟩
  · intro h
    have h2 : (2:ℤ) ∣ n^2 := dvd_trans (by norm_num) h
    exact Int.prime_two.dvd_of_dvd_pow h2

theorem totient_two_mul_odd_prime (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : Nat.totient (2 * p) = p - 1 := by
  have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (fun e => h e.symm)
  rw [Nat.totient_mul hc, Nat.totient_two, Nat.totient_prime hp, one_mul]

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

theorem twenty_five_dvd_iff_twenty_five_dvd_mod_hundred (n : ℕ) : 25 ∣ n ↔ 25 ∣ n % 100 := by
  omega

end NumberTheory
