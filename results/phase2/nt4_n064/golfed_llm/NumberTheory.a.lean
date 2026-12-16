import Mathlib

namespace NumberTheory

theorem coprime_add_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a + b) (a * b) := Nat.Coprime.mul_right (Nat.coprime_self_add_left.mpr h.symm) (Nat.coprime_add_self_left.mpr h)

theorem gcd_add_mul_right_eq (a b k : ℕ) : Nat.gcd (a + k * b) b = Nat.gcd a b := by simp

theorem int_gcd_eq_of_modeq (a b : ℤ) (n : ℕ) (h : Int.ModEq (n : ℤ) a b) : Int.gcd a n = Int.gcd b n := by
  have key : ∀ x y : ℤ, (n:ℤ) ∣ y - x → Int.gcd x n ∣ Int.gcd y n := by
    intro x y hd
    have h1 : ((Int.gcd x n : ℕ):ℤ) ∣ x := Int.gcd_dvd_left ..
    have h2 : ((Int.gcd x n : ℕ):ℤ) ∣ n := Int.gcd_dvd_right ..
    have h3 : ((Int.gcd x n : ℕ):ℤ) ∣ y := by simpa using dvd_add h1 (h2.trans hd)
    exact Int.natCast_dvd_natCast.mp (by first | exact Int.dvd_gcd h3 h2 | exact Int.dvd_coe_gcd h3 h2)
  exact Nat.dvd_antisymm (key a b (Int.modEq_iff_dvd.mp h)) (key b a (Int.modEq_iff_dvd.mp h.symm))

theorem int_bezout_exists (a b : ℤ) : ∃ x y : ℤ, (Int.gcd a b : ℤ) = a * x + b * y := ⟨_, _, Int.gcd_eq_gcd_ab a b⟩

theorem card_divisors_of_prime (p : ℕ) (hp : Nat.Prime p) : (Nat.divisors p).card = 2 := hp.divisors ▸ Finset.card_pair hp.one_lt.ne

theorem three_dvd_iff_three_dvd_digit_sum (n : ℕ) : 3 ∣ n ↔ 3 ∣ (Nat.digits 10 n).sum := Nat.three_dvd_iff n

theorem distinct_primes_coprime (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 h

theorem sum_three_cubes_mod_nine (x y z : ℤ) : (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 4 ∧ (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 5 := by
  have h : ∀ a : ℤ, a^3 % 9 = 0 ∨ a^3 % 9 = 1 ∨ a^3 % 9 = 8 := by
    intro a
    obtain h|h|h|h|h|h|h|h|h : a % 9 = 0 ∨ a % 9 = 1 ∨ a % 9 = 2 ∨ a % 9 = 3 ∨ a % 9 = 4 ∨ a % 9 = 5 ∨ a % 9 = 6 ∨ a % 9 = 7 ∨ a % 9 = 8 := by omega
    all_goals simp [pow_succ, Int.mul_emod, h]
  have hx := h x
  have hy := h y
  have hz := h z
  generalize x^3 = a at *
  generalize y^3 = b at *
  generalize z^3 = c at *
  omega

theorem three_dvd_pythagorean_leg_product (x y z : ℤ) (h : x ^ 2 + y ^ 2 = z ^ 2) : 3 ∣ x * y := by
  have h1 : (x*x + y*y) % 3 = (z*z) % 3 := by rw [← sq, ← sq, ← sq, h]
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  have hz : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
  rw [Int.add_emod, Int.mul_emod x x, Int.mul_emod y y, Int.mul_emod z z] at h1
  rw [Int.dvd_iff_emod_eq_zero, Int.mul_emod]
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rcases hz with hz | hz | hz <;>
    simp [hx, hy, hz] at h1 ⊢

theorem not_three_dvd_sq_add_one (n : ℤ) : ¬ ((3 : ℤ) ∣ n ^ 2 + 1) := by
  intro h
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 h
  push_cast at this
  generalize (n : ZMod 3) = x at this
  revert x
  decide

theorem gcd_self_add_eq_gcd (n k : ℕ) : Nat.gcd n (n + k) = Nat.gcd n k :=
  Nat.gcd_self_add_right n k

theorem gcd_self_add_two_dvd_two (n : ℕ) : Nat.gcd n (n + 2) ∣ 2 := by
  rw [gcd_self_add_eq_gcd]; exact Nat.gcd_dvd_right _ _

theorem coprime_factorial_add_one_of_le (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) : Nat.Coprime (Nat.factorial n + 1) k := Nat.dvd_one.mp ((Nat.dvd_add_right ((Nat.gcd_dvd_right _ _).trans (Nat.dvd_factorial hk hkn))).mp (Nat.gcd_dvd_left _ _))

theorem linear_congruence_solvable_of_gcd_dvd (a b : ℤ) (n : ℕ) (h : (Int.gcd a (n : ℤ) : ℤ) ∣ b) : ∃ x : ℤ, Int.ModEq (n : ℤ) (a * x) b := by
  obtain ⟨k, hk⟩ := h
  exact ⟨Int.gcdA a n * k, Int.modEq_iff_dvd.2 ⟨Int.gcdB a n * k, by linear_combination hk + k * Int.gcd_eq_gcd_ab a n⟩⟩

theorem card_divisors_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : (Nat.divisors (p * q)).card = 4 := by
  rw [((Nat.coprime_primes hp hq).2 h).card_divisors_mul, hp.divisors, hq.divisors,
    Finset.card_pair hp.one_lt.ne, Finset.card_pair hq.one_lt.ne]

theorem card_divisors_prime_pow (p k : ℕ) (hp : Nat.Prime p) : (Nat.divisors (p ^ k)).card = k + 1 := by simp [Nat.divisors_prime_pow hp]

theorem divisors_prime_sq (p : ℕ) (hp : Nat.Prime p) : Nat.divisors (p ^ 2) = {1, p, p ^ 2} := by
  ext
  simp only [hp.divisors_sq, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem totient_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Nat.totient (p * q) = (p - 1) * (q - 1) := by
  simp [Nat.totient_mul ((Nat.coprime_primes hp hq).2 h), Nat.totient_prime, *]

theorem prime_triple_p_add_two_add_four_eq_three (p : ℕ) (h1 : Nat.Prime p) (h2 : Nat.Prime (p + 2)) (h3 : Nat.Prime (p + 4)) : p = 3 := by
  have := h1.eq_one_or_self_of_dvd 3
  have := h2.eq_one_or_self_of_dvd 3
  have := h3.eq_one_or_self_of_dvd 3
  have := h1.two_le
  omega

theorem prime_sq_sub_sq_imp_succ (a b : ℕ) (h : b < a) (hp : Nat.Prime (a ^ 2 - b ^ 2)) : a = b + 1 := by
  rw [Nat.sq_sub_sq] at hp
  rcases Nat.prime_mul_iff.mp hp with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega

theorem prime_dvd_sq_sub_sq_int (p : ℕ) (a b : ℤ) (hp : Nat.Prime p) (h : (p : ℤ) ∣ a ^ 2 - b ^ 2) : (p : ℤ) ∣ a - b ∨ (p : ℤ) ∣ a + b := (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd (by convert h using 1; ring)

theorem eight_dvd_odd_sq_sub_one (n : ℤ) (h : Odd n) : 8 ∣ n ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self k
  exact ⟨m, by linear_combination 4 * hm⟩

theorem prime_dvd_sq_add_one_mod_four_ne_three (p n : ℕ) (hp : Nat.Prime p) (h : p ∣ n ^ 2 + 1) : p % 4 ≠ 3 := by
  haveI := Fact.mk hp
  rw [← ZMod.exists_sq_eq_neg_one_iff]
  have h2 : ((n ^ 2 + 1 : ℕ) : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p _).mpr h
  push_cast at h2
  exact ⟨n, by linear_combination -h2⟩

theorem add_pow_prime_int_modeq (p : ℕ) (a b : ℤ) (hp : Nat.Prime p) : Int.ModEq (p : ℤ) ((a + b) ^ p) (a ^ p + b ^ p) := by
  have := Fact.mk hp
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  exact add_pow_char _ _ _

theorem dvd_sum_range_of_odd (n : ℕ) (h : Odd n) : n ∣ ∑ i ∈ Finset.range n, i := by
  obtain ⟨k, rfl⟩ := h
  rw [Finset.sum_range_id, Nat.add_sub_cancel, mul_left_comm, Nat.mul_div_cancel_left _ two_pos]
  exact dvd_mul_right _ _

theorem not_seven_dvd_two_pow_add_one (n : ℕ) : ¬ 7 ∣ 2 ^ n + 1 := by
  have h : ∀ n : ℕ, 2 ^ n % 7 = 1 ∨ 2 ^ n % 7 = 2 ∨ 2 ^ n % 7 = 4 := by
    intro n
    induction n <;> simp [pow_succ] <;> omega
  have := h n
  omega

theorem prime_seven_nine_one_nine : Nat.Prime 7919 := by
  norm_num

theorem card_primeFactors_prime_pow (p k : ℕ) (hp : Nat.Prime p) (hk : k ≠ 0) : (Nat.primeFactors (p ^ k)).card = 1 := by simp [Nat.primeFactors_prime_pow hk hp]

theorem squarefree_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Squarefree (p * q) := Nat.squarefree_mul_iff.mpr ⟨(Nat.coprime_primes hp hq).mpr h, hp.squarefree, hq.squarefree⟩

theorem nat_modeq_pow_self_of_prime (p a : ℕ) (hp : Nat.Prime p) : Nat.ModEq p (a ^ p) a := by
  haveI := Fact.mk hp
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [Nat.cast_pow]; exact ZMod.pow_card _)

theorem cube_mod_seven_cases (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  rcases (by omega : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6) with h | h | h | h | h | h | h <;>
  rw [pow_succ, pow_two, Int.mul_emod, Int.mul_emod n n, h] <;> norm_num

theorem not_five_dvd_sq_add_self_add_one (n : ℤ) : ¬ ((5 : ℤ) ∣ n ^ 2 + n + 1) := by
  rw [Int.dvd_iff_emod_eq_zero]
  have : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases this with h | h | h | h | h <;> simp [pow_two, Int.add_emod, Int.mul_emod, h]

theorem totient_thirty_six : Nat.totient 36 = 12 := by decide

theorem three_pow_hundred_mod_seven : (3 : ℕ) ^ 100 % 7 = 4 := rfl

theorem not_prime_pow_add_one_of_odd_gen (x k : ℕ) (hk : Odd k) (hx : 1 < x) (h : 1 < k) :
    ¬ Nat.Prime (x ^ k + 1) := by
  intro hp
  have : x < x ^ k := by simpa using Nat.pow_lt_pow_right hx h
  have := hp.eq_one_or_self_of_dvd (x + 1) (by simpa using Odd.nat_add_dvd_pow_add_pow x 1 hk)
  omega

theorem not_prime_cube_add_one (n : ℕ) (h : 2 ≤ n) : ¬ Nat.Prime (n ^ 3 + 1) := not_prime_pow_add_one_of_odd_gen n 3 (by decide) h (by norm_num)

theorem not_exists_three_five_representation_seven : ¬ ∃ a b : ℕ, 7 = 3 * a + 5 * b := by
  rintro ⟨a, b, h⟩
  omega

theorem not_prime_mul_of_two_le (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) : ¬ Nat.Prime (a * b) := Nat.not_prime_mul (by omega) (by omega)

theorem coprime_sq_succ_sq (n : ℕ) : Nat.Coprime (n ^ 2) ((n + 1) ^ 2) := Nat.Coprime.pow 2 2 (by simp)

theorem exists_sq_sub_sq_of_odd (n : ℤ) (h : Odd n) : ∃ a b : ℤ, n = a ^ 2 - b ^ 2 := by obtain ⟨k, rfl⟩ := h; exact ⟨k + 1, k, by ring⟩

theorem prime_sum_two_squares_of_mod_four_eq_one (p : ℕ) (hp : Nat.Prime p) (h : p % 4 = 1) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := @Nat.Prime.sq_add_sq _ ⟨hp⟩ (by omega)

theorem zmod_isSquare_neg_one_iff (p : ℕ) [Fact p.Prime] : IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff

theorem nat_lcm_eq_mul_iff_coprime (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : Nat.lcm a b = a * b ↔ Nat.Coprime a b := ⟨fun h => Nat.eq_of_mul_eq_mul_right (Nat.mul_pos ha hb) (by rw [one_mul]; simpa only [h] using Nat.gcd_mul_lcm a b), Nat.Coprime.lcm_eq_mul⟩

theorem coprime_two_pow_add_one_two_pow_sub_one (n : ℕ) (hn : 1 ≤ n) : Nat.Coprime (2 ^ n + 1) (2 ^ n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 := Nat.one_le_two_pow (n := k)
  rw [pow_succ]
  show Nat.gcd _ _ = 1
  rw [show 2 ^ k * 2 + 1 = (2 ^ k * 2 - 1) + 2 by omega, Nat.gcd_comm, gcd_self_add_eq_gcd]
  exact Nat.coprime_two_right.2 ⟨2 ^ k - 1, by omega⟩

theorem totient_even_of_two_lt (n : ℕ) (h : 2 < n) : Even (Nat.totient n) := Nat.totient_even h

theorem not_prime_two_pow_add_one_of_odd (n : ℕ) (hodd : Odd n) (h : 1 < n) : ¬ Nat.Prime (2 ^ n + 1) := not_prime_pow_add_one_of_odd_gen 2 n hodd one_lt_two h

theorem prime_succ_prime_imp_eq_two (p : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime (p + 1)) : p = 2 := by
  have := hp.two_le
  have := hq.eq_two_or_odd
  have := hp.eq_two_or_odd
  omega

theorem six_dvd_three_consecutive_product (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  simpa [Nat.descFactorial, Nat.factorial, mul_assoc] using Nat.factorial_dvd_descFactorial (n+2) 3

theorem int_gcd_neg_forty_eight_eighteen : Int.gcd (-48) 18 = 6 := by norm_num

theorem five_pow_hundred_mod_thirteen : (5 : ℕ) ^ 100 % 13 = 1 := rfl

theorem coprime_two_mul_add_one_self (n : ℕ) : Nat.Coprime (2 * n + 1) n := by simp

theorem gcd_mul_of_coprime_left (a b c : ℕ) (h : Nat.Coprime a b) : Nat.gcd a (b * c) = Nat.gcd a c := h.symm.gcd_mul_left_cancel_right c

theorem lcm_odd_self_add_two (n : ℕ) (h : Odd n) : Nat.lcm n (n + 2) = n * (n + 2) := Nat.Coprime.lcm_eq_mul (by
  show Nat.gcd _ _ = 1
  rw [gcd_self_add_eq_gcd]
  exact Nat.coprime_two_right.2 h)

theorem not_seven_dvd_sq_add_one (n : ℤ) : ¬ ((7 : ℤ) ∣ n ^ 2 + 1) := by
  intro h
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).2 h
  push_cast at this
  generalize (n : ZMod 7) = x at this
  revert x
  decide

theorem two_dvd_both_of_four_dvd_sum_two_squares (x y : ℤ) (h : (4 : ℤ) ∣ x ^ 2 + y ^ 2) : (2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨a, rfl | rfl⟩ := Int.even_or_odd' x <;>
  obtain ⟨b, rfl | rfl⟩ := Int.even_or_odd' y
  · exact ⟨⟨a, rfl⟩, b, rfl⟩
  all_goals exfalso; ring_nf at hc; omega

theorem two_dvd_iff_four_dvd_sq (n : ℤ) : (2 : ℤ) ∣ n ↔ (4 : ℤ) ∣ n ^ 2 := ⟨fun ⟨k, h⟩ => ⟨k^2, by subst h; ring⟩, fun h => Int.prime_two.dvd_of_dvd_pow (dvd_trans (by norm_num) h)⟩

theorem totient_two_mul_odd_prime (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : Nat.totient (2 * p) = p - 1 := by
  rw [Nat.totient_mul ((Nat.coprime_primes Nat.prime_two hp).2 h.symm), Nat.totient_two, Nat.totient_prime hp, one_mul]

theorem prime_dvd_choose_prime_self (p k : ℕ) (hp : Nat.Prime p) (hk0 : 0 < k) (hkp : k < p) : p ∣ Nat.choose p k := hp.dvd_choose_self hk0.ne' hkp

theorem gcd_two_mul_two_mul_add_two (n : ℕ) : Nat.gcd (2 * n) (2 * n + 2) = 2 := by
  rw [gcd_self_add_eq_gcd]
  exact Nat.gcd_eq_right (dvd_mul_right 2 n)

theorem three_dvd_odd_step_triple_product (n : ℕ) : 3 ∣ n * (n + 2) * (n + 4) := by
  apply Nat.dvd_of_mod_eq_zero
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem prime_two_pow_thirteen_sub_one_and_not_prime_two_pow_nine_sub_one : Nat.Prime (2 ^ 13 - 1) ∧ ¬ Nat.Prime (2 ^ 9 - 1) := by norm_num

theorem gcd_one_zero_seven_one_four_six_two : Nat.gcd 1071 462 = 21 := rfl

theorem twenty_five_dvd_iff_twenty_five_dvd_mod_hundred (n : ℕ) : 25 ∣ n ↔ 25 ∣ n % 100 := by
  omega

end NumberTheory
