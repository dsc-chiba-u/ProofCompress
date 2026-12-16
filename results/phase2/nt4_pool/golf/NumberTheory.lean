import Mathlib

namespace NumberTheory

theorem six_dvd_n_succ_n_two_n_succ (n : ℕ) : 6 ∣ n * (n + 1) * (2 * n + 1) := by
  apply Nat.dvd_of_mod_eq_zero
  rcases (by omega : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5) with h|h|h|h|h|h <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem ten_dvd_fifth_power_sub_self (n : ℤ) : 10 ∣ n ^ 5 - n := by
  have h : ((n ^ 5 - n : ℤ) : ZMod 10) = 0 := by
    push_cast
    exact (by decide : ∀ x : ZMod 10, x ^ 5 - x = 0) _
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 10).mp h

theorem sq_mod_four_zero_or_one (n : ℤ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  rw [pow_two, Int.mul_emod]
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h <;> simp [h]

theorem odd_sq_mod_eight (n : ℤ) (h : Odd n) : n ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := h
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩ <;> ring_nf <;> omega

theorem cube_mod_nine_cases (n : ℤ) : n ^ 3 % 9 = 0 ∨ n ^ 3 % 9 = 1 ∨ n ^ 3 % 9 = 8 := by
  have h : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 6 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
  rcases h with h|h|h|h|h|h|h|h|h <;> simp [pow_succ, Int.mul_emod, h]

theorem sum_two_squares_ne_four_mul_add_three (x y k : ℤ) : x ^ 2 + y ^ 2 ≠ 4 * k + 3 := by
  intro h
  have := congrArg (Int.cast : ℤ → ZMod 4) h
  push_cast at this
  generalize (x : ZMod 4) = a at this
  generalize (y : ZMod 4) = b at this
  generalize (k : ZMod 4) = c at this
  revert a b c
  decide

theorem sq_ne_three_mul_sq_add_two (x y : ℤ) : x ^ 2 ≠ 3 * y ^ 2 + 2 := by
  intro h
  have h2 : x^2 % 3 = ((x%3)*(x%3)) % 3 := by rw [pow_two, Int.mul_emod]
  rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with hx | hx | hx <;> rw [hx] at h2 <;> omega

theorem prime_mod_six_of_gt_three (p : ℕ) (hp : Nat.Prime p) (h : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have := hp.eq_one_or_self_of_dvd 2
  have := hp.eq_one_or_self_of_dvd 3
  omega

theorem prime_sq_mod_24_of_gt_three (p : ℕ) (hp : Nat.Prime p) (h : 3 < p) : p ^ 2 % 24 = 1 := by
  have h2 := hp.eq_one_or_self_of_dvd 2
  have h3 := hp.eq_one_or_self_of_dvd 3
  have : p % 24 < 24 := Nat.mod_lt _ (by norm_num)
  rw [Nat.pow_mod]
  interval_cases hr : p % 24 <;> first | omega | simp_all

theorem coprime_consecutive_odd_numbers (n : ℕ) : Nat.Coprime (2 * n + 1) (2 * n + 3) := by
  rw [show 2*n+3 = 2 + (2*n+1) by ring, Nat.coprime_add_self_right]
  first
    | exact Nat.coprime_two_right.2 (odd_two_mul_add_one n)
    | simp [Nat.coprime_two_right]

theorem coprime_add_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a + b) (a * b) := Nat.Coprime.mul_right (Nat.coprime_self_add_left.mpr h.symm) (Nat.coprime_add_self_left.mpr h)

theorem gcd_add_mul_right_eq (a b k : ℕ) : Nat.gcd (a + k * b) b = Nat.gcd a b := by simp

theorem int_gcd_add_self_right (a b : ℤ) : Int.gcd a (a + b) = Int.gcd a b := Int.gcd_self_add_right a b

theorem int_gcd_eq_of_modeq (a b : ℤ) (n : ℕ) (h : Int.ModEq (n : ℤ) a b) : Int.gcd a n = Int.gcd b n := by
  have key : ∀ x y : ℤ, (n:ℤ) ∣ y - x → Int.gcd x n ∣ Int.gcd y n := by
    intro x y hd
    have h1 : ((Int.gcd x n : ℕ):ℤ) ∣ x := Int.gcd_dvd_left ..
    have h2 : ((Int.gcd x n : ℕ):ℤ) ∣ n := Int.gcd_dvd_right ..
    have h3 : ((Int.gcd x n : ℕ):ℤ) ∣ y := by simpa using dvd_add h1 (h2.trans hd)
    exact Int.natCast_dvd_natCast.mp (by first | exact Int.dvd_gcd h3 h2 | exact Int.dvd_coe_gcd h3 h2)
  exact Nat.dvd_antisymm (key a b (Int.modEq_iff_dvd.mp h)) (key b a (Int.modEq_iff_dvd.mp h.symm))

theorem int_bezout_exists (a b : ℤ) : ∃ x y : ℤ, (Int.gcd a b : ℤ) = a * x + b * y := ⟨_, _, Int.gcd_eq_gcd_ab a b⟩

theorem modeq_mul_of_coprime_moduli (m n a b : ℕ) (h : Nat.Coprime m n) (hm : Nat.ModEq m a b) (hn : Nat.ModEq n a b) : Nat.ModEq (m * n) a b := (Nat.modEq_and_modEq_iff_modEq_mul h).1 ⟨hm, hn⟩

theorem exists_inverse_mod_of_coprime (a n : ℕ) (h : Nat.Coprime a n) : ∃ x : ℕ, Nat.ModEq n (a * x) 1 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h' : Nat.gcd a 0 = 1 := h
    simp at h'
    subst h'
    exact ⟨1, by simp [Nat.ModEq]⟩
  · have key := Nat.gcd_eq_gcd_ab a n
    rw [Nat.Coprime.gcd_eq_one h] at key
    push_cast at key
    obtain ⟨x, hx⟩ : ∃ x : ℕ, (x : ℤ) = Nat.gcdA a n % (n : ℤ) :=
      ⟨(Nat.gcdA a n % (n : ℤ)).toNat,
        Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))⟩
    refine ⟨x, ?_⟩
    rw [Nat.modEq_iff_dvd]
    push_cast
    rw [hx, Int.emod_def]
    refine ⟨Nat.gcdB a n + a * (Nat.gcdA a n / n), ?_⟩
    linear_combination key

theorem int_dvd_antisymm_up_to_sign (a b : ℤ) (h1 : a ∣ b) (h2 : b ∣ a) : a = b ∨ a = -b := by
  exact Int.natAbs_eq_natAbs_iff.mp (Int.natAbs_eq_of_dvd_dvd h1 h2)

theorem gcd_two_pow_sub_one (a b : ℕ) : Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ (Nat.gcd a b) - 1 := Nat.pow_sub_one_gcd_pow_sub_one 2 a b

theorem prime_exponent_of_prime_two_pow_sub_one (n : ℕ) (h : Nat.Prime (2 ^ n - 1)) : Nat.Prime n := (Nat.prime_of_pow_sub_one_prime (by rintro rfl; norm_num at h) h).2

theorem add_dvd_odd_pow_add_pow (a b : ℤ) (n : ℕ) : a + b ∣ a ^ (2 * n + 1) + b ^ (2 * n + 1) := Odd.add_dvd_pow_add_pow a b (odd_two_mul_add_one n)

theorem nine_dvd_ten_pow_sub_one (n : ℕ) : 9 ∣ 10 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    omega

theorem card_divisors_of_prime (p : ℕ) (hp : Nat.Prime p) : (Nat.divisors p).card = 2 := hp.divisors ▸ Finset.card_pair hp.one_lt.ne

theorem sum_divisors_prime_pow_eq_geom_sum (p k : ℕ) (hp : Nat.Prime p) : ∑ d ∈ Nat.divisors (p ^ k), d = ∑ i ∈ Finset.range (k + 1), p ^ i := Nat.sum_divisors_prime_pow hp

theorem totient_prime_sq (p : ℕ) (hp : Nat.Prime p) : Nat.totient (p ^ 2) = p * (p - 1) := by
  rw [Nat.totient_prime_pow_succ hp, pow_one]

theorem prime_dvd_factorial_add_one_gt (p n : ℕ) (hp : Nat.Prime p) (h : p ∣ Nat.factorial n + 1) : n < p := by
  by_contra hn
  exact hp.not_dvd_one ((Nat.dvd_add_right (Nat.dvd_factorial hp.pos (not_lt.mp hn))).mp h)

theorem prime_sq_sub_one_forces_two (n : ℕ) (h2 : 2 ≤ n) (h : Nat.Prime (n ^ 2 - 1)) : n = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e : (m+2)^2 - 1 = (m+1)*(m+3) := by
    have : (m+2)^2 = (m+1)*(m+3)+1 := by ring
    omega
  rw [e] at h
  rcases Nat.prime_mul_iff.mp h with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega

theorem sq_modeq_one_prime_cases (p : ℕ) (a : ℤ) (hp : Nat.Prime p) (h : Int.ModEq (p : ℤ) (a ^ 2) 1) : Int.ModEq (p : ℤ) a 1 ∨ Int.ModEq (p : ℤ) a (-1) := by
  exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd (show (p:ℤ) ∣ (a-1)*(a-(-1)) by convert Int.modEq_iff_dvd.mp h.symm using 1; ring)).imp (fun h => (Int.modEq_iff_dvd.mpr h).symm) fun h => (Int.modEq_iff_dvd.mpr h).symm

theorem add_pow_prime_modeq (p a b : ℕ) (hp : Nat.Prime p) : Nat.ModEq p ((a + b) ^ p) (a ^ p + b ^ p) := by
  have := Fact.mk hp
  apply (ZMod.natCast_eq_natCast_iff _ _ _).1
  push_cast
  first
    | exact add_pow_char _ _
    | exact add_pow_char _ _ _

theorem prime_dvd_pow_sub_self_int (p : ℕ) (a : ℤ) (hp : Nat.Prime p) : (p : ℤ) ∣ a ^ p - a := by
  haveI := Fact.mk hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [ZMod.pow_card]

theorem wilson_int_modeq (p : ℕ) (hp : Nat.Prime p) : Int.ModEq (p : ℤ) (Nat.factorial (p - 1) : ℤ) (-1) := by
  haveI := Fact.mk hp
  apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
  simpa using ZMod.wilsons_lemma (p := p)

theorem three_dvd_iff_three_dvd_digit_sum (n : ℕ) : 3 ∣ n ↔ 3 ∣ (Nat.digits 10 n).sum := Nat.three_dvd_iff n

theorem divisors_of_twelve : Nat.divisors 12 = {1, 2, 3, 4, 6, 12} := by decide

theorem prime_dvd_prime_imp_eq (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ∣ q) : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).1 h

theorem factorization_prime_pow_self (p k : ℕ) (hp : Nat.Prime p) : (p ^ k).factorization p = k := by simp [hp.factorization_self]

theorem even_sq_add_self (n : ℕ) : Even (n ^ 2 + n) := by simp [Nat.even_add, Nat.even_pow]

theorem gcd_mul_dvd_mul_gcd (a b c : ℕ) : Nat.gcd (a * b) c ∣ Nat.gcd a c * Nat.gcd b c := by
  rw [← Nat.gcd_mul_right]
  exact Nat.dvd_gcd (by rw [← Nat.gcd_mul_left]; exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left c a))) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_right _ _))

theorem gcd_dvd_lcm (a b : ℕ) : Nat.gcd a b ∣ Nat.lcm a b := (Nat.gcd_dvd_left a b).trans (Nat.dvd_lcm_left a b)

theorem fermat_little_int_modeq (p : ℕ) (a : ℤ) (hp : Nat.Prime p) (h : ¬ (p : ℤ) ∣ a) : Int.ModEq (p : ℤ) (a ^ (p - 1)) 1 := Int.ModEq.pow_card_sub_one_eq_one hp ((Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd.mpr h).symm

theorem dvd_pow_totient_sub_one (a n : ℕ) (h : Nat.Coprime a n) : n ∣ a ^ Nat.totient n - 1 := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (Nat.ModEq.pow_totient h))

theorem prime_gt_two_odd (p : ℕ) (hp : Nat.Prime p) (h : 2 < p) : Odd p := hp.odd_of_ne_two h.ne'

theorem prime_pow_dvd_pow_of_dvd_pow (p a n : ℕ) (hp : Nat.Prime p) (h : p ∣ a ^ n) : p ^ n ∣ a ^ n := pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) n

theorem modeq_cancel_left_of_coprime (a b c n : ℕ) (h : Nat.Coprime a n) (hmod : Nat.ModEq n (a * b) (a * c)) : Nat.ModEq n b c := Nat.ModEq.cancel_left_of_coprime h.symm hmod

theorem coprime_sq_cube_of_coprime (a b : ℕ) (h : Nat.gcd a b = 1) : Nat.gcd (a ^ 2) (b ^ 3) = 1 := Nat.Coprime.pow 2 3 h

theorem dvd_of_sq_dvd_sq_nat (a b : ℕ) (h : a ^ 2 ∣ b ^ 2) : a ∣ b := (Nat.pow_dvd_pow_iff two_ne_zero).1 h

theorem prime_not_dvd_both_consecutive (p n : ℕ) (hp : Nat.Prime p) : ¬ (p ∣ n ∧ p ∣ n + 1) := fun ⟨h1, h2⟩ => hp.not_dvd_one ((Nat.dvd_add_right h1).mp h2)

theorem distinct_primes_coprime (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 h

theorem sq_mod_three_zero_or_one (n : ℤ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  obtain h | h | h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  all_goals rw [sq, Int.mul_emod, h]; norm_num

theorem sq_mod_eight_cases (n : ℤ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  rw [pow_two, Int.mul_emod]
  have : n % 8 < 8 := by omega
  have : 0 ≤ n % 8 := by omega
  interval_cases n % 8 <;> omega

theorem fourth_power_mod_sixteen (n : ℤ) : n ^ 4 % 16 = 0 ∨ n ^ 4 % 16 = 1 := by
  have : n % 16 < 16 := by omega
  have : 0 ≤ n % 16 := by omega
  interval_cases h : n % 16 <;> simp [pow_succ, Int.mul_emod, h]

theorem fourth_power_mod_five (n : ℤ) : n ^ 4 % 5 = 0 ∨ n ^ 4 % 5 = 1 := by
  have h2 : n ^ 4 % 5 = (n % 5) ^ 4 % 5 := (Int.mod_modEq n 5).symm.pow 4
  rcases (by omega : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4) with h | h | h | h | h <;> simp [h2, h]

theorem forty_two_dvd_seventh_power_sub_self (n : ℤ) : 42 ∣ n ^ 7 - n := by
  have h : ∀ x : ZMod 42, x ^ 7 - x = 0 := by decide
  have h2 : ((n ^ 7 - n : ℤ) : ZMod 42) = 0 := by
    push_cast
    exact h _
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 42).mp h2

theorem twenty_four_dvd_four_consecutive (n : ℕ) : 24 ∣ n * (n + 1) * (n + 2) * (n + 3) := Nat.dvd_of_mod_eq_zero (by
  have := n.mod_lt (by norm_num : 24 > 0)
  interval_cases h : n % 24 <;> simp [Nat.mul_mod, Nat.add_mod, h])

theorem nine_dvd_sum_three_consecutive_cubes (n : ℕ) : 9 ∣ n ^ 3 + (n + 1) ^ 3 + (n + 2) ^ 3 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + n ^ 2 + 3 * n + 3, by linarith⟩

theorem sum_three_squares_ne_eight_mul_add_seven (x y z k : ℤ) : x ^ 2 + y ^ 2 + z ^ 2 ≠ 8 * k + 7 := by
  have key : ∀ t : ℤ, t ^ 2 % 8 = 0 ∨ t ^ 2 % 8 = 1 ∨ t ^ 2 % 8 = 4 := fun t => by
    have : 0 ≤ t % 8 := by omega
    have : t % 8 < 8 := by omega
    interval_cases h : t % 8 <;> simp [pow_two, Int.mul_emod, h]
  have := key x
  have := key y
  have := key z
  omega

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

theorem three_dvd_two_pow_add_one_of_odd (n : ℕ) (h : Odd n) : 3 ∣ 2 ^ n + 1 := by simpa using h.nat_add_dvd_pow_add_pow 2 1

theorem sixty_four_dvd_nine_pow_sub_eight_mul_sub_one (n : ℕ) : (64 : ℤ) ∣ 9 ^ n - 8 * (n : ℤ) - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    let ⟨m, hm⟩ := ih
    exact ⟨9 * m + k, by push_cast [pow_succ]; linarith⟩

theorem one_thirty_three_dvd_eleven_twelve_pow (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have := dvd_add (ih.mul_left 11) (dvd_mul_right 133 (12^(2*n+1)))
    ring_nf at this ⊢
    exact this

theorem ten_pow_modeq_neg_one_pow_mod_eleven (n : ℕ) : Int.ModEq 11 ((10 : ℤ) ^ n) ((-1) ^ n) := Int.ModEq.pow n (by decide)

theorem five_dvd_iff_last_digit_zero_or_five (n : ℕ) : 5 ∣ n ↔ n % 10 = 0 ∨ n % 10 = 5 := by
  omega

theorem gcd_self_add_two_dvd_two (n : ℕ) : Nat.gcd n (n + 2) ∣ 2 := (Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _)

theorem gcd_sq_add_one_succ_dvd_two (n : ℕ) : Nat.gcd (n ^ 2 + 1) (n + 1) ∣ 2 := by
  have h1 := Nat.gcd_dvd_left (n ^ 2 + 1) (n + 1)
  have h2 := Nat.gcd_dvd_right (n ^ 2 + 1) (n + 1)
  have h4 : Nat.gcd (n ^ 2 + 1) (n + 1) ∣ 2 * n := (Nat.dvd_add_right h1).mp
    (by rw [show n ^ 2 + 1 + 2 * n = (n + 1) * (n + 1) by ring]; exact h2.mul_right _)
  exact (Nat.dvd_add_right h4).mp
    (by rw [show 2 * n + 2 = 2 * (n + 1) by ring]; exact h2.mul_left 2)

theorem coprime_two_mul_add_one_nine_mul_add_four (n : ℕ) : Nat.Coprime (2 * n + 1) (9 * n + 4) := by
  have h1 := (Nat.gcd_dvd_left (2*n+1) (9*n+4)).mul_left 9
  have h2 := (Nat.gcd_dvd_right (2*n+1) (9*n+4)).mul_left 2
  rw [show 9 * (2 * n + 1) = 2 * (9 * n + 4) + 1 by ring] at h1
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h2).mp h1)

theorem coprime_self_sq_add_one (n : ℕ) : Nat.Coprime n (n ^ 2 + 1) := Nat.dvd_one.mp ((Nat.dvd_add_right ((Nat.gcd_dvd_left n (n^2+1)).pow two_ne_zero)).mp (Nat.gcd_dvd_right _ _))

theorem coprime_factorial_add_one_of_le (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) : Nat.Coprime (Nat.factorial n + 1) k := Nat.dvd_one.mp ((Nat.dvd_add_right ((Nat.gcd_dvd_right _ _).trans (Nat.dvd_factorial hk hkn))).mp (Nat.gcd_dvd_left _ _))

theorem int_gcd_add_mul_self_right (a b k : ℤ) : Int.gcd a (b + k * a) = Int.gcd a b := Int.gcd_add_mul_right_right a b k

theorem int_gcd_add_mul_eq_one_of_gcd_eq_one (a b : ℤ) (h : Int.gcd a b = 1) : Int.gcd (a + b) (a * b) = 1 := by
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr h
  exact Int.isCoprime_iff_gcd_eq_one.mp (IsCoprime.mul_right (⟨v, u-v, by linear_combination huv⟩ : IsCoprime (a+b) a) ⟨u, v-u, by linear_combination huv⟩)

theorem int_linear_diophantine_solvable_iff (a b c : ℤ) : (∃ x y : ℤ, a * x + b * y = c) ↔ (Int.gcd a b : ℤ) ∣ c := by
  constructor
  · rintro ⟨x, y, rfl⟩
    exact dvd_add ((Int.gcd_dvd_left ..).mul_right x) ((Int.gcd_dvd_right ..).mul_right y)
  · rintro ⟨k, rfl⟩
    exact ⟨Int.gcdA a b * k, Int.gcdB a b * k, by rw [Int.gcd_eq_gcd_ab]; ring⟩

theorem linear_congruence_solvable_of_gcd_dvd (a b : ℤ) (n : ℕ) (h : (Int.gcd a (n : ℤ) : ℤ) ∣ b) : ∃ x : ℤ, Int.ModEq (n : ℤ) (a * x) b := by
  obtain ⟨k, hk⟩ := h
  exact ⟨Int.gcdA a n * k, Int.modEq_iff_dvd.2 ⟨Int.gcdB a n * k, by linear_combination hk + k * Int.gcd_eq_gcd_ab a n⟩⟩

theorem int_modeq_lcm_of_modeq_both (a b : ℤ) (m n : ℕ) (h1 : Int.ModEq (m : ℤ) a b) (h2 : Int.ModEq (n : ℤ) a b) : Int.ModEq ((Nat.lcm m n : ℕ) : ℤ) a b := by
  have h1' : m ∣ (b - a).natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr (Int.modEq_iff_dvd.mp h1)
    simpa using this
  have h2' : n ∣ (b - a).natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr (Int.modEq_iff_dvd.mp h2)
    simpa using this
  rw [Int.modEq_iff_dvd]
  apply Int.natAbs_dvd_natAbs.mp
  simpa using Nat.lcm_dvd h1' h2'

theorem chinese_remainder_three_five_seven : ∃ x : ℕ, Nat.ModEq 3 x 2 ∧ Nat.ModEq 5 x 3 ∧ Nat.ModEq 7 x 2 := ⟨23, by decide⟩

theorem exists_three_five_representation (n : ℕ) (h : 8 ≤ n) : ∃ a b : ℕ, n = 3 * a + 5 * b := ⟨(n - 5 * (2 * n % 3)) / 3, 2 * n % 3, by omega⟩

theorem card_divisors_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : (Nat.divisors (p * q)).card = 4 := by
  rw [((Nat.coprime_primes hp hq).2 h).card_divisors_mul, hp.divisors, hq.divisors,
    Finset.card_pair hp.one_lt.ne, Finset.card_pair hq.one_lt.ne]

theorem card_divisors_prime_pow (p k : ℕ) (hp : Nat.Prime p) : (Nat.divisors (p ^ k)).card = k + 1 := by simp [Nat.divisors_prime_pow hp]

theorem sum_divisors_prime (p : ℕ) (hp : Nat.Prime p) : ∑ d ∈ Nat.divisors p, d = p + 1 := hp.sum_divisors

theorem divisors_prime_sq (p : ℕ) (hp : Nat.Prime p) : Nat.divisors (p ^ 2) = {1, p, p ^ 2} := by
  ext
  simp only [hp.divisors_sq, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem card_divisors_thirty_six : (Nat.divisors 36).card = 9 := by rfl

theorem sum_proper_divisors_twenty_eight : ∑ d ∈ Nat.properDivisors 28, d = 28 := by decide

theorem totient_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Nat.totient (p * q) = (p - 1) * (q - 1) := by
  simp [Nat.totient_mul ((Nat.coprime_primes hp hq).2 h), Nat.totient_prime, *]

theorem totient_two_mul_of_odd (n : ℕ) (h : Odd n) : Nat.totient (2 * n) = Nat.totient n := by rw [Nat.totient_mul (Nat.coprime_two_left.2 h), Nat.totient_two, one_mul]

theorem prime_dvd_prime_pow_imp_eq (p q k : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ∣ q ^ k) : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)

theorem prime_mul_dvd_of_distinct_primes_dvd (p q n : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n) : p * q ∣ n := ((Nat.coprime_primes hp hq).2 hpq).mul_dvd_of_dvd_of_dvd hpn hqn

theorem prime_add_prime_odd_imp_two (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : Odd (p + q)) : p = 2 ∨ q = 2 := hp.eq_two_or_odd'.imp_right fun h1 => hq.eq_two_or_odd'.resolve_right fun h2 => Nat.not_even_iff_odd.2 h (h1.add_odd h2)

theorem prime_triple_p_add_two_add_four_eq_three (p : ℕ) (h1 : Nat.Prime p) (h2 : Nat.Prime (p + 2)) (h3 : Nat.Prime (p + 4)) : p = 3 := by
  have := h1.eq_one_or_self_of_dvd 3
  have := h2.eq_one_or_self_of_dvd 3
  have := h3.eq_one_or_self_of_dvd 3
  have := h1.two_le
  omega

theorem not_prime_pow_four_add_four (n : ℕ) (h : 2 ≤ n) : ¬ Nat.Prime (n ^ 4 + 4) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show (2 + m) ^ 4 + 4 = ((2 + m) ^ 2 + 2 * (2 + m) + 2) * (m ^ 2 + 2 * m + 2) by ring]
  exact Nat.not_prime_mul (Nat.ne_of_gt (by nlinarith)) (Nat.ne_of_gt (by nlinarith))

theorem prime_sq_sub_sq_imp_succ (a b : ℕ) (h : b < a) (hp : Nat.Prime (a ^ 2 - b ^ 2)) : a = b + 1 := by
  rw [Nat.sq_sub_sq] at hp
  rcases Nat.prime_mul_iff.mp hp with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega

theorem prime_dvd_sq_sub_sq_int (p : ℕ) (a b : ℤ) (hp : Nat.Prime p) (h : (p : ℤ) ∣ a ^ 2 - b ^ 2) : (p : ℤ) ∣ a - b ∨ (p : ℤ) ∣ a + b := (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd (by convert h using 1; ring)

theorem exists_prime_gt_le_factorial_add_one (n : ℕ) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ Nat.factorial n + 1 := by
  have hp := Nat.minFac_prime (n := n.factorial + 1) (by have := n.factorial_pos; omega)
  refine ⟨_, hp, ?_, Nat.minFac_le (by positivity)⟩
  by_contra h
  exact hp.not_dvd_one ((Nat.dvd_add_right (Nat.dvd_factorial hp.pos (not_lt.mp h))).mp (Nat.minFac_dvd _))

theorem pseudoprime_341_base_two : Nat.ModEq 341 (2 ^ 340) 1 ∧ ¬ Nat.Prime 341 := ⟨by rw [Nat.ModEq, show 340 = 10 * 34 from rfl, pow_mul, Nat.pow_mod]; norm_num, by norm_num⟩

theorem mersenne_eleven_composite_and_fermat_factor : ¬ Nat.Prime (2 ^ 11 - 1) ∧ 641 ∣ 2 ^ 32 + 1 := by norm_num

theorem three_dvd_cube_add_two_mul (n : ℕ) : 3 ∣ n ^ 3 + 2 * n := by
  apply Nat.dvd_of_mod_eq_zero
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;>
    simp [Nat.add_mod, Nat.pow_mod, Nat.mul_mod, h]

theorem five_dvd_fifth_power_sub_self (n : ℤ) : 5 ∣ n ^ 5 - n := by
  have h : ((n ^ 5 - n : ℤ) : ZMod 5) = 0 := by
    push_cast
    exact (by decide : ∀ x : ZMod 5, x ^ 5 - x = 0) _
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h

theorem eight_dvd_odd_sq_sub_one (n : ℤ) (h : Odd n) : 8 ∣ n ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self k
  exact ⟨m, by linear_combination 4 * hm⟩

theorem sq_mod_five_cases (n : ℤ) : n ^ 2 % 5 = 0 ∨ n ^ 2 % 5 = 1 ∨ n ^ 2 % 5 = 4 := by
  have h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h with h | h | h | h | h <;> simp [pow_two, Int.mul_emod, h]

theorem twelve_dvd_fourth_power_sub_sq (n : ℤ) : 12 ∣ n ^ 4 - n ^ 2 := by
  have h : ∀ x : ZMod 12, x ^ 4 - x ^ 2 = 0 := by decide
  have h2 : ((n ^ 4 - n ^ 2 : ℤ) : ZMod 12) = 0 := by
    push_cast
    exact h _
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp h2

theorem coprime_sq_add_self_add_one_succ (n : ℕ) : Nat.Coprime (n ^ 2 + n + 1) (n + 1) := by
  have h : n^2+n+1 = 1 + (n+1)*n := by ring
  rw [h]
  simp

theorem int_gcd_sub_self_left (a b : ℤ) : Int.gcd (a - b) b = Int.gcd a b := Nat.dvd_antisymm (Int.dvd_gcd ((dvd_sub_left (Int.gcd_dvd_right ..)).1 (Int.gcd_dvd_left ..)) (Int.gcd_dvd_right ..)) (Int.dvd_gcd (dvd_sub (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..)) (Int.gcd_dvd_right ..))

theorem int_gcd_add_sub_dvd_two (a b : ℤ) (h : Int.gcd a b = 1) : Int.gcd (a + b) (a - b) ∣ 2 := by
  have h1 : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ a + b := Int.gcd_dvd_left ..
  have h2 : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ a - b := Int.gcd_dvd_right ..
  have hb := Int.gcd_eq_gcd_ab a b
  rw [h, Nat.cast_one] at hb
  have e2 : (2:ℤ) = ((a+b)+(a-b)) * Int.gcdA a b + ((a+b)-(a-b)) * Int.gcdB a b := by
    linear_combination 2 * hb
  have key : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ 2 := by
    rw [e2]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_add h1 h2) _) (dvd_mul_of_dvd_left (dvd_sub h1 h2) _)
  exact_mod_cast key

theorem nat_lcm_pow_pow (a b n : ℕ) : Nat.lcm (a ^ n) (b ^ n) = (Nat.lcm a b) ^ n := by
  obtain ⟨a', b', hc, ha, hb⟩ := Nat.exists_coprime a b
  generalize Nat.gcd a b = g at ha hb
  subst ha hb
  simp only [mul_pow, Nat.lcm_mul_right, (hc.pow n n).lcm_eq_mul, hc.lcm_eq_mul]

theorem prime_sq_add_two_forces_three (p : ℕ) (hp : Nat.Prime p) (h : Nat.Prime (p ^ 2 + 2)) : p = 3 := by
  by_contra hne
  have h3 : ¬ 3 ∣ p := fun hd => hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
  have hdiv : 3 ∣ p^2+2 := by
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h1 | h1 <;> apply Nat.dvd_of_mod_eq_zero <;> norm_num [Nat.add_mod, Nat.pow_mod, h1]
  have h4 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h).mp hdiv
  nlinarith [hp.two_le]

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
  have h2 : ((n ^ 2 + 1 : ℕ) : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p _).mpr h
  push_cast at h2
  exact ⟨n, by linear_combination -h2⟩

theorem four_dvd_iff_four_dvd_mod_hundred (n : ℕ) : 4 ∣ n ↔ 4 ∣ n % 100 := by
  omega

theorem not_exists_six_mul_add_nine_mul_eq_one : ¬ ∃ x y : ℤ, 6 * x + 9 * y = 1 := by
  rintro ⟨x, y, h⟩
  omega

theorem exists_twelve_eighteen_combination_eq_six : ∃ x y : ℤ, 12 * x + 18 * y = 6 := ⟨-1, 1, rfl⟩

theorem sq_sub_sq_ne_four_mul_add_two (x y k : ℤ) : x ^ 2 - y ^ 2 ≠ 4 * k + 2 := by
  intro h
  rcases Int.even_or_odd x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
  rcases Int.even_or_odd y with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
  ring_nf at h <;> omega

theorem cube_add_cube_ne_nine_mul_add_four (x y k : ℤ) : x ^ 3 + y ^ 3 ≠ 9 * k + 4 := by
  intro h
  have cube : ∀ x : ℤ, x ^ 3 % 9 = 0 ∨ x ^ 3 % 9 = 1 ∨ x ^ 3 % 9 = 8 := by
    intro x
    have h : x % 9 = 0 ∨ x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 3 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨ x % 9 = 6 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
    rcases h with h | h | h | h | h | h | h | h | h <;>
      simp [pow_succ, Int.mul_emod, h]
  have := cube x
  have := cube y
  omega

theorem seven_dvd_both_of_seven_dvd_sum_two_squares (x y : ℤ) (h : (7 : ℤ) ∣ x ^ 2 + y ^ 2) : (7 : ℤ) ∣ x ∧ (7 : ℤ) ∣ y := by
  have key : ∀ a b : ZMod 7, a^2 + b^2 = 0 → a = 0 ∧ b = 0 := by decide
  have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (x^2 + y^2) 7).2 (by exact_mod_cast h)
  push_cast at h1
  simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using key _ _ h1

theorem sq_mod_three_eq_one_of_not_dvd (n : ℤ) (h : ¬ (3 : ℤ) ∣ n) : n ^ 2 % 3 = 1 := by
  rcases (by omega : n % 3 = 1 ∨ n % 3 = 2) with h1 | h1 <;> simp [pow_two, Int.mul_emod, h1]

theorem odd_sq_mod_sixteen (n : ℤ) (h : Odd n) : n ^ 2 % 16 = 1 ∨ n ^ 2 % 16 = 9 := by
  have := Int.odd_iff.mp h
  have h1 : n % 16 = 1 ∨ n % 16 = 3 ∨ n % 16 = 5 ∨ n % 16 = 7 ∨ n % 16 = 9 ∨ n % 16 = 11 ∨ n % 16 = 13 ∨ n % 16 = 15 := by omega
  rcases h1 with h | h | h | h | h | h | h | h <;> simp [pow_two, Int.mul_emod, h]

theorem odd_fourth_power_mod_sixteen (n : ℤ) (h : Odd n) : n ^ 4 % 16 = 1 := by
  have := Int.odd_iff.mp h
  rw [← ((Int.mod_modEq n 16).pow 4 : (n % 16) ^ 4 % 16 = n ^ 4 % 16)]
  have : n % 16 = 1 ∨ n % 16 = 3 ∨ n % 16 = 5 ∨ n % 16 = 7 ∨ n % 16 = 9 ∨ n % 16 = 11 ∨ n % 16 = 13 ∨ n % 16 = 15 := by
    omega
  rcases this with h | h | h | h | h | h | h | h <;> simp [h]

theorem twenty_four_dvd_sq_sub_one_of_coprime_six (n : ℤ) (h2 : ¬ (2 : ℤ) ∣ n) (h3 : ¬ (3 : ℤ) ∣ n) : (24 : ℤ) ∣ n ^ 2 - 1 := by
  have : 0 ≤ n % 24 := by omega
  have : n % 24 < 24 := by omega
  interval_cases h : n % 24 <;> first | omega | (apply Int.dvd_of_emod_eq_zero; rw [Int.sub_emod, pow_two, Int.mul_emod, h]; norm_num)

theorem add_pow_prime_int_modeq (p : ℕ) (a b : ℤ) (hp : Nat.Prime p) : Int.ModEq (p : ℤ) ((a + b) ^ p) (a ^ p + b ^ p) := by
  have := Fact.mk hp
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  exact add_pow_char _ _ _

theorem not_prime_factorial_add_of_two_le_le (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) : ¬ Nat.Prime (Nat.factorial n + k) := fun hp => by
  rcases hp.eq_one_or_self_of_dvd k (dvd_add (Nat.dvd_factorial (by omega) hkn) dvd_rfl) with h | h <;> have := n.factorial_pos <;> omega

theorem dvd_sum_range_of_odd (n : ℕ) (h : Odd n) : n ∣ ∑ i ∈ Finset.range n, i := by
  obtain ⟨k, rfl⟩ := h
  rw [Finset.sum_range_id, Nat.add_sub_cancel, mul_left_comm, Nat.mul_div_cancel_left _ two_pos]
  exact dvd_mul_right _ _

theorem int_modeq_inverse_unique (a x y n : ℤ) (hx : Int.ModEq n (a * x) 1) (hy : Int.ModEq n (a * y) 1) : Int.ModEq n x y := by
  calc x = x*1 := by ring
    _ ≡ x*(a*y) [ZMOD n] := (hy.mul_left x).symm
    _ = (a*x)*y := by ring
    _ ≡ 1*y [ZMOD n] := hx.mul_right y
    _ = y := by ring

theorem not_seven_dvd_two_pow_add_one (n : ℕ) : ¬ 7 ∣ 2 ^ n + 1 := by
  have h : ∀ n : ℕ, 2 ^ n % 7 = 1 ∨ 2 ^ n % 7 = 2 ∨ 2 ^ n % 7 = 4 := by
    intro n
    induction n <;> simp [pow_succ] <;> omega
  have := h n
  omega

theorem seven_dvd_three_pow_odd_add_two_pow (n : ℕ) : 7 ∣ 3 ^ (2 * n + 1) + 2 ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 3^(2*(n+1)+1) = 9 * 3^(2*n+1) by ring, show 2^(n+1+2) = 2 * 2^(n+2) by ring]
    omega

theorem odd_sq_add_self_add_one (n : ℕ) : Odd (n ^ 2 + n + 1) := by
  rw [show n ^ 2 + n = n * (n + 1) by ring]
  exact (Nat.even_mul_succ_self n).add_one

theorem not_prime_forty_sq_add_forty_add_forty_one : ¬ Nat.Prime (40 ^ 2 + 40 + 41) := by
  norm_num

theorem prime_seven_nine_one_nine : Nat.Prime 7919 := by
  norm_num

theorem sum_divisors_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : ∑ d ∈ Nat.divisors (p * q), d = (p + 1) * (q + 1) := by
  have h1 := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime ((Nat.coprime_primes hp hq).2 h)
  simp only [ArithmeticFunction.sigma_one_apply] at h1
  rw [h1, hp.sum_divisors, hq.sum_divisors]

theorem primeFactors_mul_of_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) : Nat.primeFactors (p * q) = {p, q} := by
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors, Finset.insert_eq]

theorem card_primeFactors_prime_pow (p k : ℕ) (hp : Nat.Prime p) (hk : k ≠ 0) : (Nat.primeFactors (p ^ k)).card = 1 := by simp [Nat.primeFactors_prime_pow hk hp]

theorem totient_two_pow_succ (k : ℕ) : Nat.totient (2 ^ (k + 1)) = 2 ^ k := by simp [Nat.totient_prime_pow_succ Nat.prime_two]

theorem totient_sq_eq_mul_totient (n : ℕ) (hn : 0 < n) : Nat.totient (n ^ 2) = n * Nat.totient n := by
  have h := Nat.totient_gcd_mul_totient_mul n n
  rw [Nat.gcd_self] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.2 hn)
  rw [pow_two, h]; ring

theorem totient_thirty : Nat.totient 30 = 8 := by first | decide | rfl

theorem sq_ne_two_mul_sq_nat (a b : ℕ) (hb : 0 < b) : a ^ 2 ≠ 2 * b ^ 2 := by
  revert a hb
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a hb h
    obtain ⟨c, rfl⟩ : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow ⟨b ^ 2, h⟩
    have h2 : b ^ 2 = 2 * c ^ 2 := by nlinarith
    have hc : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp_all)
    exact ih c (by nlinarith) b hc h2

theorem squarefree_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Squarefree (p * q) := Nat.squarefree_mul_iff.mpr ⟨(Nat.coprime_primes hp hq).mpr h, hp.squarefree, hq.squarefree⟩

theorem coprime_sq_add_sq_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a ^ 2 + b ^ 2) (a * b) := Nat.Coprime.mul_right
  (by rw [sq a, Nat.coprime_mul_left_add_left]; exact h.symm.pow_left 2)
  (by rw [sq b, Nat.coprime_add_mul_left_left]; exact h.pow_left 2)

theorem prime_dvd_factorial_pred_add_one (p : ℕ) (hp : Nat.Prime p) : p ∣ Nat.factorial (p - 1) + 1 := by
  haveI := Fact.mk hp
  exact (ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_add, ZMod.wilsons_lemma]; simp)

theorem prime_dvd_two_pow_sub_two (p : ℕ) (hp : Nat.Prime p) : p ∣ 2 ^ p - 2 := by
  haveI := Fact.mk hp
  rw [← CharP.cast_eq_zero_iff (ZMod p) p, Nat.cast_sub (Nat.le_self_pow hp.ne_zero 2)]
  simp [ZMod.pow_card]

theorem odd_prime_dvd_two_pow_pred_sub_one (p : ℕ) (hp : Nat.Prime p) (h2 : p ≠ 2) : p ∣ 2 ^ (p - 1) - 1 := by
  have := Nat.ModEq.pow_totient ((Nat.coprime_primes Nat.prime_two hp).2 h2.symm)
  rw [Nat.totient_prime hp] at this
  exact (Nat.modEq_iff_dvd' Nat.one_le_two_pow).1 this.symm

theorem nat_modeq_pow_self_of_prime (p a : ℕ) (hp : Nat.Prime p) : Nat.ModEq p (a ^ p) a := by
  haveI := Fact.mk hp
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [Nat.cast_pow]; exact ZMod.pow_card _)

theorem exists_four_seven_representation (n : ℕ) (h : 18 ≤ n) : ∃ a b : ℕ, n = 4 * a + 7 * b := ⟨(n - 7 * (3 * n % 4)) / 4, 3 * n % 4, by omega⟩

theorem prime_pow_sub_one_forces_base_two (a n : ℕ) (ha : 2 ≤ a) (hn : 2 ≤ n) (h : Nat.Prime (a ^ n - 1)) : a = 2 := by
  rcases h.eq_one_or_self_of_dvd _ (by simpa using Nat.sub_dvd_pow_sub_pow a 1 n) with h1 | h1
  · omega
  · have h2 : a ^ 2 ≤ a ^ n := Nat.pow_le_pow_right (by omega) hn
    have h3 : 2 * a ≤ a * a := Nat.mul_le_mul_right a ha
    rw [pow_two] at h2
    omega

theorem three_dvd_two_pow_add_one_iff_odd (n : ℕ) : 3 ∣ 2 ^ n + 1 ↔ Odd n := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h : 4 ^ k % 3 = 1 := by rw [Nat.pow_mod]; norm_num
    have e : 2 ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
    rw [e, Nat.odd_iff]
    omega
  · have h : 4 ^ k % 3 = 1 := by rw [Nat.pow_mod]; norm_num
    have e : 2 ^ (2 * k + 1) = 4 ^ k * 2 := by rw [pow_succ, pow_mul]; norm_num
    rw [e, Nat.odd_iff]
    omega

theorem two_pow_modeq_one_mod_seven_iff_three_dvd (n : ℕ) : Nat.ModEq 7 (2 ^ n) 1 ↔ 3 ∣ n := by
  rw [Nat.ModEq, ← Nat.div_add_mod n 3, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  have := Nat.mod_lt n (by norm_num : 3 > 0)
  interval_cases n % 3 <;> norm_num <;> omega

theorem two_thousand_seven_hundred_thirty_dvd_pow_thirteen_sub_self (n : ℤ) : 2730 ∣ n ^ 13 - n := by
  have key : ∀ (p : ℕ) [NeZero p], (∀ x : ZMod p, x ^ 13 - x = 0) → (p : ℤ) ∣ n ^ 13 - n := by
    intro p _ h
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact h _
  have := key 2 (by decide)
  have := key 3 (by decide)
  have := key 5 (by decide)
  have := key 7 (by decide)
  have := key 13 (by decide)
  push_cast at *
  omega

theorem sq_mod_seven_cases (n : ℤ) : n ^ 2 % 7 = 0 ∨ n ^ 2 % 7 = 1 ∨ n ^ 2 % 7 = 2 ∨ n ^ 2 % 7 = 4 := by
  rcases (by omega : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6) with h | h | h | h | h | h | h <;> rw [pow_two, Int.mul_emod, h] <;> norm_num

theorem cube_mod_seven_cases (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  rcases (by omega : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6) with h | h | h | h | h | h | h <;>
  rw [pow_succ, pow_two, Int.mul_emod, Int.mul_emod n n, h] <;> norm_num

theorem sq_mod_ten_cases (n : ℤ) : n ^ 2 % 10 = 0 ∨ n ^ 2 % 10 = 1 ∨ n ^ 2 % 10 = 4 ∨ n ^ 2 % 10 = 5 ∨ n ^ 2 % 10 = 6 ∨ n ^ 2 % 10 = 9 := by
  rw [pow_two, Int.mul_emod]
  have : 0 ≤ n % 10 := by omega
  have : n % 10 < 10 := by omega
  interval_cases n % 10 <;> omega

theorem fourth_power_mod_five_of_not_dvd (n : ℤ) (h : ¬ (5 : ℤ) ∣ n) : n ^ 4 % 5 = 1 := by
  obtain hr | hr | hr | hr : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  all_goals simp [pow_succ, Int.mul_emod, hr]

theorem not_five_dvd_sq_add_self_add_one (n : ℤ) : ¬ ((5 : ℤ) ∣ n ^ 2 + n + 1) := by
  rw [Int.dvd_iff_emod_eq_zero]
  have : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases this with h | h | h | h | h <;> simp [pow_two, Int.add_emod, Int.mul_emod, h]

theorem five_dvd_pythagorean_triple_product (x y z : ℤ) (h : x ^ 2 + y ^ 2 = z ^ 2) : 5 ∣ x * y * z := by
  have key : ∀ a b c : ZMod 5, a^2 + b^2 = c^2 → a * b * c = 0 := by decide
  have := key x y z (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 5) h)
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (x*y*z) 5).1 (by push_cast; exact this)

theorem coprime_factorial_succ_factorial (n : ℕ) : Nat.Coprime (Nat.factorial n) (Nat.factorial n + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)

theorem exists_pow_of_coprime_mul_eq_pow (a b c k : ℕ) (h : Nat.Coprime a b) (hab : a * b = c ^ k) : ∃ d : ℕ, a = d ^ k := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr h) hab

theorem chinese_remainder_int_exists (m n : ℕ) (h : Nat.Coprime m n) (a b : ℤ) : ∃ x : ℤ, Int.ModEq (m : ℤ) x a ∧ Int.ModEq (n : ℤ) x b := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr h
  exact ⟨a * v * n + b * u * m, Int.modEq_iff_dvd.mpr ⟨a * u - b * u, by linear_combination (-a) * huv⟩, Int.modEq_iff_dvd.mpr ⟨b * v - a * v, by linear_combination (-b) * huv⟩⟩

theorem nat_gcd_fib_eq_fib_gcd (m n : ℕ) : Nat.gcd (Nat.fib m) (Nat.fib n) = Nat.fib (Nat.gcd m n) := (Nat.fib_gcd m n).symm

theorem exists_two_pow_of_prime_two_pow_add_one (n : ℕ) (hn : 0 < n) (h : Nat.Prime (2 ^ n + 1)) : ∃ k : ℕ, n = 2 ^ k := Nat.pow_of_pow_add_prime one_lt_two hn.ne' h

theorem sum_divisors_twelve : ∑ d ∈ Nat.divisors 12, d = 28 := by decide

theorem sum_totient_divisors_thirty : ∑ d ∈ Nat.divisors 30, Nat.totient d = 30 := Nat.sum_totient 30

theorem totient_thirty_six : Nat.totient 36 = 12 := by decide

theorem primeFactors_sixty : Nat.primeFactors 60 = {2, 3, 5} := by
  norm_num [Nat.primeFactors, Nat.primeFactorsList]

theorem prime_ninety_seven_and_not_prime_ninety_one : Nat.Prime 97 ∧ ¬ Nat.Prime 91 := by norm_num

theorem zmod_thirteen_pow_twelve_eq_one : ∀ a : ZMod 13, a ≠ 0 → a ^ 12 = 1 := fun a ha => by
  haveI := Fact.mk (by norm_num : Nat.Prime 13)
  simpa using ZMod.pow_card_sub_one_eq_one ha

theorem zmod_thirteen_exists_sq_eq_neg_one : ∃ x : ZMod 13, x ^ 2 = -1 := ⟨5, by decide⟩

theorem zmod_seven_no_sq_eq_neg_one : ¬ ∃ x : ZMod 7, x ^ 2 = -1 := by decide

theorem orderOf_two_zmod_eleven : orderOf (2 : ZMod 11) = 10 := by
  rw [orderOf_eq_iff (by norm_num)]
  decide

theorem three_pow_hundred_mod_seven : (3 : ℕ) ^ 100 % 7 = 4 := rfl

theorem seven_pow_2024_mod_hundred : (7 : ℕ) ^ 2024 % 100 = 1 := by decide +kernel

theorem nat_modeq_nine_digits_sum (n : ℕ) : Nat.ModEq 9 n (Nat.digits 10 n).sum := Nat.modEq_nine_digits_sum n

theorem int_gcd_sq_add_self_add_one_sq_sub_self_add_one (n : ℤ) : Int.gcd (n ^ 2 + n + 1) (n ^ 2 - n + 1) = 1 := by
  obtain ⟨k, hk⟩ := Int.even_mul_succ_self n
  exact Int.isCoprime_iff_gcd_eq_one.mp ⟨1 + k*(n-1), -(k*(n+1)), by linear_combination hk⟩

theorem coprime_three_mul_add_two_five_mul_add_three (n : ℕ) : Nat.Coprime (3 * n + 2) (5 * n + 3) := Nat.dvd_one.mp ((Nat.dvd_add_right ((Nat.gcd_dvd_right (3 * n + 2) (5 * n + 3)).mul_left 3)).mp (by rw [show 3 * (5 * n + 3) + 1 = 5 * (3 * n + 2) by ring]; exact (Nat.gcd_dvd_left _ _).mul_left 5))

theorem nat_gcd_two_pow_two_pow (a b : ℕ) : Nat.gcd (2 ^ a) (2 ^ b) = 2 ^ (min a b) := by
  rcases le_total a b with h | h <;> simp [h, Nat.gcd_eq_left, Nat.gcd_eq_right, pow_dvd_pow]

theorem nat_pow_sub_one_dvd_pow_sub_one (a m n : ℕ) (h : m ∣ n) : a ^ m - 1 ∣ a ^ n - 1 := by
  obtain ⟨k, rfl⟩ := h
  simpa [pow_mul] using Nat.sub_dvd_pow_sub_pow (a ^ m) 1 k

theorem sq_dvd_succ_pow_sub_one (n : ℕ) : ((n : ℤ)) ^ 2 ∣ ((n : ℤ) + 1) ^ n - 1 := by
  have key : ∀ m : ℕ, ((n:ℤ))^2 ∣ ((n:ℤ)+1)^m - 1 - (m:ℤ)*n := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨((n:ℤ)+1)*c + k, ?_⟩
      push_cast
      linear_combination ((n:ℤ)+1)*hc
  obtain ⟨c, hc⟩ := key n
  exact ⟨c+1, by linear_combination hc⟩

theorem not_prime_eight_mul_add_one_of_prime_eight_mul_sub_one (p : ℕ) (hp : Nat.Prime p) (h : Nat.Prime (8 * p - 1)) : ¬ Nat.Prime (8 * p + 1) := by
  intro hq
  have := hp.two_le
  rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h0|h0|h0
  · obtain rfl : p = 3 := by
      have := hp.eq_one_or_self_of_dvd 3 (by omega)
      omega
    norm_num at hq
  · have := hq.eq_one_or_self_of_dvd 3 (by omega)
    omega
  · have := h.eq_one_or_self_of_dvd 3 (by omega)
    omega

theorem not_prime_cube_add_one (n : ℕ) (h : 2 ≤ n) : ¬ Nat.Prime (n ^ 3 + 1) := by
  intro hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases hp.eq_one_or_self_of_dvd (m + 2) ⟨m ^ 2 + m + 1, by ring⟩ with h1 | h1 <;>
    nlinarith [pow_pos (by omega : 0 < m) 3, sq_nonneg m]

theorem irrational_sqrt_of_prime (p : ℕ) (hp : Nat.Prime p) : Irrational (Real.sqrt (p : ℝ)) := hp.irrational_sqrt

theorem squarefree_thirty_and_not_squarefree_twelve : Squarefree (30 : ℕ) ∧ ¬ Squarefree (12 : ℕ) := by
  refine ⟨fun x hx => ?_, fun h => by simpa using h 2 ⟨3, rfl⟩⟩
  have h5 : x ≤ 5 := by nlinarith [Nat.le_of_dvd (by norm_num) hx]
  interval_cases x <;> first | exact isUnit_one | (exfalso; revert hx; decide)

theorem card_divisors_sixty : (Nat.divisors 60).card = 12 := by decide

theorem not_exists_three_five_representation_seven : ¬ ∃ a b : ℕ, 7 = 3 * a + 5 * b := by
  rintro ⟨a, b, h⟩
  omega

theorem exists_four_five_representation (n : ℕ) (h : 12 ≤ n) : ∃ a b : ℕ, n = 4 * a + 5 * b := ⟨n / 4 - n % 4, n % 4, by omega⟩

theorem bertrand_postulate_nat (n : ℕ) (hn : n ≠ 0) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ 2 * n := Nat.exists_prime_lt_and_le_two_mul n hn

theorem exists_prime_gt_modeq_one (k n : ℕ) (hk : k ≠ 0) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ Nat.ModEq k p 1 := Nat.exists_prime_gt_modEq_one n hk

theorem wilson_iff_prime_zmod (n : ℕ) (hn : n ≠ 1) : Nat.Prime n ↔ ((Nat.factorial (n - 1) : ℕ) : ZMod n) = -1 := Nat.prime_iff_fac_equiv_neg_one hn

theorem nat_gcd_eq_of_modeq (a b n : ℕ) (h : Nat.ModEq n a b) : Nat.gcd a n = Nat.gcd b n := h.gcd_eq

theorem not_prime_sq (n : ℕ) : ¬ Nat.Prime (n ^ 2) := by
  intro h
  rcases (Nat.dvd_prime h).mp (dvd_pow_self n two_ne_zero) with rfl | h1
  · norm_num at h
  · rw [← h1] at h
    nlinarith [h.two_le]

theorem not_prime_mul_of_two_le (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) : ¬ Nat.Prime (a * b) := Nat.not_prime_mul (by omega) (by omega)

theorem coprime_sq_succ_sq (n : ℕ) : Nat.Coprime (n ^ 2) ((n + 1) ^ 2) := Nat.Coprime.pow 2 2 (by simp)

theorem zmod_seven_exists_inverse : ∀ a : ZMod 7, a ≠ 0 → ∃ b : ZMod 7, a * b = 1 := by decide

theorem nat_lcm_self_succ (n : ℕ) : Nat.lcm n (n + 1) = n * (n + 1) := (Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)).lcm_eq_mul

theorem coprime_sq_add_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a ^ 2) (a + b) := (Nat.coprime_self_add_right.mpr h).pow_left 2

theorem sum_range_choose_prime_modeq_two (p : ℕ) (hp : Nat.Prime p) : Nat.ModEq p (∑ k ∈ Finset.range (p + 1), Nat.choose p k) 2 := by
  haveI := Fact.mk hp
  rw [Nat.sum_range_choose, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact ZMod.pow_card 2

theorem sq_mod_nine_cases (n : ℤ) : n ^ 2 % 9 = 0 ∨ n ^ 2 % 9 = 1 ∨ n ^ 2 % 9 = 4 ∨ n ^ 2 % 9 = 7 := by
  have h : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 6 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
  rw [pow_two, Int.mul_emod]
  rcases h with h|h|h|h|h|h|h|h|h <;> rw [h] <;> norm_num

theorem odd_sq_add_odd_sq_mod_eight (x y : ℤ) (hx : Odd x) (hy : Odd y) : (x ^ 2 + y ^ 2) % 8 = 2 := by
  have h : ∀ z : ℤ, Odd z → z^2 % 8 = 1 := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨c, hc⟩ := Int.even_mul_succ_self a
    have : (2*a+1)^2 = 4*(a*(a+1))+1 := by ring
    omega
  have := h x hx
  have := h y hy
  omega

theorem prime_sq_mod_eight_of_gt_two (p : ℕ) (hp : Nat.Prime p) (h : 2 < p) : p ^ 2 % 8 = 1 := by
  have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  rw [Nat.pow_mod]
  have : p % 8 < 8 := Nat.mod_lt _ (by norm_num)
  interval_cases h : p % 8 <;> first | omega | rfl

theorem brahmagupta_two_squares_identity (a b c d : ℤ) : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 := by
  ring

theorem exists_sq_sub_sq_of_odd (n : ℤ) (h : Odd n) : ∃ a b : ℤ, n = a ^ 2 - b ^ 2 := by obtain ⟨k, rfl⟩ := h; exact ⟨k + 1, k, by ring⟩

theorem exists_sq_sub_sq_of_four_dvd (n : ℤ) (h : 4 ∣ n) : ∃ a b : ℤ, n = a ^ 2 - b ^ 2 := by obtain ⟨k, rfl⟩ := h; exact ⟨k + 1, k - 1, by ring⟩

theorem sum_four_squares_nat (n : ℕ) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n := Nat.sum_four_squares n

theorem prime_sum_two_squares_of_mod_four_eq_one (p : ℕ) (hp : Nat.Prime p) (h : p % 4 = 1) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := @Nat.Prime.sq_add_sq _ ⟨hp⟩ (by omega)

theorem zmod_isSquare_neg_one_iff (p : ℕ) [Fact p.Prime] : IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff

theorem zmod_euler_criterion_square (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a : ZMod p) (ha : a ≠ 0) : IsSquare a ↔ a ^ (p / 2) = 1 := ZMod.euler_criterion p ha

theorem zmod_mul_pow_sub_two_eq_one (p : ℕ) [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) : a * a ^ (p - 2) = 1 := by
  rw [← pow_succ', show p - 2 + 1 = p - 1 by have := ‹Fact p.Prime›.1.two_le; omega]
  exact ZMod.pow_card_sub_one_eq_one ha

theorem zmod_prime_sq_eq_one_iff (p : ℕ) [Fact p.Prime] (a : ZMod p) : a ^ 2 = 1 ↔ a = 1 ∨ a = -1 := by rw [sq, mul_self_eq_one_iff]

theorem zmod_isUnit_natCast_iff_coprime (n a : ℕ) : IsUnit (a : ZMod n) ↔ Nat.Coprime a n := ZMod.isUnit_iff_coprime a n

theorem int_gcd_eq_one_iff_isCoprime (a b : ℤ) : Int.gcd a b = 1 ↔ IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.symm

theorem nat_lcm_eq_mul_iff_coprime (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : Nat.lcm a b = a * b ↔ Nat.Coprime a b := ⟨fun h => Nat.eq_of_mul_eq_mul_right (Nat.mul_pos ha hb) (by rw [one_mul]; simpa only [h] using Nat.gcd_mul_lcm a b), Nat.Coprime.lcm_eq_mul⟩

theorem prime_dvd_lcm_imp_dvd_or_dvd (p a b : ℕ) (hp : Nat.Prime p) (h : p ∣ Nat.lcm a b) : p ∣ a ∨ p ∣ b := hp.dvd_mul.mp (h.trans (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a)))

theorem coprime_two_pow_add_one_two_pow_sub_one (n : ℕ) (hn : 1 ≤ n) : Nat.Coprime (2 ^ n + 1) (2 ^ n - 1) := by
  have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 := Nat.gcd_dvd_right (2^n+1) (2^n-1)
  have h3 := (Nat.dvd_add_right h2).mp (show _ ∣ 2^n-1+2 by rw [show 2^n-1+2 = 2^n+1 by omega]; exact Nat.gcd_dvd_left _ _)
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h2).mp (show _ ∣ 2^n-1+1 by rw [Nat.sub_add_cancel hp]; exact h3.trans (dvd_pow_self 2 (by omega))))

theorem coprime_fermat_numbers (m n : ℕ) (h : m ≠ n) : Nat.Coprime (2 ^ (2 ^ m) + 1) (2 ^ (2 ^ n) + 1) := by first | exact Nat.coprime_fermatNumber_fermatNumber h.symm | exact Nat.coprime_fermatNumber_fermatNumber h

theorem int_add_one_dvd_pow_even_sub_one (a : ℤ) (n : ℕ) : a + 1 ∣ a ^ (2 * n) - 1 := by
  rw [pow_mul, ← one_pow n]
  exact dvd_trans ⟨a - 1, by ring⟩ (sub_dvd_pow_sub_pow _ _ n)

theorem sum_divisors_mul_of_coprime (m n : ℕ) (h : Nat.Coprime m n) : ∑ d ∈ Nat.divisors (m * n), d = (∑ d ∈ Nat.divisors m, d) * ∑ d ∈ Nat.divisors n, d := by simpa [ArithmeticFunction.sigma_one_apply] using (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h

theorem sum_properDivisors_two_pow_mul_mersenne (k : ℕ) (hp : Nat.Prime (2 ^ (k + 1) - 1)) : ∑ i ∈ Nat.properDivisors (2 ^ k * (2 ^ (k + 1) - 1)), i = 2 ^ k * (2 ^ (k + 1) - 1) := by
  have hpos : 0 < 2 ^ k := by positivity
  have hm1 : (2 ^ (k + 1) - 1) + 1 = 2 * 2 ^ k := by
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega
  have hodd : ¬ 2 ∣ 2 ^ (k + 1) - 1 := by omega
  have h2 : 0 < 2 ^ k * (2 ^ (k + 1) - 1) := Nat.mul_pos hpos hp.pos
  have hs : ∀ j : ℕ, ∑ i ∈ Finset.range j, 2 ^ i + 1 = 2 ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
  have hS : ∑ i ∈ Finset.range (k + 1), 2 ^ i = 2 ^ (k + 1) - 1 := by
    have := hs (k + 1)
    omega
  rw [← Nat.perfect_iff_sum_properDivisors h2, Nat.perfect_iff_sum_divisors_eq_two_mul h2,
    ← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      ((Nat.prime_two.coprime_iff_not_dvd.2 hodd).pow_left _),
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two,
    ArithmeticFunction.sigma_one_apply, hp.sum_divisors, hS, hm1]
  ring

theorem card_divisors_eq_one_iff (n : ℕ) : (Nat.divisors n).card = 1 ↔ n = 1 := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
    have hn : n ≠ 0 := by rintro rfl; simp at h
    have h1 := Nat.one_mem_divisors.mpr hn
    have h2 := Nat.mem_divisors_self n hn
    rw [ha] at h1 h2
    simp at h1 h2
    omega
  · rintro rfl
    simp

theorem card_divisors_eq_two_iff_prime (n : ℕ) : (Nat.divisors n).card = 2 ↔ Nat.Prime n := by
  constructor
  · intro h
    obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.1 h
    have hn : n ≠ 0 := by rintro rfl; simp at h
    have hn1 : n ≠ 1 := by rintro rfl; simp at h
    have h1 : 1 ∈ n.divisors := by simp [hn]
    have h2 : n ∈ n.divisors := by simp [hn]
    have key : 2 ≤ n ∧ ∀ m, m ∣ n → m = 1 ∨ m = n := by
      refine ⟨by omega, fun m hm => ?_⟩
      have hm' : m ∈ n.divisors := by simp [hn, hm]
      rw [hs] at hm' h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm' h1 h2
      rcases hm' with h3 | h3 <;> rcases h1 with h4 | h4 <;> rcases h2 with h5 | h5 <;> omega
    first
      | exact Nat.prime_def.2 key
      | exact Nat.prime_def_lt''.2 key
  · intro hp
    rw [hp.divisors]
    exact Finset.card_pair hp.one_lt.ne

theorem totient_eq_pred_iff_prime (n : ℕ) (hn : 0 < n) : Nat.totient n = n - 1 ↔ Nat.Prime n := Nat.totient_eq_iff_prime hn

theorem totient_mul_of_coprime (m n : ℕ) (h : Nat.Coprime m n) : Nat.totient (m * n) = Nat.totient m * Nat.totient n := Nat.totient_mul h

theorem totient_prime_pow_succ (p k : ℕ) (hp : Nat.Prime p) : Nat.totient (p ^ (k + 1)) = p ^ k * (p - 1) := Nat.totient_prime_pow_succ hp k

theorem totient_even_of_two_lt (n : ℕ) (h : 2 < n) : Even (Nat.totient n) := Nat.totient_even h

theorem not_prime_two_pow_add_one_of_odd (n : ℕ) (hodd : Odd n) (h : 1 < n) : ¬ Nat.Prime (2 ^ n + 1) := by
  intro hp
  have h4 : 3 = 2^n+1 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (by simpa using Odd.nat_add_dvd_pow_add_pow 2 1 hodd)
  have h5 : 2^2 ≤ 2^n := Nat.pow_le_pow_right two_pos h
  omega

theorem exists_prime_free_interval (k : ℕ) : ∃ n : ℕ, ∀ i : ℕ, i < k → ¬ Nat.Prime (n + i) := by
  refine ⟨Nat.factorial (k+1) + 2, fun i hi hp => ?_⟩
  rcases (Nat.dvd_prime hp).1 (show (i+2) ∣ Nat.factorial (k+1) + 2 + i by
    rw [add_assoc, add_comm 2]
    exact dvd_add (Nat.dvd_factorial (by omega) (by omega)) dvd_rfl) with h | h <;>
  have := Nat.factorial_pos (k+1) <;> omega

theorem prime_succ_prime_imp_eq_two (p : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime (p + 1)) : p = 2 := by
  have := hp.two_le
  have := hq.eq_two_or_odd
  have := hp.eq_two_or_odd
  omega

theorem nine_dvd_iff_nine_dvd_digit_sum (n : ℕ) : 9 ∣ n ↔ 9 ∣ (Nat.digits 10 n).sum := Nat.nine_dvd_iff n

theorem eleven_dvd_iff_alternating_digit_sum (n : ℕ) : 11 ∣ n ↔ (11 : ℤ) ∣ List.alternatingSum ((Nat.digits 10 n).map (fun d : ℕ => (d : ℤ))) := Nat.eleven_dvd_iff

theorem eight_dvd_iff_eight_dvd_mod_thousand (n : ℕ) : 8 ∣ n ↔ 8 ∣ n % 1000 := by
  omega

theorem seven_dvd_iff_truncate_sub_double_last (n : ℕ) : 7 ∣ n ↔ (7 : ℤ) ∣ ((n / 10 : ℕ) : ℤ) - 2 * ((n % 10 : ℕ) : ℤ) := by omega

theorem coprime_pow_pow_succ (n a b : ℕ) : Nat.Coprime (n ^ a) ((n + 1) ^ b) := (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)).pow a b

theorem six_dvd_three_consecutive_product (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  simpa [Nat.descFactorial, Nat.factorial, mul_assoc] using Nat.factorial_dvd_descFactorial (n+2) 3

theorem card_multiples_in_Icc (d n : ℕ) : ((Finset.Icc 1 n).filter (fun k => d ∣ k)).card = n / d := by
  rw [show Finset.Icc 1 n = Finset.Ioc 0 n by
    ext
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    constructor <;> intro <;> omega]
  exact Nat.Ioc_filter_dvd_card_eq_div n d

theorem factorial_mul_factorial_dvd_factorial_add (a b : ℕ) : Nat.factorial a * Nat.factorial b ∣ Nat.factorial (a + b) := Nat.factorial_mul_factorial_dvd_factorial_add a b

theorem prime_dvd_factorial_iff_le (p n : ℕ) (hp : Nat.Prime p) : p ∣ Nat.factorial n ↔ p ≤ n := hp.dvd_factorial

theorem gcd_one_two_three_four_five_six_and_seven_eight_nine_zero : Nat.gcd 123456 7890 = 6 := rfl

theorem lcm_twelve_eighteen : Nat.lcm 12 18 = 36 := rfl

theorem int_gcd_neg_forty_eight_eighteen : Int.gcd (-48) 18 = 6 := by norm_num

theorem totient_one_hundred : Nat.totient 100 = 40 := by
  first
  | decide
  | rw [show 100 = 2^2*5^2 by rfl, Nat.totient_mul (by norm_num), Nat.totient_prime_pow Nat.prime_two two_pos, Nat.totient_prime_pow (by norm_num : Nat.Prime 5) two_pos]

theorem five_pow_hundred_mod_thirteen : (5 : ℕ) ^ 100 % 13 = 1 := rfl

theorem prime_1009_and_not_prime_1001 : Nat.Prime 1009 ∧ ¬ Nat.Prime 1001 := by norm_num

theorem minFac_sq_le_of_not_prime (n : ℕ) (h2 : 2 ≤ n) (h : ¬ Nat.Prime n) : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) h

theorem zmod_natCast_eq_iff_modeq (a b n : ℕ) : (a : ZMod n) = (b : ZMod n) ↔ Nat.ModEq n a b := ZMod.natCast_eq_natCast_iff a b n

theorem int_dvd_of_dvd_mul_of_gcd_eq_one (a b c : ℤ) (h : Int.gcd a b = 1) (hd : a ∣ b * c) : a ∣ c := (Int.isCoprime_iff_gcd_eq_one.mpr h).dvd_of_dvd_mul_left hd

theorem coprime_two_mul_add_one_self (n : ℕ) : Nat.Coprime (2 * n + 1) n := by simp

theorem gcd_self_add_dvd_offset (n k : ℕ) : Nat.gcd n (n + k) ∣ k := (Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _)

theorem coprime_add_mul_iff_coprime (a b : ℕ) : Nat.Coprime (a + b) (a * b) ↔ Nat.Coprime a b := by
  rw [Nat.coprime_mul_iff_right, Nat.coprime_self_add_left, Nat.coprime_add_self_left, Nat.coprime_comm, and_self]

theorem gcd_mul_of_coprime_left (a b c : ℕ) (h : Nat.Coprime a b) : Nat.gcd a (b * c) = Nat.gcd a c := h.symm.gcd_mul_left_cancel_right c

theorem lcm_dvd_mul_nat (a b : ℕ) : Nat.lcm a b ∣ a * b := Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)

theorem lcm_odd_self_add_two (n : ℕ) (h : Odd n) : Nat.lcm n (n + 2) = n * (n + 2) := Nat.Coprime.lcm_eq_mul (Nat.coprime_self_add_right.2 (Nat.coprime_two_right.2 h))

theorem three_dvd_sq_sub_one_iff (n : ℤ) : (3 : ℤ) ∣ n ^ 2 - 1 ↔ ¬ (3 : ℤ) ∣ n := by
  rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, Int.sub_emod, pow_two, Int.mul_emod]
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [h]

theorem not_four_dvd_sq_add_two (n : ℤ) : ¬ ((4 : ℤ) ∣ n ^ 2 + 2) := by
  rintro ⟨c, hc⟩
  rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩ <;> ring_nf at hc <;> omega

theorem not_seven_dvd_sq_add_one (n : ℤ) : ¬ ((7 : ℤ) ∣ n ^ 2 + 1) := by
  intro h
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).2 h
  push_cast at this
  generalize (n : ZMod 7) = x at this
  revert x
  decide

theorem three_dvd_sq_add_self_add_one_iff (n : ℤ) : (3 : ℤ) ∣ n ^ 2 + n + 1 ↔ n % 3 = 1 := by
  rw [Int.dvd_iff_emod_eq_zero]
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;> simp [pow_two, Int.add_emod, Int.mul_emod, h]

theorem two_dvd_both_of_four_dvd_sum_two_squares (x y : ℤ) (h : (4 : ℤ) ∣ x ^ 2 + y ^ 2) : (2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨a, rfl | rfl⟩ := Int.even_or_odd' x <;>
  obtain ⟨b, rfl | rfl⟩ := Int.even_or_odd' y
  · exact ⟨⟨a, rfl⟩, b, rfl⟩
  all_goals exfalso; ring_nf at hc; omega

theorem even_sq_add_sq_iff (a b : ℤ) : Even (a ^ 2 + b ^ 2) ↔ (Even a ↔ Even b) := by simp [Int.even_add, Int.even_pow]

theorem two_dvd_iff_four_dvd_sq (n : ℤ) : (2 : ℤ) ∣ n ↔ (4 : ℤ) ∣ n ^ 2 := ⟨fun ⟨k, h⟩ => ⟨k^2, by subst h; ring⟩, fun h => Int.prime_two.dvd_of_dvd_pow (dvd_trans (by norm_num) h)⟩

theorem sixth_power_mod_seven_of_not_dvd (n : ℤ) (h : ¬ (7 : ℤ) ∣ n) : n ^ 6 % 7 = 1 := by
  have h3 : n ^ 6 % 7 = (n % 7) ^ 6 % 7 := (Int.mod_modEq n 7).symm.pow 6
  have : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rcases this with h|h|h|h|h|h <;> rw [h3, h] <;> norm_num

theorem nat_fifth_power_mod_ten (n : ℕ) : n ^ 5 % 10 = n % 10 := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt n (by norm_num : 10 > 0)
  interval_cases n % 10 <;> rfl

theorem one_twenty_dvd_five_consecutive (n : ℕ) : 120 ∣ n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
  have key : ∀ r < 120, r*(r+1)*(r+2)*(r+3)*(r+4) % 120 = 0 := by decide +kernel
  have hm := Nat.mod_modEq n 120
  have h2 := ((((hm.mul (hm.add_right 1)).mul (hm.add_right 2)).mul (hm.add_right 3)).mul (hm.add_right 4))
  exact Nat.dvd_of_mod_eq_zero (Eq.trans h2.symm (key _ (Nat.mod_lt _ (by norm_num))))

theorem twenty_five_dvd_two_pow_three_pow_add (n : ℕ) : (25 : ℤ) ∣ 2 ^ (n + 2) * 3 ^ n + 5 * (n : ℤ) - 4 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨6 * k - n + 1, by push_cast; linear_combination 6 * hk⟩

theorem two_pow_succ_dvd_three_pow_two_pow_sub_one (n : ℕ) : (2 : ℤ) ^ (n + 1) ∣ 3 ^ (2 ^ n) - 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k*(2^n*k+1), by rw [pow_succ (2:ℕ) n, pow_mul, sub_eq_iff_eq_add.1 hk]; ring⟩

theorem add_dvd_pow_two_mul_sub_pow_two_mul (a b : ℤ) (n : ℕ) : a + b ∣ a ^ (2 * n) - b ^ (2 * n) := by
  rw [pow_mul, pow_mul]
  exact (Dvd.intro (a - b) (by ring) : a + b ∣ a^2 - b^2).trans (sub_dvd_pow_sub_pow _ _ _)

theorem int_pow_dvd_pow_iff_dvd (a b : ℤ) (n : ℕ) (hn : n ≠ 0) : a ^ n ∣ b ^ n ↔ a ∣ b := Int.pow_dvd_pow_iff hn

theorem prime_mod_ten_of_gt_five (p : ℕ) (hp : Nat.Prime p) (h : 5 < p) : p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9 := by
  have h2 := hp.eq_one_or_self_of_dvd 2
  have h5 := hp.eq_one_or_self_of_dvd 5
  omega

theorem prime_add_ten_add_twenty_forces_three (p : ℕ) (h1 : Nat.Prime p) (h2 : Nat.Prime (p + 10)) (h3 : Nat.Prime (p + 20)) : p = 3 := by
  have := h1.eq_one_or_self_of_dvd 3
  have := h2.eq_one_or_self_of_dvd 3
  have := h3.eq_one_or_self_of_dvd 3
  omega

theorem not_squarefree_prime_sq (p : ℕ) (hp : Nat.Prime p) : ¬ Squarefree (p ^ 2) := fun h => hp.ne_one (Nat.isUnit_iff.mp (h p ⟨1, by ring⟩))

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
    exact_mod_cast ZMod.natCast_self (k + 2)
  push_cast
  linear_combination ((Nat.factorial k : ℕ) : ZMod (k + 2)) * h - w

theorem totient_two_mul_odd_prime (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : Nat.totient (2 * p) = p - 1 := by
  rw [Nat.totient_mul ((Nat.coprime_primes Nat.prime_two hp).2 h.symm), Nat.totient_two, Nat.totient_prime hp, one_mul]

theorem card_divisors_sq_mul_prime (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : (Nat.divisors (p ^ 2 * q)).card = 6 := by
  rw [Nat.Coprime.card_divisors_mul (((Nat.coprime_primes hp hq).2 h).pow_left 2),
    Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range, hq.divisors,
    Finset.card_pair hq.one_lt.ne] <;> norm_num

theorem sum_divisors_two_pow (k : ℕ) : ∑ d ∈ Nat.divisors (2 ^ k), d = 2 ^ (k + 1) - 1 := by
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ 2 (n+1)]
    have : 0 < 2 ^ (n+1) := by positivity
    omega

theorem divisors_of_twenty_eight : Nat.divisors 28 = {1, 2, 4, 7, 14, 28} := by
  first
    | decide
    | rfl
    | (simp [Nat.divisors]; decide)

theorem orderOf_three_zmod_seven : orderOf (3 : ZMod 7) = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  decide

theorem not_exists_four_mul_modeq_three_mod_six : ¬ ∃ x : ℤ, Int.ModEq 6 (4 * x) 3 := by simp [Int.ModEq]; omega

theorem int_modeq_three_mul_iff_mod_seven (x : ℤ) : Int.ModEq 7 (3 * x) 4 ↔ Int.ModEq 7 x 6 := by
  unfold Int.ModEq
  omega

theorem card_coprime_range_twelve : ((Finset.range 12).filter (fun k => Nat.Coprime k 12)).card = 4 := by decide

theorem prime_dvd_choose_prime_self (p k : ℕ) (hp : Nat.Prime p) (hk0 : 0 < k) (hkp : k < p) : p ∣ Nat.choose p k := hp.dvd_choose_self hk0.ne' hkp

theorem gcd_two_mul_two_mul_add_two (n : ℕ) : Nat.gcd (2 * n) (2 * n + 2) = 2 := by
  rw [show 2 * n + 2 = 2 * (n + 1) by ring, Nat.gcd_mul_left]
  simp

theorem coprime_two_mul_add_one_sq_add_self (n : ℕ) : Nat.Coprime (2 * n + 1) (n ^ 2 + n) := by
  have : Nat.Coprime ((2*n+1)*(2*n+1)) (n^2+n) := by
    rw [show (2*n+1)*(2*n+1) = 4*(n^2+n)+1 by ring]; simp
  exact this.coprime_mul_left

theorem two_pow_add_three_modeq_mod_seven (n : ℕ) : Nat.ModEq 7 (2 ^ (n + 3)) (2 ^ n) := by simpa [pow_add] using (show 2^3 ≡ 1 [MOD 7] by decide).mul_left (2^n)

theorem pow_add_four_modeq_mod_ten (n k : ℕ) (hk : 1 ≤ k) : Nat.ModEq 10 (n ^ (k + 4)) (n ^ k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have base : n ^ 5 ≡ n [MOD 10] := by
    unfold Nat.ModEq
    have h := Nat.mod_lt n (by norm_num : 10 > 0)
    rw [Nat.pow_mod]
    generalize n % 10 = r at *
    interval_cases r <;> simp
  rw [show n ^ (j + 1 + 4) = n ^ j * n ^ 5 by ring, pow_succ n j]
  exact base.mul_left _

theorem prime_sq_add_one_imp_one_or_even (n : ℕ) (h : Nat.Prime (n ^ 2 + 1)) : n = 1 ∨ Even n := by
  rcases Nat.even_or_odd n with h' | h'
  · exact .inr h'
  · have := h.even_iff.mp (h'.pow.add_odd odd_one)
    have : n ≤ 1 := by nlinarith
    interval_cases n <;> simp_all

theorem three_dvd_odd_step_triple_product (n : ℕ) : 3 ∣ n * (n + 2) * (n + 4) := by
  apply Nat.dvd_of_mod_eq_zero
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem eight_dvd_sq_sub_sq_of_odd (a b : ℤ) (ha : Odd a) (hb : Odd b) : (8 : ℤ) ∣ a ^ 2 - b ^ 2 := by
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨m, rfl⟩ := hb
  obtain ⟨r, hr⟩ := Int.even_mul_succ_self k
  obtain ⟨s, hs⟩ := Int.even_mul_succ_self m
  exact ⟨r - s, by nlinarith⟩

theorem prime_two_pow_thirteen_sub_one_and_not_prime_two_pow_nine_sub_one : Nat.Prime (2 ^ 13 - 1) ∧ ¬ Nat.Prime (2 ^ 9 - 1) := by norm_num

theorem gcd_one_zero_seven_one_four_six_two : Nat.gcd 1071 462 = 21 := rfl

theorem card_divisors_one_hundred : (Nat.divisors 100).card = 9 := by rfl

theorem totient_ninety_seven : Nat.totient 97 = 96 := Nat.totient_prime (by norm_num)

theorem zmod_eleven_not_sq_eq_two : ¬ ∃ x : ZMod 11, x ^ 2 = 2 := by decide

theorem twenty_five_dvd_iff_twenty_five_dvd_mod_hundred (n : ℕ) : 25 ∣ n ↔ 25 ∣ n % 100 := by
  omega

theorem thirteen_dvd_iff_truncate_add_four_last (n : ℕ) : 13 ∣ n ↔ 13 ∣ n / 10 + 4 * (n % 10) := by
  omega

theorem nineteen_dvd_iff_truncate_add_two_last (n : ℕ) : 19 ∣ n ↔ 19 ∣ n / 10 + 2 * (n % 10) := by
  omega

end NumberTheory
