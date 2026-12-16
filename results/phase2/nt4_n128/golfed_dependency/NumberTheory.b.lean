import Mathlib

namespace NumberTheory

theorem pow_emod_cases (m k : ℕ) (P : ℤ → Prop) (h : ∀ r : Fin m, P (((r : ℕ) : ℤ) ^ k % (m : ℤ)))
    (hm : 0 < m) (n : ℤ) : P (n ^ k % (m : ℤ)) := by
  have h1 := Int.emod_nonneg n (by omega : (m : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos n (by omega : (0 : ℤ) < m)
  have := h ⟨(n % (m : ℤ)).toNat, by omega⟩
  simp only [Int.toNat_of_nonneg h1] at this
  have e : (n % (m : ℤ)) ^ k % (m : ℤ) = n ^ k % (m : ℤ) := (Int.mod_modEq n m).pow k
  rwa [← e]

theorem sq_mod_four_zero_or_one (n : ℤ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := pow_emod_cases 4 2 (fun x => x = 0 ∨ x = 1) (by decide) (by norm_num) n

theorem cube_mod_nine_cases (n : ℤ) : n ^ 3 % 9 = 0 ∨ n ^ 3 % 9 = 1 ∨ n ^ 3 % 9 = 8 := pow_emod_cases 9 3 (fun x => x = 0 ∨ x = 1 ∨ x = 8) (by decide) (by norm_num) n

theorem sum_two_squares_ne_four_mul_add_three (x y k : ℤ) : x ^ 2 + y ^ 2 ≠ 4 * k + 3 := by
  intro h
  have := congrArg (Int.cast : ℤ → ZMod 4) h
  push_cast at this
  generalize (x : ZMod 4) = a at this
  generalize (y : ZMod 4) = b at this
  generalize (k : ZMod 4) = c at this
  revert a b c
  decide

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

theorem coprime_add_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a + b) (a * b) := Nat.Coprime.mul_right (Nat.coprime_self_add_left.mpr h.symm) (Nat.coprime_add_self_left.mpr h)

theorem gcd_add_mul_right_eq (a b k : ℕ) : Nat.gcd (a + k * b) b = Nat.gcd a b := by simp

theorem int_gcd_add_self_right (a b : ℤ) : Int.gcd a (a + b) = Int.gcd a b := Int.gcd_self_add_right a b

theorem int_gcd_eq_of_dvd_sub_gen (x y m : ℤ) (h : m ∣ y - x) : Int.gcd x m = Int.gcd y m := by
  have key : ∀ x y : ℤ, m ∣ y - x → Int.gcd x m ∣ Int.gcd y m := by
    intro x y hd
    have h1 : ((Int.gcd x m : ℕ):ℤ) ∣ x := Int.gcd_dvd_left ..
    have h2 : ((Int.gcd x m : ℕ):ℤ) ∣ m := Int.gcd_dvd_right ..
    have h3 : ((Int.gcd x m : ℕ):ℤ) ∣ y := by simpa using dvd_add h1 (h2.trans hd)
    exact Int.natCast_dvd_natCast.mp (by first | exact Int.dvd_gcd h3 h2 | exact Int.dvd_coe_gcd h3 h2)
  exact Nat.dvd_antisymm (key x y h) (key y x (dvd_sub_comm.mp h))

theorem int_gcd_eq_of_modeq (a b : ℤ) (n : ℕ) (h : Int.ModEq (n : ℤ) a b) : Int.gcd a n = Int.gcd b n := int_gcd_eq_of_dvd_sub_gen a b n (Int.modEq_iff_dvd.mp h)

theorem int_bezout_exists (a b : ℤ) : ∃ x y : ℤ, (Int.gcd a b : ℤ) = a * x + b * y := ⟨_, _, Int.gcd_eq_gcd_ab a b⟩

theorem gcd_two_pow_sub_one (a b : ℕ) : Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ (Nat.gcd a b) - 1 := Nat.pow_sub_one_gcd_pow_sub_one 2 a b

theorem card_divisors_of_prime (p : ℕ) (hp : Nat.Prime p) : (Nat.divisors p).card = 2 := hp.divisors ▸ Finset.card_pair hp.one_lt.ne

theorem wilson_int_modeq (p : ℕ) (hp : Nat.Prime p) : Int.ModEq (p : ℤ) (Nat.factorial (p - 1) : ℤ) (-1) := by
  haveI := Fact.mk hp
  apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
  simpa using ZMod.wilsons_lemma (p := p)

theorem three_dvd_iff_three_dvd_digit_sum (n : ℕ) : 3 ∣ n ↔ 3 ∣ (Nat.digits 10 n).sum := Nat.three_dvd_iff n

theorem gcd_dvd_lcm (a b : ℕ) : Nat.gcd a b ∣ Nat.lcm a b := (Nat.gcd_dvd_left a b).trans (Nat.dvd_lcm_left a b)

theorem dvd_pow_totient_sub_one (a n : ℕ) (h : Nat.Coprime a n) : n ∣ a ^ Nat.totient n - 1 := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (Nat.ModEq.pow_totient h))

theorem prime_not_dvd_both_consecutive (p n : ℕ) (hp : Nat.Prime p) : ¬ (p ∣ n ∧ p ∣ n + 1) := fun ⟨h1, h2⟩ => hp.not_dvd_one ((Nat.dvd_add_right h1).mp h2)

theorem distinct_primes_coprime (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 h

theorem sum_three_cubes_mod_nine (x y z : ℤ) : (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 4 ∧ (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 5 := by
  have hx := cube_mod_nine_cases x
  have hy := cube_mod_nine_cases y
  have hz := cube_mod_nine_cases z
  generalize x^3 = a at *
  generalize y^3 = b at *
  generalize z^3 = c at *
  omega

theorem emod_residue_exists (n m : ℤ) (hm : 0 < m) : ∃ r, 0 ≤ r ∧ r < m ∧ n % m = r :=
  ⟨_, Int.emod_nonneg n hm.ne', Int.emod_lt_of_pos n hm, rfl⟩

theorem three_dvd_pythagorean_leg_product (x y z : ℤ) (h : x ^ 2 + y ^ 2 = z ^ 2) : 3 ∣ x * y := by
  have h1 : (x*x + y*y) % 3 = (z*z) % 3 := by rw [← sq, ← sq, ← sq, h]
  obtain ⟨a, a0, a1, hx⟩ := emod_residue_exists x 3 (by norm_num)
  obtain ⟨b, b0, b1, hy⟩ := emod_residue_exists y 3 (by norm_num)
  obtain ⟨c, c0, c1, hz⟩ := emod_residue_exists z 3 (by norm_num)
  rw [Int.add_emod, Int.mul_emod x x, Int.mul_emod y y, Int.mul_emod z z] at h1
  rw [Int.dvd_iff_emod_eq_zero, Int.mul_emod]
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    simp [hx, hy, hz] at h1 ⊢

theorem not_three_dvd_sq_add_one (n : ℤ) : ¬ ((3 : ℤ) ∣ n ^ 2 + 1) := by
  intro h
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 h
  push_cast at this
  generalize (n : ZMod 3) = x at this
  revert x
  decide

theorem three_dvd_two_pow_add_one_of_odd (n : ℕ) (h : Odd n) : 3 ∣ 2 ^ n + 1 := by simpa using h.nat_add_dvd_pow_add_pow 2 1

theorem gcd_add_dvd_of_dvd {m a b : ℕ} (h : m ∣ a) : Nat.gcd m (a + b) ∣ b :=
  (Nat.dvd_add_right ((Nat.gcd_dvd_left _ _).trans h)).mp (Nat.gcd_dvd_right _ _)

theorem gcd_self_add_two_dvd_two (n : ℕ) : Nat.gcd n (n + 2) ∣ 2 := gcd_add_dvd_of_dvd dvd_rfl

theorem coprime_self_sq_add_one (n : ℕ) : Nat.Coprime n (n ^ 2 + 1) := Nat.dvd_one.mp (gcd_add_dvd_of_dvd (dvd_pow_self n two_ne_zero))

theorem coprime_factorial_add_one_of_le (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) : Nat.Coprime (Nat.factorial n + 1) k := Nat.Coprime.symm (Nat.dvd_one.mp (gcd_add_dvd_of_dvd (Nat.dvd_factorial hk hkn)))

theorem linear_congruence_solvable_of_gcd_dvd (a b : ℤ) (n : ℕ) (h : (Int.gcd a (n : ℤ) : ℤ) ∣ b) : ∃ x : ℤ, Int.ModEq (n : ℤ) (a * x) b := by
  obtain ⟨k, hk⟩ := h
  exact ⟨Int.gcdA a n * k, Int.modEq_iff_dvd.2 ⟨Int.gcdB a n * k, by linear_combination hk + k * Int.gcd_eq_gcd_ab a n⟩⟩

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

theorem totient_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Nat.totient (p * q) = (p - 1) * (q - 1) := by
  simp [Nat.totient_mul ((Nat.coprime_primes hp hq).2 h), Nat.totient_prime, *]

theorem totient_two_mul_of_odd (n : ℕ) (h : Odd n) : Nat.totient (2 * n) = Nat.totient n := by rw [Nat.totient_mul (Nat.coprime_two_left.2 h), Nat.totient_two, one_mul]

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

theorem three_dvd_cube_add_two_mul (n : ℕ) : 3 ∣ n ^ 3 + 2 * n := by
  apply Nat.dvd_of_mod_eq_zero
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;>
    simp [Nat.add_mod, Nat.pow_mod, Nat.mul_mod, h]

theorem eight_dvd_odd_sq_sub_one (n : ℤ) (h : Odd n) : 8 ∣ n ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self k
  exact ⟨m, by linear_combination 4 * hm⟩

theorem sq_mod_five_cases (n : ℤ) : n ^ 2 % 5 = 0 ∨ n ^ 2 % 5 = 1 ∨ n ^ 2 % 5 = 4 := pow_emod_cases 5 2 (fun x => x = 0 ∨ x = 1 ∨ x = 4) (by decide) (by norm_num) n

theorem int_gcd_sub_self_left (a b : ℤ) : Int.gcd (a - b) b = Int.gcd a b := int_gcd_eq_of_dvd_sub_gen (a - b) a b (by simp)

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

theorem exists_twelve_eighteen_combination_eq_six : ∃ x y : ℤ, 12 * x + 18 * y = 6 := ⟨-1, 1, rfl⟩

theorem twenty_four_dvd_sq_sub_one_of_coprime_six (n : ℤ) (h2 : ¬ (2 : ℤ) ∣ n) (h3 : ¬ (3 : ℤ) ∣ n) : (24 : ℤ) ∣ n ^ 2 - 1 := by
  have : 0 ≤ n % 24 := by omega
  have : n % 24 < 24 := by omega
  interval_cases h : n % 24 <;> first | omega | (apply Int.dvd_of_emod_eq_zero; rw [Int.sub_emod, pow_two, Int.mul_emod, h]; norm_num)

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

theorem primeFactors_mul_of_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) : Nat.primeFactors (p * q) = {p, q} := by
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors, Finset.insert_eq]

theorem card_primeFactors_prime_pow (p k : ℕ) (hp : Nat.Prime p) (hk : k ≠ 0) : (Nat.primeFactors (p ^ k)).card = 1 := by simp [Nat.primeFactors_prime_pow hk hp]

theorem squarefree_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Squarefree (p * q) := Nat.squarefree_mul_iff.mpr ⟨(Nat.coprime_primes hp hq).mpr h, hp.squarefree, hq.squarefree⟩

theorem coprime_sq_add_sq_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a ^ 2 + b ^ 2) (a * b) := Nat.Coprime.mul_right
  (by rw [sq a, Nat.coprime_mul_left_add_left]; exact h.symm.pow_left 2)
  (by rw [sq b, Nat.coprime_add_mul_left_left]; exact h.pow_left 2)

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

theorem cube_mod_seven_cases (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  obtain ⟨r, h0, h1, h⟩ := emod_residue_exists n 7 (by norm_num)
  interval_cases r <;>
  rw [pow_succ, pow_two, Int.mul_emod, Int.mul_emod n n, h] <;> norm_num

theorem fourth_power_mod_five_of_not_dvd (n : ℤ) (h : ¬ (5 : ℤ) ∣ n) : n ^ 4 % 5 = 1 := by
  obtain ⟨r, h0, h1, hr⟩ := emod_residue_exists n 5 (by norm_num)
  interval_cases r <;> simp [pow_succ, Int.mul_emod, hr] <;> omega

theorem not_five_dvd_sq_add_self_add_one (n : ℤ) : ¬ ((5 : ℤ) ∣ n ^ 2 + n + 1) := by
  rw [Int.dvd_iff_emod_eq_zero]
  obtain ⟨r, h0, h1, h⟩ := emod_residue_exists n 5 (by norm_num)
  interval_cases r <;> simp [pow_two, Int.add_emod, Int.mul_emod, h]

theorem nat_gcd_fib_eq_fib_gcd (m n : ℕ) : Nat.gcd (Nat.fib m) (Nat.fib n) = Nat.fib (Nat.gcd m n) := (Nat.fib_gcd m n).symm

theorem sum_divisors_twelve : ∑ d ∈ Nat.divisors 12, d = 28 := by decide

theorem totient_thirty_six : Nat.totient 36 = 12 := by decide

theorem primeFactors_sixty : Nat.primeFactors 60 = {2, 3, 5} := by
  norm_num [Nat.primeFactors, Nat.primeFactorsList]

theorem zmod_thirteen_exists_sq_eq_neg_one : ∃ x : ZMod 13, x ^ 2 = -1 := ⟨5, by decide⟩

theorem zmod_seven_no_sq_eq_neg_one : ¬ ∃ x : ZMod 7, x ^ 2 = -1 := by decide

theorem orderOf_two_zmod_eleven : orderOf (2 : ZMod 11) = 10 := by
  rw [orderOf_eq_iff (by norm_num)]
  decide

theorem three_pow_hundred_mod_seven : (3 : ℕ) ^ 100 % 7 = 4 := rfl

theorem nat_modeq_nine_digits_sum (n : ℕ) : Nat.ModEq 9 n (Nat.digits 10 n).sum := Nat.modEq_nine_digits_sum n

theorem nat_gcd_two_pow_two_pow (a b : ℕ) : Nat.gcd (2 ^ a) (2 ^ b) = 2 ^ (min a b) := by
  rcases le_total a b with h | h <;> simp [h, Nat.gcd_eq_left, Nat.gcd_eq_right, pow_dvd_pow]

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

theorem not_exists_three_five_representation_seven : ¬ ∃ a b : ℕ, 7 = 3 * a + 5 * b := by
  rintro ⟨a, b, h⟩
  omega

theorem exists_four_five_representation (n : ℕ) (h : 12 ≤ n) : ∃ a b : ℕ, n = 4 * a + 5 * b := ⟨n / 4 - n % 4, n % 4, by omega⟩

theorem exists_prime_gt_modeq_one (k n : ℕ) (hk : k ≠ 0) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ Nat.ModEq k p 1 := Nat.exists_prime_gt_modEq_one n hk

theorem not_prime_sq (n : ℕ) : ¬ Nat.Prime (n ^ 2) := by
  intro h
  rcases (Nat.dvd_prime h).mp (dvd_pow_self n two_ne_zero) with rfl | h1
  · norm_num at h
  · rw [← h1] at h
    nlinarith [h.two_le]

theorem not_prime_mul_of_two_le (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) : ¬ Nat.Prime (a * b) := Nat.not_prime_mul (by omega) (by omega)

theorem coprime_sq_succ_sq (n : ℕ) : Nat.Coprime (n ^ 2) ((n + 1) ^ 2) := Nat.Coprime.pow 2 2 (by simp)

theorem coprime_sq_add_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a ^ 2) (a + b) := (Nat.coprime_self_add_right.mpr h).pow_left 2

theorem exists_sq_sub_sq_of_odd (n : ℤ) (h : Odd n) : ∃ a b : ℤ, n = a ^ 2 - b ^ 2 := by obtain ⟨k, rfl⟩ := h; exact ⟨k + 1, k, by ring⟩

theorem exists_sq_sub_sq_of_four_dvd (n : ℤ) (h : 4 ∣ n) : ∃ a b : ℤ, n = a ^ 2 - b ^ 2 := by obtain ⟨k, rfl⟩ := h; exact ⟨k + 1, k - 1, by ring⟩

theorem sum_four_squares_nat (n : ℕ) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n := Nat.sum_four_squares n

theorem prime_sum_two_squares_of_mod_four_eq_one (p : ℕ) (hp : Nat.Prime p) (h : p % 4 = 1) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := @Nat.Prime.sq_add_sq _ ⟨hp⟩ (by omega)

theorem zmod_isSquare_neg_one_iff (p : ℕ) [Fact p.Prime] : IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff

theorem zmod_prime_sq_eq_one_iff (p : ℕ) [Fact p.Prime] (a : ZMod p) : a ^ 2 = 1 ↔ a = 1 ∨ a = -1 := by rw [sq, mul_self_eq_one_iff]

theorem nat_lcm_eq_mul_iff_coprime (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : Nat.lcm a b = a * b ↔ Nat.Coprime a b := ⟨fun h => Nat.eq_of_mul_eq_mul_right (Nat.mul_pos ha hb) (by rw [one_mul]; simpa only [h] using Nat.gcd_mul_lcm a b), Nat.Coprime.lcm_eq_mul⟩

theorem coprime_two_pow_add_one_two_pow_sub_one (n : ℕ) (hn : 1 ≤ n) : Nat.Coprime (2 ^ n + 1) (2 ^ n - 1) := by
  have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 := Nat.gcd_dvd_right (2^n+1) (2^n-1)
  have h3 := (Nat.dvd_add_right h2).mp (show _ ∣ 2^n-1+2 by rw [show 2^n-1+2 = 2^n+1 by omega]; exact Nat.gcd_dvd_left _ _)
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h2).mp (show _ ∣ 2^n-1+1 by rw [Nat.sub_add_cancel hp]; exact h3.trans (dvd_pow_self 2 (by omega))))

theorem totient_mul_of_coprime (m n : ℕ) (h : Nat.Coprime m n) : Nat.totient (m * n) = Nat.totient m * Nat.totient n := Nat.totient_mul h

theorem totient_prime_pow_succ (p k : ℕ) (hp : Nat.Prime p) : Nat.totient (p ^ (k + 1)) = p ^ k * (p - 1) := Nat.totient_prime_pow_succ hp k

theorem totient_even_of_two_lt (n : ℕ) (h : 2 < n) : Even (Nat.totient n) := Nat.totient_even h

theorem not_prime_two_pow_add_one_of_odd (n : ℕ) (hodd : Odd n) (h : 1 < n) : ¬ Nat.Prime (2 ^ n + 1) := by
  intro hp
  have h4 : 3 = 2^n+1 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (by simpa using Odd.nat_add_dvd_pow_add_pow 2 1 hodd)
  have h5 : 2^2 ≤ 2^n := Nat.pow_le_pow_right two_pos h
  omega

theorem prime_succ_prime_imp_eq_two (p : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime (p + 1)) : p = 2 := by
  have := hp.two_le
  have := hq.eq_two_or_odd
  have := hp.eq_two_or_odd
  omega

theorem nine_dvd_iff_nine_dvd_digit_sum (n : ℕ) : 9 ∣ n ↔ 9 ∣ (Nat.digits 10 n).sum := Nat.nine_dvd_iff n

theorem eight_dvd_iff_eight_dvd_mod_thousand (n : ℕ) : 8 ∣ n ↔ 8 ∣ n % 1000 := by
  omega

theorem six_dvd_three_consecutive_product (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  simpa [Nat.descFactorial, Nat.factorial, mul_assoc] using Nat.factorial_dvd_descFactorial (n+2) 3

theorem prime_dvd_factorial_iff_le (p n : ℕ) (hp : Nat.Prime p) : p ∣ Nat.factorial n ↔ p ≤ n := hp.dvd_factorial

theorem int_gcd_neg_forty_eight_eighteen : Int.gcd (-48) 18 = 6 := by norm_num

theorem five_pow_hundred_mod_thirteen : (5 : ℕ) ^ 100 % 13 = 1 := rfl

theorem coprime_two_mul_add_one_self (n : ℕ) : Nat.Coprime (2 * n + 1) n := by simp

theorem gcd_mul_of_coprime_left (a b c : ℕ) (h : Nat.Coprime a b) : Nat.gcd a (b * c) = Nat.gcd a c := h.symm.gcd_mul_left_cancel_right c

theorem lcm_odd_self_add_two (n : ℕ) (h : Odd n) : Nat.lcm n (n + 2) = n * (n + 2) := Nat.Coprime.lcm_eq_mul (Nat.coprime_self_add_right.2 (Nat.coprime_two_right.2 h))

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

theorem even_sq_add_sq_iff (a b : ℤ) : Even (a ^ 2 + b ^ 2) ↔ (Even a ↔ Even b) := by simp [Int.even_add, Int.even_pow]

theorem two_dvd_iff_four_dvd_sq (n : ℤ) : (2 : ℤ) ∣ n ↔ (4 : ℤ) ∣ n ^ 2 := ⟨fun ⟨k, h⟩ => ⟨k^2, by subst h; ring⟩, fun h => Int.prime_two.dvd_of_dvd_pow (dvd_trans (by norm_num) h)⟩

theorem two_pow_succ_dvd_three_pow_two_pow_sub_one (n : ℕ) : (2 : ℤ) ^ (n + 1) ∣ 3 ^ (2 ^ n) - 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k*(2^n*k+1), by rw [pow_succ (2:ℕ) n, pow_mul, sub_eq_iff_eq_add.1 hk]; ring⟩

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

theorem not_exists_four_mul_modeq_three_mod_six : ¬ ∃ x : ℤ, Int.ModEq 6 (4 * x) 3 := by simp [Int.ModEq]; omega

theorem prime_dvd_choose_prime_self (p k : ℕ) (hp : Nat.Prime p) (hk0 : 0 < k) (hkp : k < p) : p ∣ Nat.choose p k := hp.dvd_choose_self hk0.ne' hkp

theorem gcd_two_mul_two_mul_add_two (n : ℕ) : Nat.gcd (2 * n) (2 * n + 2) = 2 := by
  rw [show 2 * n + 2 = 2 * (n + 1) by ring, Nat.gcd_mul_left]
  simp

theorem prime_sq_add_one_imp_one_or_even (n : ℕ) (h : Nat.Prime (n ^ 2 + 1)) : n = 1 ∨ Even n := by
  rcases Nat.even_or_odd n with h' | h'
  · exact .inr h'
  · have := h.even_iff.mp (h'.pow.add_odd odd_one)
    have : n ≤ 1 := by nlinarith
    interval_cases n <;> simp_all

theorem three_dvd_odd_step_triple_product (n : ℕ) : 3 ∣ n * (n + 2) * (n + 4) := by
  apply Nat.dvd_of_mod_eq_zero
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem prime_two_pow_thirteen_sub_one_and_not_prime_two_pow_nine_sub_one : Nat.Prime (2 ^ 13 - 1) ∧ ¬ Nat.Prime (2 ^ 9 - 1) := by norm_num

theorem gcd_one_zero_seven_one_four_six_two : Nat.gcd 1071 462 = 21 := rfl

theorem zmod_eleven_not_sq_eq_two : ¬ ∃ x : ZMod 11, x ^ 2 = 2 := by decide

theorem twenty_five_dvd_iff_twenty_five_dvd_mod_hundred (n : ℕ) : 25 ∣ n ↔ 25 ∣ n % 100 := by
  omega

theorem nineteen_dvd_iff_truncate_add_two_last (n : ℕ) : 19 ∣ n ↔ 19 ∣ n / 10 + 2 * (n % 10) := by
  omega

end NumberTheory
