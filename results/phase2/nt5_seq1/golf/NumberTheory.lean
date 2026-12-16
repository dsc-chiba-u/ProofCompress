import Mathlib

namespace NumberTheory

theorem exists_prime_between_and_factorial_succ (n : ℕ) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ Nat.factorial n + 1 := by
  have hp := Nat.minFac_prime (n := Nat.factorial n + 1) (by have := Nat.factorial_pos n; omega)
  refine ⟨_, hp, ?_, Nat.minFac_le (Nat.succ_pos _)⟩
  by_contra h
  exact hp.not_dvd_one ((Nat.dvd_add_right (Nat.dvd_factorial hp.pos (by omega))).mp (Nat.minFac_dvd _))

theorem two_pow_mod_nine_mem (n : ℕ) : 2 ^ n % 9 = 1 ∨ 2 ^ n % 9 = 2 ∨ 2 ^ n % 9 = 4 ∨ 2 ^ n % 9 = 5 ∨ 2 ^ n % 9 = 7 ∨ 2 ^ n % 9 = 8 := by
  induction n <;> simp [pow_succ] at * <;> omega

theorem not_prime_two_pow_odd_add_one (n : ℕ) (h : 1 ≤ n) : ¬ Nat.Prime (2 ^ (2 * n + 1) + 1) := by
  intro hp
  have h4 : 4 ^ n % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have h5 : 4 ≤ 4 ^ n := Nat.le_self_pow (by omega) 4
  have he : 2 ^ (2 * n + 1) = 2 * 4 ^ n := by rw [pow_succ, pow_mul]; ring
  rw [he] at hp
  have := (Nat.dvd_prime hp).mp (by omega : 3 ∣ 2 * 4 ^ n + 1)
  omega

theorem zmod_mul_pow_sub_two_eq_one (p : ℕ) [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) : a * a ^ (p - 2) = 1 := by
  have := (Fact.out : p.Prime).two_le
  rw [← pow_succ', ← ZMod.pow_card_sub_one_eq_one ha]
  congr 1
  omega

theorem int_pow_prime_sub_one_modEq_one (p : ℕ) (hp : Nat.Prime p) (a : ℤ) (h : ¬ (p : ℤ) ∣ a) : a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ)] := by
  haveI := Fact.mk hp
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  push_cast
  exact ZMod.pow_card_sub_one_eq_one (mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)

theorem prime_triple_p_add_two_add_four (p : ℕ) (hp : Nat.Prime p) (h2 : Nat.Prime (p + 2)) (h4 : Nat.Prime (p + 4)) : p = 3 := by
  have := hp.two_le
  have a := hp.eq_one_or_self_of_dvd 3
  have b := h2.eq_one_or_self_of_dvd 3
  have c := h4.eq_one_or_self_of_dvd 3
  omega

theorem sum_divisors_twenty : ∑ d ∈ Nat.divisors 20, d = 42 := rfl

theorem two_pow_hundred_mod_seven : 2 ^ 100 % 7 = 2 := rfl

theorem gcd_three_mul_add_two_five_mul_add_three (n : ℕ) : Nat.gcd (3 * n + 2) (5 * n + 3) = 1 := Nat.dvd_one.mp ((Nat.dvd_add_right ((Nat.gcd_dvd_right (3*n+2) (5*n+3)).mul_left 3)).mp (by convert (Nat.gcd_dvd_left (3*n+2) (5*n+3)).mul_left 5 using 1; ring))

theorem modEq_lcm_of_modEq_of_modEq (a b m n : ℕ) (hm : a ≡ b [MOD m]) (hn : a ≡ b [MOD n]) : a ≡ b [MOD Nat.lcm m n] := by
  simp_all [Nat.modEq_iff_dvd, Int.natCast_dvd, Nat.lcm_dvd_iff]

theorem three_dvd_both_of_dvd_sum_two_squares (a b : ℤ) (h : (3 : ℤ) ∣ a ^ 2 + b ^ 2) : (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b := by
  have key : ∀ x y : ZMod 3, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  have h' : ((a : ZMod 3)) ^ 2 + (b : ZMod 3) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + b ^ 2) 3).mpr (by exact_mod_cast h)
    push_cast at this
    exact this
  obtain ⟨h1, h2⟩ := key _ _ h'
  exact ⟨by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp h1,
    by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mp h2⟩

theorem sixteen_dvd_iff_sixteen_dvd_mod_ten_thousand (n : ℕ) : 16 ∣ n ↔ 16 ∣ n % 10000 := by
  omega

theorem thirteen_dvd_four_pow_add_three_pow (n : ℕ) : 13 ∣ 4 ^ (2 * n + 1) + 3 ^ (n + 2) := by
  have e : 4 ^ (2 * n + 1) + 3 ^ (n + 2) = 4 * 16 ^ n + 9 * 3 ^ n := by
    rw [pow_succ, pow_mul, pow_add]
    first | ring | (norm_num; ring)
  have h := Nat.ModEq.pow n (show 16 ≡ 3 [MOD 13] from rfl)
  unfold Nat.ModEq at h
  rw [e]
  omega

theorem prime_succ_prime_eq_two (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : q = p + 1) : p = 2 := by
  have := hp.two_le
  rcases hp.eq_two_or_odd with h2 | h2 <;> rcases hq.eq_two_or_odd with h3 | h3 <;> omega

theorem prime_fourth_pow_sub_one_dvd_240 (p : ℕ) (hp : Nat.Prime p) (h : 7 ≤ p) : 240 ∣ p ^ 4 - 1 := by
  have h2 : p % 2 ≠ 0 := fun h => by have := hp.eq_one_or_self_of_dvd 2 (by omega); omega
  have h3 : p % 3 ≠ 0 := fun h => by have := hp.eq_one_or_self_of_dvd 3 (by omega); omega
  have h5 : p % 5 ≠ 0 := fun h => by have := hp.eq_one_or_self_of_dvd 5 (by omega); omega
  have e16 : p ^ 4 % 16 = 1 := by
    rw [Nat.pow_mod]
    exact (by decide : ∀ r < 16, r % 2 ≠ 0 → r ^ 4 % 16 = 1) _ (Nat.mod_lt _ (by norm_num)) (by omega)
  have e3 : p ^ 4 % 3 = 1 := by
    rw [Nat.pow_mod]
    exact (by decide : ∀ r < 3, r % 3 ≠ 0 → r ^ 4 % 3 = 1) _ (Nat.mod_lt _ (by norm_num)) (by omega)
  have e5 : p ^ 4 % 5 = 1 := by
    rw [Nat.pow_mod]
    exact (by decide : ∀ r < 5, r % 5 ≠ 0 → r ^ 4 % 5 = 1) _ (Nat.mod_lt _ (by norm_num)) (by omega)
  generalize p ^ 4 = N at e16 e3 e5 ⊢
  omega

theorem two_pow_add_three_modEq_seven (n : ℕ) : 2 ^ (n + 3) ≡ 2 ^ n [MOD 7] := by
  unfold Nat.ModEq
  rw [pow_add]
  omega

theorem int_sq_mod_ten (n : ℤ) : n ^ 2 % 10 = 0 ∨ n ^ 2 % 10 = 1 ∨ n ^ 2 % 10 = 4 ∨ n ^ 2 % 10 = 5 ∨ n ^ 2 % 10 = 6 ∨ n ^ 2 % 10 = 9 := by
  rw [sq, Int.mul_emod]
  have h0 : 0 ≤ n % 10 := by omega
  have h1 : n % 10 < 10 := by omega
  interval_cases n % 10 <;> omega

lemma sq_mod_eight_aux_xyz (n : ℤ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  rw [show n ^ 2 % 8 = (n % 8) ^ 2 % 8 from (Int.mod_modEq n 8).symm.pow 2]
  have h0 : 0 ≤ n % 8 := by omega
  have h1 : n % 8 < 8 := by omega
  generalize n % 8 = r at *
  interval_cases r <;> first | norm_num | decide

theorem sum_three_squares_mod_eight_ne_seven (x y z : ℤ) : (x ^ 2 + y ^ 2 + z ^ 2) % 8 ≠ 7 := by
  have := sq_mod_eight_aux_xyz x
  have := sq_mod_eight_aux_xyz y
  have := sq_mod_eight_aux_xyz z
  omega

theorem sixteen_dvd_odd_pow_four_sub_one (n : ℤ) (h : Odd n) : (16 : ℤ) ∣ n ^ 4 - 1 := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self k
  exact ⟨m * (2*k^2+2*k+1), by linear_combination (8*(2*k^2+2*k+1)) * hm⟩

theorem int_cube_mod_seven (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  rw [show n ^ 3 % 7 = (n % 7) ^ 3 % 7 from (Int.mod_modEq n 7).symm.pow 3]
  have : 0 ≤ n % 7 := by omega
  have : n % 7 < 7 := by omega
  generalize n % 7 = r at *
  interval_cases r <;> norm_num

theorem totient_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Nat.totient (p * q) = (p - 1) * (q - 1) := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr h), Nat.totient_prime hp, Nat.totient_prime hq]

theorem thirteen_dvd_pow_twenty_seven_sub_one (n : ℕ) : (13 : ℤ) ∣ 27 ^ n - 1 := by simpa using (Int.ModEq.pow n (by decide : (27:ℤ) ≡ 1 [ZMOD 13])).symm.dvd

theorem card_divisors_eq_two_iff_prime (n : ℕ) : (Nat.divisors n).card = 2 ↔ Nat.Prime n := by
  refine ⟨fun h => ?_, fun hp => by rw [hp.divisors]; exact Finset.card_pair hp.one_lt.ne⟩
  obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp h
  have hn0 : n ≠ 0 := by rintro rfl; simp at h
  have hn1 : n ≠ 1 := by rintro rfl; simp at h
  rw [Nat.prime_def_minFac]
  refine ⟨by omega, ?_⟩
  by_contra hm
  have hm1 := (Nat.minFac_prime hn1).one_lt.ne'
  have a1 : 1 ∈ n.divisors := by simp [hn0]
  have a2 : n.minFac ∈ n.divisors := by simp [hn0, Nat.minFac_dvd]
  have a3 : n ∈ n.divisors := by simp [hn0]
  simp only [hs, Finset.mem_insert, Finset.mem_singleton] at a1 a2 a3
  omega

lemma aux_sq_dvd_one_add_pow_zq (p : ℤ) (k : ℕ) : p ^ 2 ∣ (1 + p) ^ k - 1 - (k : ℤ) * p := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨(1 + p) * c + k, by push_cast; linear_combination (1 + p) * hc⟩

theorem sq_dvd_succ_pow_sub_one (n : ℕ) : (n : ℤ) ^ 2 ∣ ((n : ℤ) + 1) ^ n - 1 := by
  convert dvd_add (aux_sq_dvd_one_add_pow_zq (n : ℤ) n) (⟨1, by ring⟩ : (n : ℤ) ^ 2 ∣ (n : ℤ) * n) using 1
  rw [add_comm (1 : ℤ)]; ring

theorem int_fourth_pow_mod_three (n : ℤ) : n ^ 4 % 3 = 0 ∨ n ^ 4 % 3 = 1 := by
  have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases this with h | h | h <;> simp [pow_succ, Int.mul_emod, h]

theorem coprime_of_mul_modEq_one (a b n : ℕ) (h : a * b ≡ 1 [MOD n]) : Nat.Coprime a n := Nat.coprime_of_mul_modEq_one b h

theorem coprime_mul_succ_two_mul_add_one (n : ℕ) : Nat.Coprime (n * (n + 1)) (2 * n + 1) := Nat.coprime_mul_iff_left.2 ⟨by rw [show 2*n+1 = 1+2*n by omega]; simp, by rw [show 2*n+1 = n+(n+1) by omega]; simp⟩

theorem sum_properDivisors_prime (p : ℕ) (hp : Nat.Prime p) : ∑ i ∈ Nat.properDivisors p, i = 1 := by simp [hp.properDivisors]

theorem gcd_self_add_two_dvd_two (n : ℕ) : Nat.gcd n (n + 2) ∣ 2 := (Nat.dvd_add_right (Nat.gcd_dvd_left n (n + 2))).mp (Nat.gcd_dvd_right _ _)

theorem zmod_isUnit_iff_coprime (a n : ℕ) : IsUnit (a : ZMod n) ↔ Nat.Coprime a n := ZMod.isUnit_iff_coprime a n

theorem prime_dvd_central_binom_of_lt_le (p n : ℕ) (hp : Nat.Prime p) (h1 : n < p) (h2 : p ≤ 2 * n) : p ∣ Nat.choose (2 * n) n := hp.dvd_choose h1 (by omega) h2

end NumberTheory
