import Mathlib

namespace NumberTheory

theorem two_pow_add_three_modEq_seven (n : ℕ) : 2 ^ (n + 3) ≡ 2 ^ n [MOD 7] := by simpa [pow_add] using Nat.ModEq.mul_left (2 ^ n) (show 2 ^ 3 ≡ 1 [MOD 7] by decide)

theorem int_fourth_pow_mod_three (n : ℤ) : n ^ 4 % 3 = 0 ∨ n ^ 4 % 3 = 1 := by
  have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases this with h | h | h <;> simp [pow_succ, Int.mul_emod, h]

lemma sq_mod_eight_aux (x : ℤ) : x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4 := by
  rw [pow_two, Int.mul_emod]
  have : x % 8 < 8 := by omega
  have : 0 ≤ x % 8 := by omega
  interval_cases x % 8 <;> omega

theorem sum_three_squares_mod_eight_ne_seven (x y z : ℤ) : (x ^ 2 + y ^ 2 + z ^ 2) % 8 ≠ 7 := by
  have := sq_mod_eight_aux x
  have := sq_mod_eight_aux y
  have := sq_mod_eight_aux z
  omega

theorem prime_dvd_central_binom_of_lt_le (p n : ℕ) (hp : Nat.Prime p) (h1 : n < p) (h2 : p ≤ 2 * n) : p ∣ Nat.choose (2 * n) n := hp.dvd_choose h1 (by omega) h2

theorem gcd_dvd_of_lin_comb {x y a b c : ℕ} (h : a * x = b * y + c) : Nat.gcd x y ∣ c := by
  have h1 := (Nat.gcd_dvd_left x y).mul_left a
  have h2 := (Nat.gcd_dvd_right x y).mul_left b
  rw [h] at h1
  exact (Nat.dvd_add_right h2).1 h1

theorem gcd_self_add_two_dvd_two (n : ℕ) : Nat.gcd n (n + 2) ∣ 2 := by
  rw [Nat.gcd_comm]
  exact gcd_dvd_of_lin_comb (a := 1) (b := 1) (by ring)

theorem int_cube_mod_seven (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  have this : (n % 7)^3 % 7 = n^3 % 7 := (((Int.mod_modEq n 7).pow 3) : _)
  rw [← this]
  obtain ⟨a, b⟩ : 0 ≤ n % 7 ∧ n % 7 < 7 := by omega
  interval_cases n % 7 <;> norm_num

theorem exists_prime_between_and_factorial_succ (n : ℕ) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ Nat.factorial n + 1 := by
  have hp := Nat.minFac_prime (by have := n.factorial_pos; omega : n.factorial + 1 ≠ 1)
  exact ⟨_, hp, not_le.1 fun h => hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (Nat.dvd_factorial hp.pos h)).1 (Nat.minFac_dvd _))), Nat.minFac_le (Nat.succ_pos _)⟩

theorem int_pow_prime_sub_one_modEq_one (p : ℕ) (hp : Nat.Prime p) (a : ℤ) (h : ¬ (p : ℤ) ∣ a) : a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ)] := Int.ModEq.pow_card_sub_one_eq_one hp ((Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp).irreducible).2 h).symm

theorem modEq_lcm_of_modEq_of_modEq (a b m n : ℕ) (hm : a ≡ b [MOD m]) (hn : a ≡ b [MOD n]) : a ≡ b [MOD Nat.lcm m n] := by
  rw [Nat.modEq_iff_dvd] at *
  exact Int.natCast_dvd.mpr (Nat.lcm_dvd (Int.natCast_dvd.mp hm) (Int.natCast_dvd.mp hn))

theorem sum_divisors_twenty : ∑ d ∈ Nat.divisors 20, d = 42 := rfl

theorem prime_succ_prime_eq_two (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : q = p + 1) : p = 2 := by
  have := hp.eq_one_or_self_of_dvd 2
  have := hq.eq_one_or_self_of_dvd 2
  have := hp.one_lt
  omega

theorem int_sq_mod_ten (n : ℤ) : n ^ 2 % 10 = 0 ∨ n ^ 2 % 10 = 1 ∨ n ^ 2 % 10 = 4 ∨ n ^ 2 % 10 = 5 ∨ n ^ 2 % 10 = 6 ∨ n ^ 2 % 10 = 9 := by
  rw [pow_two, Int.mul_emod]
  have : 0 ≤ n % 10 := by omega
  have : n % 10 < 10 := by omega
  interval_cases n % 10 <;> omega

theorem thirteen_dvd_pow_twenty_seven_sub_one (n : ℕ) : (13 : ℤ) ∣ 27 ^ n - 1 := by rw [← one_pow n]; exact dvd_trans (by norm_num) (sub_dvd_pow_sub_pow _ _ n)

theorem sum_properDivisors_prime (p : ℕ) (hp : Nat.Prime p) : ∑ i ∈ Nat.properDivisors p, i = 1 := by simp [hp.properDivisors]

theorem prime_fourth_pow_sub_one_dvd_240 (p : ℕ) (hp : Nat.Prime p) (h : 7 ≤ p) : 240 ∣ p ^ 4 - 1 := by
  have h2 : ¬ 2 ∣ p := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
  have h3 : ¬ 3 ∣ p := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  have h5 : ¬ 5 ∣ p := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 5 hd with h | h <;> omega
  have a : p ^ 4 % 240 = 1 := by
    rw [Nat.pow_mod]
    have : p % 240 < 240 := by omega
    interval_cases h : p % 240 <;> first | omega | norm_num
  generalize p ^ 4 = x at *
  omega

theorem sixteen_dvd_iff_sixteen_dvd_mod_ten_thousand (n : ℕ) : 16 ∣ n ↔ 16 ∣ n % 10000 := by
  omega

theorem thirteen_dvd_four_pow_add_three_pow (n : ℕ) : 13 ∣ 4 ^ (2 * n + 1) + 3 ^ (n + 2) := by
  have h : 16 ^ n % 13 = 3 ^ n % 13 := Nat.ModEq.pow n (by decide)
  norm_num [pow_succ, pow_mul, pow_add]
  generalize 16 ^ n = a at *
  generalize 3 ^ n = b at *
  omega

theorem coprime_mul_succ_two_mul_add_one (n : ℕ) : Nat.Coprime (n * (n + 1)) (2 * n + 1) := by
  rw [Nat.coprime_mul_iff_left, show 2*n+1 = n+(n+1) by omega]
  exact ⟨Nat.coprime_self_add_right.2 (Nat.coprime_self_add_right.2 (Nat.coprime_one_right n)),
    Nat.coprime_add_self_right.2 (Nat.coprime_self_add_left.2 (Nat.coprime_one_left n))⟩

theorem two_pow_mod_nine_mem (n : ℕ) : 2 ^ n % 9 = 1 ∨ 2 ^ n % 9 = 2 ∨ 2 ^ n % 9 = 4 ∨ 2 ^ n % 9 = 5 ∨ 2 ^ n % 9 = 7 ∨ 2 ^ n % 9 = 8 := by
  induction n with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

lemma sq_dvd_succ_pow_aux (a : ℤ) (m : ℕ) : a ^ 2 ∣ (a + 1) ^ m - 1 - (m : ℤ) * a := by
  induction m with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨(a + 1) * c + k, by push_cast; linear_combination (a + 1) * hc⟩

theorem sq_dvd_succ_pow_sub_one (n : ℕ) : (n : ℤ) ^ 2 ∣ ((n : ℤ) + 1) ^ n - 1 := by
  have := dvd_add (sq_dvd_succ_pow_aux (n : ℤ) n) (⟨1, by ring⟩ : (n : ℤ) ^ 2 ∣ n * n)
  rwa [sub_add_cancel] at this

theorem prime_triple_p_add_two_add_four (p : ℕ) (hp : Nat.Prime p) (h2 : Nat.Prime (p + 2)) (h4 : Nat.Prime (p + 4)) : p = 3 := by
  have := hp.two_le
  rcases (by omega : 3 ∣ p ∨ 3 ∣ p + 2 ∨ 3 ∣ p + 4) with h | h | h
  · have := hp.eq_one_or_self_of_dvd 3 h; omega
  · have := h2.eq_one_or_self_of_dvd 3 h; omega
  · have := h4.eq_one_or_self_of_dvd 3 h; omega

theorem sixteen_dvd_odd_pow_four_sub_one (n : ℤ) (h : Odd n) : (16 : ℤ) ∣ n ^ 4 - 1 := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
  · exact ⟨16*m^4 + 16*m^3 + 6*m^2 + m, by ring⟩
  · exact ⟨16*m^4 + 48*m^3 + 54*m^2 + 27*m + 5, by ring⟩

theorem two_pow_hundred_mod_seven : 2 ^ 100 % 7 = 2 := rfl

theorem gcd_three_mul_add_two_five_mul_add_three (n : ℕ) : Nat.gcd (3 * n + 2) (5 * n + 3) = 1 := Nat.dvd_one.1 (gcd_dvd_of_lin_comb (a := 5) (b := 3) (by ring))

theorem totient_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Nat.totient (p * q) = (p - 1) * (q - 1) := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).2 h), Nat.totient_prime hp, Nat.totient_prime hq]

theorem card_divisors_eq_two_iff_prime (n : ℕ) : (Nat.divisors n).card = 2 ↔ Nat.Prime n := by
  constructor
  · intro h
    have hn0 : n ≠ 0 := by rintro rfl; simp at h
    have hn1 : n ≠ 1 := by rintro rfl; simp at h
    have hsub : ({1, n} : Finset ℕ) ⊆ Nat.divisors n := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx <;> rw [hx] <;> simp [hn0]
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [h, Finset.card_pair (Ne.symm hn1)])
    first | rw [Nat.prime_def] | rw [Nat.prime_def_lt'']
    refine ⟨by omega, fun m hm => ?_⟩
    have hmem : m ∈ Nat.divisors n := Nat.mem_divisors.2 ⟨hm, hn0⟩
    rw [← heq] at hmem
    simpa using hmem
  · intro hp
    rw [hp.divisors]
    exact Finset.card_pair hp.one_lt.ne

theorem totient_thirty_six : Nat.totient 36 = 12 := by decide

theorem coprime_of_mul_modEq_one (a b n : ℕ) (h : a * b ≡ 1 [MOD n]) : Nat.Coprime a n := Nat.coprime_of_mul_modEq_one b h

lemma sq_mod_three_aux2 (x : ℤ) : (x % 3 = 0 ∧ x^2 % 3 = 0) ∨ x^2 % 3 = 1 := by
  have h : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rw [sq, Int.mul_emod]
  rcases h with h | h | h <;> simp [h]

theorem three_dvd_both_of_dvd_sum_two_squares (a b : ℤ) (h : (3 : ℤ) ∣ a ^ 2 + b ^ 2) : (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b := by
  have := sq_mod_three_aux2 a
  have := sq_mod_three_aux2 b
  omega

theorem zmod_isUnit_iff_coprime (a n : ℕ) : IsUnit (a : ZMod n) ↔ Nat.Coprime a n := ZMod.isUnit_iff_coprime a n

theorem not_prime_two_pow_odd_add_one (n : ℕ) (h : 1 ≤ n) : ¬ Nat.Prime (2 ^ (2 * n + 1) + 1) := by
  intro hp
  have h : 2 ^ (2 * n + 1) = 2 * 4 ^ n := by
    rw [pow_succ, pow_mul]; ring
  have h4 : 4 ^ n % 3 = 1 := by
    rw [Nat.pow_mod]; norm_num
  have h5 : 4 ≤ 4 ^ n := Nat.le_self_pow (by omega) 4
  rw [h] at hp
  have := hp.eq_one_or_self_of_dvd 3 (by omega)
  omega

theorem zmod_mul_pow_sub_two_eq_one (p : ℕ) [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) : a * a ^ (p - 2) = 1 := by
  rw [← pow_succ', ← ZMod.pow_card_sub_one_eq_one ha]
  congr 1
  have := (Fact.out : p.Prime).two_le
  omega

end NumberTheory
