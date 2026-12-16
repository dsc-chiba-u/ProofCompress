import Mathlib

namespace NumberTheory

theorem dvd_mul_pow_sub_of_dvd_sub_one (m a b : ℤ) (k : ℕ) (h : m ∣ a - 1) :
    m ∣ b * a ^ k - b := by
  simpa [mul_sub] using (h.trans (sub_dvd_pow_sub_pow a 1 k)).mul_left b

theorem two_pow_add_three_modEq_seven (n : ℕ) : 2 ^ (n + 3) ≡ 2 ^ n [MOD 7] := by
  refine (Nat.modEq_iff_dvd.2 ?_).symm
  simpa [pow_add] using dvd_mul_pow_sub_of_dvd_sub_one 7 8 (2 ^ n) 1 (by norm_num)

theorem pow_mod_residue (m : ℤ) (k : ℕ) (n : ℤ) (hm : 0 < m) :
    ∃ r : ℤ, 0 ≤ r ∧ r < m ∧ n ^ k % m = r ^ k % m :=
  ⟨n % m, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hm,
    ((Int.mod_modEq n m).pow k).symm⟩

theorem int_fourth_pow_mod_three (n : ℤ) : n ^ 4 % 3 = 0 ∨ n ^ 4 % 3 = 1 := by
  obtain ⟨r, h0, h1, h⟩ := pow_mod_residue 3 4 n (by norm_num)
  rw [h]
  interval_cases r <;> norm_num

lemma sq_mod_eight_aux (x : ℤ) : x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4 := by
  obtain ⟨r, h0, h1, h⟩ := pow_mod_residue 8 2 x (by norm_num)
  rw [h]
  interval_cases r <;> norm_num

theorem sum_three_squares_mod_eight_ne_seven (x y z : ℤ) : (x ^ 2 + y ^ 2 + z ^ 2) % 8 ≠ 7 := by
  have hx := sq_mod_eight_aux x
  have hy := sq_mod_eight_aux y
  have hz := sq_mod_eight_aux z
  generalize x^2 = a at *
  generalize y^2 = b at *
  generalize z^2 = c at *
  omega

theorem prime_dvd_central_binom_of_lt_le (p n : ℕ) (hp : Nat.Prime p) (h1 : n < p) (h2 : p ≤ 2 * n) : p ∣ Nat.choose (2 * n) n := by
  have h : p ∣ (2*n).factorial := (hp.dvd_factorial).2 h2
  have e := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
  have h3 : 2*n - n = n := by omega
  rw [h3] at e
  rw [← e] at h
  have hn : ¬ p ∣ n.factorial := fun hd => absurd ((hp.dvd_factorial).1 hd) (by omega)
  rcases (Nat.Prime.dvd_mul hp).1 h with h | h
  · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact h
    · exact absurd h hn
  · exact absurd h hn

theorem gcd_dvd_of_lin_eq (a b x y c : ℕ) (h : x * a = y * b + c) : Nat.gcd a b ∣ c := by
  have h3 := (Nat.gcd_dvd_left a b).mul_left x
  rw [h] at h3
  exact (Nat.dvd_add_right ((Nat.gcd_dvd_right a b).mul_left y)).1 h3

theorem gcd_self_add_two_dvd_two (n : ℕ) : Nat.gcd n (n + 2) ∣ 2 := by
  rw [Nat.gcd_comm]
  exact gcd_dvd_of_lin_eq (n + 2) n 1 1 2 (by ring)

theorem int_cube_mod_seven (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  obtain ⟨r, h0, h1, h⟩ := pow_mod_residue 7 3 n (by norm_num)
  rw [h]
  interval_cases r <;> norm_num

theorem exists_prime_between_and_factorial_succ (n : ℕ) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ Nat.factorial n + 1 := by
  have hne : Nat.factorial n + 1 ≠ 1 := by
    have := Nat.factorial_pos n
    omega
  have hp : Nat.Prime (Nat.minFac (Nat.factorial n + 1)) := Nat.minFac_prime hne
  refine ⟨Nat.minFac (Nat.factorial n + 1), hp, ?_, Nat.minFac_le (Nat.succ_pos _)⟩
  by_contra hlt
  have hle : Nat.minFac (Nat.factorial n + 1) ≤ n := by omega
  have h1 : Nat.minFac (Nat.factorial n + 1) ∣ Nat.factorial n := Nat.dvd_factorial hp.pos hle
  have h2 : Nat.minFac (Nat.factorial n + 1) ∣ Nat.factorial n + 1 := Nat.minFac_dvd _
  have h3 : Nat.minFac (Nat.factorial n + 1) ∣ 1 := (Nat.dvd_add_right h1).1 h2
  exact hp.one_lt.ne' (Nat.dvd_one.1 h3)

theorem int_pow_prime_sub_one_modEq_one (p : ℕ) (hp : Nat.Prime p) (a : ℤ) (h : ¬ (p : ℤ) ∣ a) : a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ)] := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h2 : IsCoprime (p : ℤ) a := (Irreducible.coprime_iff_not_dvd hpz.irreducible).2 h
  exact Int.ModEq.pow_card_sub_one_eq_one hp h2.symm

theorem modEq_lcm_of_modEq_of_modEq (a b m n : ℕ) (hm : a ≡ b [MOD m]) (hn : a ≡ b [MOD n]) : a ≡ b [MOD Nat.lcm m n] := by
  rw [Nat.modEq_iff_dvd] at hm hn ⊢
  have h1 : m ∣ (↑b - ↑a : ℤ).natAbs := Int.natCast_dvd.mp hm
  have h2 : n ∣ (↑b - ↑a : ℤ).natAbs := Int.natCast_dvd.mp hn
  exact Int.natCast_dvd.mpr (Nat.lcm_dvd h1 h2)

theorem sum_divisors_twenty : ∑ d ∈ Nat.divisors 20, d = 42 := by
  decide

theorem prime_mod_dichotomy {n : ℕ} (hn : n.Prime) (k : ℕ) : 2 ≤ n ∧ (n % (k + 2) ≠ 0 ∨ n = k + 2) := by
  refine ⟨hn.two_le, ?_⟩
  by_cases h : n % (k + 2) = 0
  · rcases hn.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
  · exact .inl h

theorem prime_succ_prime_eq_two (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : q = p + 1) : p = 2 := by
  have := prime_mod_dichotomy hp 0
  have := prime_mod_dichotomy hq 0
  omega

theorem int_sq_mod_ten (n : ℤ) : n ^ 2 % 10 = 0 ∨ n ^ 2 % 10 = 1 ∨ n ^ 2 % 10 = 4 ∨ n ^ 2 % 10 = 5 ∨ n ^ 2 % 10 = 6 ∨ n ^ 2 % 10 = 9 := by
  obtain ⟨r, h0, h1, h⟩ := pow_mod_residue 10 2 n (by norm_num)
  rw [h]
  interval_cases r <;> norm_num

theorem thirteen_dvd_pow_twenty_seven_sub_one (n : ℕ) : (13 : ℤ) ∣ 27 ^ n - 1 := by
  simpa using dvd_mul_pow_sub_of_dvd_sub_one 13 27 1 n (by norm_num)

theorem sum_properDivisors_prime (p : ℕ) (hp : Nat.Prime p) : ∑ i ∈ Nat.properDivisors p, i = 1 := by
  rw [Nat.Prime.properDivisors hp]
  simp

theorem prime_fourth_pow_sub_one_dvd_240 (p : ℕ) (hp : Nat.Prime p) (h : 7 ≤ p) : 240 ∣ p ^ 4 - 1 := by
  have h2 : ¬ 2 ∣ p := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
  have h3 : ¬ 3 ∣ p := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  have h5 : ¬ 5 ∣ p := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 5 hd with h | h <;> omega
  have a16 : p ^ 4 % 16 = 1 := by
    rw [Nat.pow_mod]
    have : p % 16 < 16 := Nat.mod_lt _ (by norm_num)
    interval_cases h : p % 16 <;> first | omega | norm_num
  have a3 : p ^ 4 % 3 = 1 := by
    rw [Nat.pow_mod]
    have : p % 3 < 3 := Nat.mod_lt _ (by norm_num)
    interval_cases h : p % 3 <;> first | omega | norm_num
  have a5 : p ^ 4 % 5 = 1 := by
    rw [Nat.pow_mod]
    have : p % 5 < 5 := Nat.mod_lt _ (by norm_num)
    interval_cases h : p % 5 <;> first | omega | norm_num
  generalize p ^ 4 = x at *
  omega

theorem sixteen_dvd_iff_sixteen_dvd_mod_ten_thousand (n : ℕ) : 16 ∣ n ↔ 16 ∣ n % 10000 := by
  omega

theorem thirteen_dvd_four_pow_add_three_pow (n : ℕ) : 13 ∣ 4 ^ (2 * n + 1) + 3 ^ (n + 2) := by
  have e1 : 4 ^ (2 * n + 1) = 4 * 16 ^ n := by
    rw [pow_succ, pow_mul]; ring
  have e2 : 3 ^ (n + 2) = 9 * 3 ^ n := by
    rw [pow_add]; ring
  have h : 16 ^ n % 13 = 3 ^ n % 13 :=
    Nat.ModEq.pow n (show 16 ≡ 3 [MOD 13] by decide)
  rw [e1, e2]
  generalize 16 ^ n = a at *
  generalize 3 ^ n = b at *
  omega

theorem coprime_mul_succ_two_mul_add_one (n : ℕ) : Nat.Coprime (n * (n + 1)) (2 * n + 1) := by
  have h1 : Nat.Coprime (2 * n + 1) n := Nat.dvd_one.1 (gcd_dvd_of_lin_eq (2 * n + 1) n 1 2 1 (by ring))
  have h2 : Nat.Coprime (n + 1) (2 * n + 1) := Nat.dvd_one.1 (gcd_dvd_of_lin_eq (n + 1) (2 * n + 1) 2 1 1 (by ring))
  exact Nat.coprime_mul_iff_left.2 ⟨h1.symm, h2⟩

theorem two_pow_mod_nine_mem (n : ℕ) : 2 ^ n % 9 = 1 ∨ 2 ^ n % 9 = 2 ∨ 2 ^ n % 9 = 4 ∨ 2 ^ n % 9 = 5 ∨ 2 ^ n % 9 = 7 ∨ 2 ^ n % 9 = 8 := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    generalize 2 ^ k = x at *
    omega

lemma sq_dvd_succ_pow_aux (a : ℤ) (m : ℕ) : a ^ 2 ∣ (a + 1) ^ m - 1 - (m : ℤ) * a := by
  induction m with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨(a + 1) * c + k, ?_⟩
    have h : (a + 1) ^ k = a ^ 2 * c + 1 + (k : ℤ) * a := by linarith
    push_cast
    rw [pow_succ, h]
    ring

theorem sq_dvd_succ_pow_sub_one (n : ℕ) : (n : ℤ) ^ 2 ∣ ((n : ℤ) + 1) ^ n - 1 := by
  have h := sq_dvd_succ_pow_aux (n : ℤ) n
  have h2 : (n : ℤ) ^ 2 ∣ (n : ℤ) * n := ⟨1, by ring⟩
  have e : ((n : ℤ) + 1) ^ n - 1 = (((n : ℤ) + 1) ^ n - 1 - (n : ℤ) * n) + (n : ℤ) * n := by ring
  rw [e]
  exact dvd_add h h2

theorem prime_triple_p_add_two_add_four (p : ℕ) (hp : Nat.Prime p) (h2 : Nat.Prime (p + 2)) (h4 : Nat.Prime (p + 4)) : p = 3 := by
  have := prime_mod_dichotomy hp 1
  have := prime_mod_dichotomy h2 1
  have := prime_mod_dichotomy h4 1
  omega

theorem sixteen_dvd_odd_pow_four_sub_one (n : ℤ) (h : Odd n) : (16 : ℤ) ∣ n ^ 4 - 1 := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨m, hm⟩ : ∃ m, n = 4*m+1 ∨ n = 4*m+3 := ⟨k/2, by omega⟩
  rcases hm with hm | hm
  · subst hm
    exact ⟨16*m^4 + 16*m^3 + 6*m^2 + m, by ring⟩
  · subst hm
    exact ⟨16*m^4 + 48*m^3 + 54*m^2 + 27*m + 5, by ring⟩

theorem two_pow_hundred_mod_seven : 2 ^ 100 % 7 = 2 := by
  norm_num

theorem gcd_three_mul_add_two_five_mul_add_three (n : ℕ) : Nat.gcd (3 * n + 2) (5 * n + 3) = 1 := Nat.dvd_one.1 (gcd_dvd_of_lin_eq (3 * n + 2) (5 * n + 3) 5 3 1 (by ring))

theorem totient_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Nat.totient (p * q) = (p - 1) * (q - 1) := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).2 h), Nat.totient_prime hp, Nat.totient_prime hq]

theorem card_divisors_eq_two_iff_prime (n : ℕ) : (Nat.divisors n).card = 2 ↔ Nat.Prime n := by
  constructor
  · intro h
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at h
    have hn1 : n ≠ 1 := by
      rintro rfl
      simp at h
    have hsub : ({1, n} : Finset ℕ) ⊆ Nat.divisors n := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx
      · rw [hx]; simp [hn0]
      · rw [hx]; simp [hn0]
    have hcard : ({1, n} : Finset ℕ).card = 2 := Finset.card_pair (Ne.symm hn1)
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [h, hcard])
    first | rw [Nat.prime_def] | rw [Nat.prime_def_lt'']
    refine ⟨by omega, fun m hm => ?_⟩
    have hmem : m ∈ Nat.divisors n := Nat.mem_divisors.2 ⟨hm, hn0⟩
    rw [← heq] at hmem
    simpa using hmem
  · intro hp
    rw [Nat.Prime.divisors hp]
    exact Finset.card_pair hp.one_lt.ne

theorem totient_thirty_six : Nat.totient 36 = 12 := by
  have h4 : Nat.totient 4 = 2 := by
    first
      | decide
      | simpa using Nat.totient_prime_pow Nat.prime_two (show 0 < 2 by norm_num)
  have h9 : Nat.totient 9 = 6 := by
    first
      | decide
      | simpa using Nat.totient_prime_pow Nat.prime_three (show 0 < 2 by norm_num)
  rw [show (36:ℕ) = 4 * 9 by norm_num, Nat.totient_mul (by norm_num), h4, h9]

theorem coprime_of_mul_modEq_one (a b n : ℕ) (h : a * b ≡ 1 [MOD n]) : Nat.Coprime a n := by
  have h1 : Nat.gcd (a * b) n = Nat.gcd 1 n := Nat.ModEq.gcd_eq h
  have h2 : Nat.Coprime (a * b) n := by
    unfold Nat.Coprime
    rw [h1]
    simp
  exact (Nat.coprime_mul_iff_left.1 h2).1

lemma sq_mod_three_aux2 (x : ℤ) : (x % 3 = 0 ∧ x^2 % 3 = 0) ∨ x^2 % 3 = 1 := by
  have h : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  obtain ⟨k, hk⟩ : ∃ k, x = 3*k + x % 3 := ⟨x/3, by omega⟩
  rcases h with h | h | h
  · left
    refine ⟨h, ?_⟩
    rw [h] at hk
    rw [hk]
    have e : (3*k+0)^2 = 3*(3*k^2) := by ring
    rw [e]
    omega
  · right
    rw [h] at hk
    rw [hk]
    have e : (3*k+1)^2 = 3*(3*k^2+2*k) + 1 := by ring
    rw [e]
    generalize 3*k^2+2*k = m
    omega
  · right
    rw [h] at hk
    rw [hk]
    have e : (3*k+2)^2 = 3*(3*k^2+4*k+1) + 1 := by ring
    rw [e]
    generalize 3*k^2+4*k+1 = m
    omega

theorem three_dvd_both_of_dvd_sum_two_squares (a b : ℤ) (h : (3 : ℤ) ∣ a ^ 2 + b ^ 2) : (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b := by
  have ha := sq_mod_three_aux2 a
  have hb := sq_mod_three_aux2 b
  generalize a^2 = x at *
  generalize b^2 = y at *
  omega

theorem zmod_isUnit_iff_coprime (a n : ℕ) : IsUnit (a : ZMod n) ↔ Nat.Coprime a n := by
  first
    | exact ZMod.isUnit_iff_coprime a n
    | exact (ZMod.isUnit_iff_coprime a n)
    | simpa using ZMod.isUnit_iff_coprime a n

theorem not_prime_two_pow_odd_add_one (n : ℕ) (h : 1 ≤ n) : ¬ Nat.Prime (2 ^ (2 * n + 1) + 1) := by
  intro hp
  have h : 2 ^ (2 * n + 1) = 2 * 4 ^ n := by
    rw [pow_succ, pow_mul]; ring
  have h4 : 4 ^ n % 3 = 1 := by
    rw [Nat.pow_mod]; norm_num
  have h5 : 4 ≤ 4 ^ n := Nat.le_self_pow (by omega) 4
  rw [h] at hp
  have h3 : 3 ∣ 2 * 4 ^ n + 1 := by
    generalize 4 ^ n = x at *
    omega
  rcases hp.eq_one_or_self_of_dvd 3 h3 with h' | h'
  · omega
  · omega

theorem zmod_mul_pow_sub_two_eq_one (p : ℕ) [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) : a * a ^ (p - 2) = 1 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have e : p - 1 = p - 2 + 1 := by omega
  rw [← pow_succ', ← e]
  exact ZMod.pow_card_sub_one_eq_one ha

end NumberTheory
