import Mathlib

namespace NumberTheory

theorem two_dvd_mul_succ (n : ℕ) : 2 ∣ n * (n + 1) := by
  exact even_iff_two_dvd.mp (Nat.even_mul_succ_self n)

theorem prime_mod_six_one_or_five (p : ℕ) (hp : p.Prime) (h : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    omega
  have h3 : ¬ 3 ∣ p := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    omega
  omega

theorem lt_of_prime_dvd_factorial_add_one (p n : ℕ) (hp : p.Prime) (h : p ∣ Nat.factorial n + 1) : n < p := by
  by_contra hn
  push_neg at hn
  have h1 : p ∣ Nat.factorial n := Nat.dvd_factorial hp.pos hn
  have h2 : p ∣ 1 := (Nat.dvd_add_right h1).mp h
  exact hp.not_dvd_one h2

theorem seven_dvd_eight_pow_sub_one (n : ℕ) : (7 : ℤ) ∣ 8 ^ n - 1 := by
  have h := sub_dvd_pow_sub_pow (8:ℤ) 1 n
  rw [one_pow] at h
  have e : (8:ℤ) - 1 = 7 := by norm_num
  rw [e] at h
  exact h

theorem four_pow_mod_three (n : ℕ) : 4 ^ n % 3 = 1 := by
  rw [Nat.pow_mod]
  norm_num

theorem sq_mod_three_zero_or_one (n : ℤ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;> rw [pow_two, Int.mul_emod, h] <;> norm_num

theorem sum_proper_divisors_28 : ∑ i ∈ Nat.properDivisors 28, i = 28 := by
  first
    | decide
    | rfl
    | simp [Nat.properDivisors, Finset.sum_filter, Finset.sum_range_succ]

theorem coprime_consecutive_odds (n : ℕ) : Nat.Coprime (2 * n + 1) (2 * n + 3) := by
  unfold Nat.Coprime
  have key : ∀ d : ℕ, d ∣ 2*n+1 → d ∣ 2*n+3 → d = 1 := by
    intro d h1 h2
    have h3 : d ∣ 2 := by
      have e : 2*n+3 = (2*n+1)+2 := by omega
      rw [e] at h2
      exact (Nat.dvd_add_right h1).mp h2
    have hpos : 0 < d := Nat.pos_of_dvd_of_pos h1 (by omega)
    have hle : d ≤ 2 := Nat.le_of_dvd (by norm_num) h3
    interval_cases d
    · rfl
    · omega
  exact key _ (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

theorem not_three_dvd_sq_add_self_add_two (n : ℤ) : ¬ (3 : ℤ) ∣ n ^ 2 + n + 2 := by
  intro h
  have h3 : (n^2 + n + 2) % 3 = 0 := Int.emod_eq_zero_of_dvd h
  have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases this with h0 | h1 | h2
  · simp [pow_two, Int.add_emod, Int.mul_emod, h0] at h3
  · simp [pow_two, Int.add_emod, Int.mul_emod, h1] at h3
  · simp [pow_two, Int.add_emod, Int.mul_emod, h2] at h3

theorem sum_three_squares_mod_eight_ne_seven (a b c : ℤ) : (a ^ 2 + b ^ 2 + c ^ 2) % 8 ≠ 7 := by
  have key : ∀ x : ℤ, x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4 := by
    intro x
    have h : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
    rcases h with h | h | h | h | h | h | h | h <;>
      simp [pow_two, Int.mul_emod, h]
  have ha := key a
  have hb := key b
  have hc := key c
  generalize a^2 = p at *
  generalize b^2 = q at *
  generalize c^2 = r at *
  omega

theorem sum_three_cubes_mod_nine_ne_four_five (a b c : ℤ) : (a ^ 3 + b ^ 3 + c ^ 3) % 9 ≠ 4 ∧ (a ^ 3 + b ^ 3 + c ^ 3) % 9 ≠ 5 := by
  have h : ∀ x : ℤ, x^3 % 9 = 0 ∨ x^3 % 9 = 1 ∨ x^3 % 9 = 8 := by
    intro x
    have hx : x % 9 = 0 ∨ x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 3 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨ x % 9 = 6 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
    have e : ∃ m : ℤ, x^3 = 9*m + (x%9)^3 := by
      refine ⟨81*(x/9)^3 + 27*(x/9)^2*(x%9) + 3*(x/9)*(x%9)^2, ?_⟩
      have h9 : x = 9*(x/9) + x%9 := by omega
      conv_lhs => rw [h9]
      ring
    obtain ⟨m, hm⟩ := e
    generalize x^3 = y at hm ⊢
    rcases hx with hx | hx | hx | hx | hx | hx | hx | hx | hx <;>
    · rw [hx] at hm
      norm_num at hm
      omega
  have ha := h a
  have hb := h b
  have hc := h c
  generalize a^3 = p at ha ⊢
  generalize b^3 = q at hb ⊢
  generalize c^3 = r at hc ⊢
  constructor <;> omega

theorem square_last_digit_excluded (n : ℕ) : n ^ 2 % 10 ≠ 2 ∧ n ^ 2 % 10 ≠ 3 ∧ n ^ 2 % 10 ≠ 7 ∧ n ^ 2 % 10 ≠ 8 := by
  have h := Nat.pow_mod n 2 10
  have hr : n % 10 < 10 := Nat.mod_lt _ (by norm_num)
  rw [h]
  generalize n % 10 = r at hr ⊢
  interval_cases r <;> simp

theorem thirteen_dvd_three_pow_three_mul_sub_one (n : ℕ) : (13 : ℤ) ∣ 3 ^ (3 * n) - 1 := by
  have h : (27:ℤ) - 1 ∣ 27 ^ n - 1 ^ n := sub_dvd_pow_sub_pow _ _ _
  rw [one_pow] at h
  have h2 : (3:ℤ) ^ (3 * n) = 27 ^ n := by
    rw [pow_mul]; norm_num
  rw [h2]
  have h3 : (13:ℤ) ∣ 27 - 1 := ⟨2, by norm_num⟩
  exact dvd_trans h3 h

theorem sum_mul_factorial_add_one (n : ℕ) : (∑ i ∈ Finset.range n, i * Nat.factorial i) + 1 = Nat.factorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ]
    calc (∑ i ∈ Finset.range n, i * Nat.factorial i) + n * Nat.factorial n + 1
        = ((∑ i ∈ Finset.range n, i * Nat.factorial i) + 1) + n * Nat.factorial n := by ring
      _ = Nat.factorial n + n * Nat.factorial n := by rw [ih]
      _ = (n + 1) * Nat.factorial n := by ring

theorem int_gcd_sq_add_one_dvd_two (n : ℤ) : (Int.gcd (n ^ 2 + 1) (n + 1) : ℤ) ∣ 2 := by
  have h1 : (Int.gcd (n^2+1) (n+1) : ℤ) ∣ n^2+1 := Int.gcd_dvd_left ..
  have h2 : (Int.gcd (n^2+1) (n+1) : ℤ) ∣ n+1 := Int.gcd_dvd_right ..
  have h3 : (Int.gcd (n^2+1) (n+1) : ℤ) ∣ (n^2+1) - (n+1)*(n-1) :=
    dvd_sub h1 (dvd_mul_of_dvd_left h2 _)
  have h4 : (n^2+1) - (n+1)*(n-1) = 2 := by ring
  rw [h4] at h3
  exact h3

theorem prime_sq_mod_eight_of_ne_two (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p ^ 2 % 8 = 1 := by
  have h2 : p % 2 = 1 := by
    by_contra hc
    have h0 : p % 2 = 0 := by omega
    have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    exact h this.symm
  have h8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rw [Nat.pow_mod]
  rcases h8 with h8 | h8 | h8 | h8 <;> simp [h8]

theorem prime_mod_four_one_or_three (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p % 4 = 1 ∨ p % 4 = 3 := by
  have h2 : p % 2 = 1 := by
    by_contra hne
    have h0 : p % 2 = 0 := by omega
    have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0)
    omega
  omega

theorem prime_eq_sq_sub_sq_cases (p a b : ℕ) (hp : p.Prime) (h : a ^ 2 = b ^ 2 + p) : a = b + 1 ∧ p = 2 * b + 1 := by
  have hlt : b < a := by
    by_contra hc
    have hc' : a ≤ b := by omega
    have h1 := Nat.pow_le_pow_left hc' 2
    have := hp.two_le
    omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have hp' : p = (k+1)*(2*b+k+1) := by nlinarith
  have hp2 := hp
  rw [hp'] at hp2
  rcases Nat.prime_mul_iff.mp hp2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hk : k + 1 = 1 := by omega
    rw [hk] at h1
    exact absurd h1 Nat.not_prime_one
  · have hk : k = 0 := by omega
    subst hk
    constructor
    · omega
    · omega

theorem totient_mul_distinct_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : Nat.totient (p * q) = (p - 1) * (q - 1) := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hne), Nat.totient_prime hp, Nat.totient_prime hq]

theorem fermat_pseudoprime_341 : ¬ Nat.Prime 341 ∧ 2 ^ 340 % 341 = 1 := by
  constructor
  · norm_num
  · have h : (2:ℕ) ^ 340 = (2 ^ 10) ^ 34 := by
      first
        | exact pow_mul 2 10 34
        | (rw [← pow_mul])
        | norm_num [← pow_mul]
    rw [h, Nat.pow_mod]
    norm_num

theorem mersenne_eleven_not_prime : ¬ Nat.Prime (2 ^ 11 - 1) := by
  intro h
  have h2 := h.eq_one_or_self_of_dvd 23 (by norm_num)
  rcases h2 with h1 | h1 <;> norm_num at h1

theorem fermat_number_five_dvd_641 : 641 ∣ 2 ^ (2 ^ 5) + 1 := by norm_num

theorem odd_sq_add_odd_sq_mod_eight (a b : ℤ) (ha : Odd a) (hb : Odd b) : (a ^ 2 + b ^ 2) % 8 = 2 := by
  have h : ∀ x : ℤ, Odd x → x ^ 2 % 8 = 1 := by
    intro x hx
    have h2 : x % 2 = 1 := Int.odd_iff.mp hx
    have h8 : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
    rw [pow_two, Int.mul_emod]
    rcases h8 with h | h | h | h <;> rw [h] <;> norm_num
  have h1 := h a ha
  have h2 := h b hb
  omega

theorem modeq_inverse_unique (a x y n : ℤ) (hx : a * x ≡ 1 [ZMOD n]) (hy : a * y ≡ 1 [ZMOD n]) : x ≡ y [ZMOD n] := by
  have h1 : x * 1 ≡ x * (a * y) [ZMOD n] := Int.ModEq.mul_left x hy.symm
  have h2 : (a * x) * y ≡ 1 * y [ZMOD n] := Int.ModEq.mul_right y hx
  have h3 : x * (a * y) = (a * x) * y := by ring
  rw [h3] at h1
  have h4 := h1.trans h2
  rwa [mul_one, one_mul] at h4

theorem prime_two_pow_thirteen_sub_one : Nat.Prime (2 ^ 13 - 1) := by
  norm_num

theorem not_prime_forty_one_poly : ¬ Nat.Prime (41 ^ 2 + 41 + 41) := by
  norm_num

theorem coprime_two_pow_of_odd (k m : ℕ) (h : Odd m) : Nat.Coprime (2 ^ k) m := by
  obtain ⟨t, ht⟩ := h
  apply Nat.Coprime.pow_left
  apply (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
  intro hd
  omega

theorem gcd_1071_462 : Nat.gcd 1071 462 = 21 := by
  norm_num

theorem factorial_mul_factorial_dvd_factorial_two_mul (n : ℕ) : Nat.factorial n * Nat.factorial n ∣ Nat.factorial (2 * n) := by
  rw [two_mul]
  exact Nat.factorial_mul_factorial_dvd_factorial_add n n

theorem carmichael_561 : ¬ Nat.Prime 561 ∧ 5 ^ 560 % 561 = 1 := by
  constructor
  · norm_num
  · have h : (5:ℕ) ^ 560 = (5 ^ 35) ^ 16 := pow_mul 5 35 16
    rw [h, Nat.pow_mod]
    norm_num

theorem zmod_seven_pow_six (a : ZMod 7) (h : a ≠ 0) : a ^ 6 = 1 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have := ZMod.pow_card_sub_one_eq_one h
  simpa using this

theorem gcd_add_two_mul_dvd_three (a b : ℕ) (h : Nat.Coprime a b) : Nat.gcd (a + 2 * b) (2 * a + b) ∣ 3 := by
  have h1 : Nat.gcd (a + 2 * b) (2 * a + b) ∣ a + 2 * b := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (a + 2 * b) (2 * a + b) ∣ 2 * a + b := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (a + 2 * b) (2 * a + b) ∣ 3 * b := by
    have h4 : Nat.gcd (a + 2 * b) (2 * a + b) ∣ 2 * (a + 2 * b) := Dvd.dvd.mul_left h1 2
    have e : 2 * (a + 2 * b) = (2 * a + b) + 3 * b := by ring
    rw [e] at h4
    first
      | exact (Nat.dvd_add_right h2).mp h4
      | exact (Nat.dvd_add_iff_right h2).mpr h4
  have h5 : Nat.gcd (a + 2 * b) (2 * a + b) ∣ 3 * a := by
    have h4 : Nat.gcd (a + 2 * b) (2 * a + b) ∣ 2 * (2 * a + b) := Dvd.dvd.mul_left h2 2
    have e : 2 * (2 * a + b) = (a + 2 * b) + 3 * a := by ring
    rw [e] at h4
    first
      | exact (Nat.dvd_add_right h1).mp h4
      | exact (Nat.dvd_add_iff_right h1).mpr h4
  have h6 := Nat.dvd_gcd h5 h3
  rw [Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one h] at h6
  simpa using h6

theorem int_cancel_modeq_of_gcd_one (a b c m : ℤ) (h : a * c ≡ b * c [ZMOD m]) (hc : Int.gcd c m = 1) : a ≡ b [ZMOD m] := by
  have hco : IsCoprime m c := (Int.isCoprime_iff_gcd_eq_one.mpr hc).symm
  have h1 : m ∣ (b - a) * c := by
    have := (Int.modEq_iff_dvd.mp h)
    rw [sub_mul]
    exact this
  exact Int.modEq_iff_dvd.mpr (hco.dvd_of_dvd_mul_right h1)

theorem eleven_dvd_three_pow_five_mul_sub_one (n : ℕ) : (11 : ℤ) ∣ 3 ^ (5 * n) - 1 := by
  rw [pow_mul]
  have h := sub_dvd_pow_sub_pow ((3:ℤ)^5) 1 n
  rw [one_pow] at h
  exact dvd_trans ⟨22, by norm_num⟩ h

theorem sq_add_sq_add_prod_sq (n : ℤ) : n ^ 2 + (n + 1) ^ 2 + (n * (n + 1)) ^ 2 = (n ^ 2 + n + 1) ^ 2 := by
  ring

theorem exists_prime_gt_mod_four_eq_one (n : ℕ) : ∃ p : ℕ, p.Prime ∧ n < p ∧ p % 4 = 1 := by
  obtain ⟨p, hp, hnp, h⟩ := Nat.exists_prime_gt_modEq_one n (by norm_num : (4:ℕ) ≠ 0)
  refine ⟨p, hp, hnp, ?_⟩
  unfold Nat.ModEq at h
  omega

theorem card_divisors_thirty_six : (Nat.divisors 36).card = 9 := by
  first
    | rfl
    | decide
    | simp
    | norm_num [Nat.divisors]

theorem coprime_two_pow_add_one_sub_one (n : ℕ) (hn : 0 < n) : Nat.Coprime (2 ^ n + 1) (2 ^ n - 1) := by
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ n = m + 1 := ⟨2 ^ n - 1, by omega⟩
  have h2 : 2 ∣ 2 ^ n := dvd_pow_self 2 hn.ne'
  have hsub : 2 ^ n - 1 = m := by omega
  rw [hsub, hm]
  rw [hm] at h2
  have hodd : ¬ 2 ∣ m := by omega
  have h1 := Nat.gcd_dvd_left (m + 1 + 1) m
  have h3 := Nat.gcd_dvd_right (m + 1 + 1) m
  have hd : Nat.gcd (m + 1 + 1) m ∣ 2 := by
    have h1' : Nat.gcd (m + 1 + 1) m ∣ m + 2 := h1
    exact (Nat.dvd_add_right h3).mp h1'
  have := (Nat.dvd_prime Nat.prime_two).1 hd
  rcases this with h | h
  · exact h
  · rw [h] at h3
    exact absurd h3 hodd

theorem no_solution_sq_eq_three_sq_add_two : ¬ ∃ x y : ℤ, x ^ 2 = 3 * y ^ 2 + 2 := by
  rintro ⟨x, y, h⟩
  have h2 : (x * x) % 3 = 2 := by
    have : x * x = 3 * y ^ 2 + 2 := by rw [← pow_two]; exact h
    omega
  have h3 : (x * x) % 3 = ((x % 3) * (x % 3)) % 3 := Int.mul_emod x x 3
  have : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases this with h0 | h0 | h0
  · rw [h0] at h3
    omega
  · rw [h0] at h3
    omega
  · rw [h0] at h3
    omega

theorem coprime_pow_pow_iff (a b m n : ℕ) (hm : 0 < m) (hn : 0 < n) : Nat.Coprime (a ^ m) (b ^ n) ↔ Nat.Coprime a b := by
  rw [Nat.coprime_pow_left_iff hm, Nat.coprime_pow_right_iff hn]

theorem sq_ne_sq_add_one_nat (n k : ℕ) (hn : 0 < n) : k ^ 2 ≠ n ^ 2 + 1 := by
  intro h
  rcases Nat.lt_or_ge n k with hk | hk
  · have h1 : (n+1)^2 ≤ k^2 := Nat.pow_le_pow_left hk 2
    have h2 : (n+1)^2 = n^2 + 2*n + 1 := by ring
    omega
  · have h1 : k^2 ≤ n^2 := Nat.pow_le_pow_left hk 2
    omega

theorem mul_succ_ne_sq (n k : ℕ) (hn : 0 < n) : n * (n + 1) ≠ k ^ 2 := by
  intro h
  have h1 : n < k := by
    by_contra hk
    push_neg at hk
    have : k ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hk 2
    nlinarith
  have h2 : k < n + 1 := by
    by_contra hk
    push_neg at hk
    have : (n + 1) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hk 2
    nlinarith
  omega

theorem prime_dvd_sq_add_sq_of_mod_four_eq_three (p : ℕ) (hp : p.Prime) (h4 : p % 4 = 3) (a b : ℤ) (h : (p : ℤ) ∣ a ^ 2 + b ^ 2) : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  haveI := Fact.mk hp
  have h0 : ((a : ZMod p))^2 + (b : ZMod p)^2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a^2+b^2) p).mpr h
    push_cast at this
    exact this
  have ha : (a : ZMod p) = 0 := by
    by_contra hne
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (x := (b : ZMod p)) (y := (a : ZMod p)) hne
      (by linear_combination h0) h4
  have hb : (b : ZMod p) = 0 := by
    by_contra hne
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (x := (a : ZMod p)) (y := (b : ZMod p)) hne
      (by linear_combination h0) h4
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb⟩

theorem int_mul_pow_prime_sub_two_modeq_one (p : ℕ) (hp : p.Prime) (a : ℤ) (h : ¬ (p : ℤ) ∣ a) : a * a ^ (p - 2) ≡ 1 [ZMOD p] := by
  have hirr : Irreducible (p : ℤ) := (Nat.prime_iff_prime_int.mp hp).irreducible
  have hcop : IsCoprime (p : ℤ) a := (Irreducible.coprime_iff_not_dvd hirr).mpr h
  have key := Int.ModEq.pow_card_sub_one_eq_one hp hcop.symm
  have h2 := hp.two_le
  have e : p - 1 = (p - 2) + 1 := by omega
  rw [e, pow_succ'] at key
  exact key

theorem card_filter_dvd_Icc (n d : ℕ) : (Finset.filter (fun k => d ∣ k) (Finset.Icc 1 n)).card = n / d := by
  have h : Finset.Icc 1 n = Finset.Ioc 0 n := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [h]
  exact Nat.Ioc_filter_dvd_card_eq_div n d

theorem lcm_one_to_ten : (Finset.Icc 1 10).lcm id = 2520 := by
  first
    | decide
    | rfl
    | (have h : Finset.Icc 1 10 = ({1,2,3,4,5,6,7,8,9,10} : Finset ℕ) := by decide
       rw [h]
       simp [Finset.lcm_insert, Nat.lcm]
       )

theorem totient_two_mul_prime (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : Nat.totient (2 * p) = p - 1 := by
  have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm h)
  rw [Nat.totient_mul hc, Nat.totient_two, Nat.totient_prime hp, one_mul]

theorem six_dvd_cube_add_five_mul (n : ℤ) : 6 ∣ n ^ 3 + 5 * n := by
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rw [Int.dvd_iff_emod_eq_zero]
  rcases h with h | h | h | h | h | h <;> simp [h, pow_succ, Int.add_emod, Int.mul_emod]

theorem sq_ne_five_mul_add_two : ¬ ∃ x y : ℤ, x ^ 2 = 5 * y + 2 := by
  rintro ⟨x, y, h⟩
  have h1 : (x ^ 2) % 5 = 2 := by omega
  have h2 : (x ^ 2) % 5 = ((x % 5) * (x % 5)) % 5 := by
    rw [pow_two, Int.mul_emod]
  have h3 : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  rcases h3 with h3 | h3 | h3 | h3 | h3 <;> rw [h3] at h2 <;> omega

theorem odd_sq_add_odd_sq_ne_sq (a b c : ℤ) (ha : Odd a) (hb : Odd b) : a ^ 2 + b ^ 2 ≠ c ^ 2 := by
  intro h
  obtain ⟨k, hk⟩ := ha
  obtain ⟨m, hm⟩ := hb
  have h1 : a^2 + b^2 = 4*(k^2+k+m^2+m) + 2 := by
    subst hk; subst hm; ring
  rcases Int.even_or_odd' c with ⟨n, hn | hn⟩
  · have h2 : c^2 = 4*(n^2) := by
      subst hn; ring
    rw [h1, h2] at h
    generalize k^2+k+m^2+m = x at h
    generalize n^2 = y at h
    omega
  · have h2 : c^2 = 4*(n^2+n) + 1 := by
      subst hn; ring
    rw [h1, h2] at h
    generalize k^2+k+m^2+m = x at h
    generalize n^2+n = y at h
    omega

theorem two_mul_sum_range_succ (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem no_sq_eq_neg_one_zmod_eleven : ¬ ∃ x : ZMod 11, x ^ 2 = -1 := by
  rintro ⟨x, hx⟩
  revert x
  decide

theorem chicken_mcnugget_three_five (n : ℕ) (h : 8 ≤ n) : ∃ a b : ℕ, 3 * a + 5 * b = n := by
  have key : ∀ k : ℕ, ∃ a b : ℕ, 3 * a + 5 * b = k + 8 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 3
      · interval_cases k
        · exact ⟨1, 1, by norm_num⟩
        · exact ⟨3, 0, by norm_num⟩
        · exact ⟨0, 2, by norm_num⟩
      · obtain ⟨a, b, hab⟩ := ih (k - 3) (by omega)
        exact ⟨a + 1, b, by omega⟩
  obtain ⟨a, b, hab⟩ := key (n - 8)
  exact ⟨a, b, by omega⟩

theorem two_pow_mod_nine_cases (n : ℕ) : 2 ^ n % 9 = 1 ∨ 2 ^ n % 9 = 2 ∨ 2 ^ n % 9 = 4 ∨ 2 ^ n % 9 = 8 ∨ 2 ^ n % 9 = 7 ∨ 2 ^ n % 9 = 5 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    omega

theorem four_dvd_sq_add_sq_imp_even (a b : ℤ) (h : (4 : ℤ) ∣ a ^ 2 + b ^ 2) : Even a ∧ Even b := by
  have h' : (a ^ 2 + b ^ 2) % 4 = 0 := by omega
  rw [Int.add_emod, pow_two, pow_two, Int.mul_emod a a, Int.mul_emod b b] at h'
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rw [Int.even_iff, Int.even_iff]
  rcases ha with h1 | h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2 | h2 <;>
    rw [h1, h2] at h' <;> first | omega | (exfalso; norm_num at h')

theorem linear_congruence_seven_mul_mod_ten (x : ℤ) : 7 * x ≡ 1 [ZMOD 10] ↔ x ≡ 3 [ZMOD 10] := by
  unfold Int.ModEq
  omega

theorem six_dvd_cube_add_eleven_mul (n : ℤ) : 6 ∣ n ^ 3 + 11 * n := by
  apply Int.dvd_of_emod_eq_zero
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;>
  simp [pow_succ, Int.add_emod, Int.mul_emod, h]

theorem prime_dvd_two_pow_sub_two (p : ℕ) (hp : p.Prime) : p ∣ 2 ^ p - 2 := by
  haveI := Fact.mk hp
  have h2 : 2 ≤ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp.one_lt.le
  have h : (2 : ZMod p) ^ p = 2 := ZMod.pow_card 2
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h2]
  push_cast
  rw [h]
  simp

theorem minFac_ninety_one : Nat.minFac 91 = 7 := by
  first
  | norm_num
  | decide
  | rfl

theorem prime_seven_thousand_nine_hundred_nineteen : Nat.Prime 7919 := by
  norm_num

theorem not_prime_thousand_and_one : ¬ Nat.Prime 1001 := by
  intro h
  have := h.eq_one_or_self_of_dvd 7 (by norm_num)
  omega

theorem sum_divisors_thirty_six : ∑ d ∈ Nat.divisors 36, d = 91 := by
  first
    | decide
    | rfl
    | simp (config := {decide := true}) [Nat.divisors, Finset.sum_filter, Finset.sum_Ico_succ_top]

end NumberTheory
