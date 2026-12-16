import Mathlib

namespace NumberTheory

theorem exists_prime_between_and_factorial_succ (n : ℕ) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ Nat.factorial n + 1 := by
  have hne : Nat.factorial n + 1 ≠ 1 := by
    have := Nat.factorial_pos n
    omega
  have hp : (Nat.factorial n + 1).minFac.Prime := Nat.minFac_prime hne
  refine ⟨(Nat.factorial n + 1).minFac, hp, ?_, Nat.minFac_le (Nat.succ_pos _)⟩
  by_contra h
  push_neg at h
  have h1 : (Nat.factorial n + 1).minFac ∣ Nat.factorial n := Nat.dvd_factorial hp.pos h
  have h2 : (Nat.factorial n + 1).minFac ∣ Nat.factorial n + 1 := Nat.minFac_dvd _
  have h3 : (Nat.factorial n + 1).minFac ∣ 1 := (Nat.dvd_add_right h1).mp h2
  exact hp.not_dvd_one h3

theorem two_pow_mod_nine_mem (n : ℕ) : 2 ^ n % 9 = 1 ∨ 2 ^ n % 9 = 2 ∨ 2 ^ n % 9 = 4 ∨ 2 ^ n % 9 = 5 ∨ 2 ^ n % 9 = 7 ∨ 2 ^ n % 9 = 8 := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

theorem pdvd {n d : ℕ} (hn : n.Prime) (hd : d ∣ n) (h2 : 2 ≤ d) : n = d :=
  (((Nat.dvd_prime hn).mp hd).resolve_left (by omega)).symm

theorem not_prime_two_pow_odd_add_one (n : ℕ) (h : 1 ≤ n) : ¬ Nat.Prime (2 ^ (2 * n + 1) + 1) := by
  intro hp
  have h4 : 4 ^ n % 3 = 1 := by
    rw [Nat.pow_mod]; norm_num
  have h5 := Nat.one_lt_pow (by omega : n ≠ 0) (by norm_num : 1 < 4)
  have he : 2 ^ (2 * n + 1) = 2 * 4 ^ n := by
    rw [pow_succ, pow_mul]; ring
  rw [he] at hp
  have := pdvd hp (by omega : 3 ∣ 2 * 4 ^ n + 1) (by norm_num)
  omega

theorem zmod_mul_pow_sub_two_eq_one (p : ℕ) [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) : a * a ^ (p - 2) = 1 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h := ZMod.pow_card_sub_one_eq_one ha
  have e : p - 1 = p - 2 + 1 := by omega
  rw [e, pow_succ'] at h
  exact h

theorem int_pow_prime_sub_one_modEq_one (p : ℕ) (hp : Nat.Prime p) (a : ℤ) (h : ¬ (p : ℤ) ∣ a) : a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ)] := by
  haveI := Fact.mk hp
  have h' : (a : ZMod p) ≠ 0 := by
    intro h0
    exact h ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0)
  have h2 := ZMod.pow_card_sub_one_eq_one h'
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  push_cast
  exact h2

theorem prime_triple_p_add_two_add_four (p : ℕ) (hp : Nat.Prime p) (h2 : Nat.Prime (p + 2)) (h4 : Nat.Prime (p + 4)) : p = 3 := by
  have := hp.two_le
  rcases (by omega : 3 ∣ p ∨ 3 ∣ p + 2 ∨ 3 ∣ p + 4) with h | h | h
  · have := pdvd hp h (by norm_num); omega
  · have := pdvd h2 h (by norm_num); omega
  · have := pdvd h4 h (by norm_num); omega

theorem sum_divisors_twenty : ∑ d ∈ Nat.divisors 20, d = 42 := by
  decide

theorem two_pow_hundred_mod_seven : 2 ^ 100 % 7 = 2 := by
  norm_num

theorem gcd_dvd_of_lin_comb (x y a b c : ℕ) (h : a * x + c = b * y) : Nat.gcd x y ∣ c := by
  have h2 : Nat.gcd x y ∣ a * x + c := by
    rw [h]; exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right x y) b
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_left x y) a)).mp h2

theorem gcd_three_mul_add_two_five_mul_add_three (n : ℕ) : Nat.gcd (3 * n + 2) (5 * n + 3) = 1 := by
  rw [Nat.gcd_comm]
  exact Nat.dvd_one.mp (gcd_dvd_of_lin_comb (5 * n + 3) (3 * n + 2) 3 5 1 (by ring))

theorem modEq_lcm_of_modEq_of_modEq (a b m n : ℕ) (hm : a ≡ b [MOD m]) (hn : a ≡ b [MOD n]) : a ≡ b [MOD Nat.lcm m n] := by
  rw [Nat.modEq_iff_dvd] at hm hn ⊢
  have hm' := Int.natCast_dvd.mp hm
  have hn' := Int.natCast_dvd.mp hn
  exact Int.natCast_dvd.mpr (Nat.lcm_dvd hm' hn')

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
  have h : 16 ^ n ≡ 3 ^ n [MOD 13] := Nat.ModEq.pow n (by decide)
  unfold Nat.ModEq at h
  rw [e]
  omega

theorem prime_succ_prime_eq_two (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : q = p + 1) : p = 2 := by
  rcases hp.eq_two_or_odd with h2 | h2
  · exact h2
  · have := hp.two_le
    have := pdvd hq (by omega : 2 ∣ q) le_rfl
    omega

theorem prime_fourth_pow_sub_one_dvd_240 (p : ℕ) (hp : Nat.Prime p) (h : 7 ≤ p) : 240 ∣ p ^ 4 - 1 := by
  have hnd : ∀ q : ℕ, q ∣ p → q = 1 ∨ q = p := fun q hq => (Nat.dvd_prime hp).mp hq
  have h2 : p % 2 ≠ 0 := by
    intro h
    have hd : 2 ∣ p := by omega
    rcases hnd 2 hd with h6 | h6 <;> omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    have hd : 3 ∣ p := by omega
    rcases hnd 3 hd with h6 | h6 <;> omega
  have h5 : p % 5 ≠ 0 := by
    intro h
    have hd : 5 ∣ p := by omega
    rcases hnd 5 hd with h6 | h6 <;> omega
  have k16 : ∀ r < 16, r % 2 ≠ 0 → r ^ 4 % 16 = 1 := by decide
  have k3 : ∀ r < 3, r % 3 ≠ 0 → r ^ 4 % 3 = 1 := by decide
  have k5 : ∀ r < 5, r % 5 ≠ 0 → r ^ 4 % 5 = 1 := by decide
  have e16 : p ^ 4 % 16 = 1 := by
    rw [Nat.pow_mod]
    exact k16 (p % 16) (Nat.mod_lt _ (by norm_num)) (by omega)
  have e3 : p ^ 4 % 3 = 1 := by
    rw [Nat.pow_mod]
    exact k3 (p % 3) (Nat.mod_lt _ (by norm_num)) (by omega)
  have e5 : p ^ 4 % 5 = 1 := by
    rw [Nat.pow_mod]
    exact k5 (p % 5) (Nat.mod_lt _ (by norm_num)) (by omega)
  generalize p ^ 4 = N at e16 e3 e5 ⊢
  omega

theorem two_pow_add_three_modEq_seven (n : ℕ) : 2 ^ (n + 3) ≡ 2 ^ n [MOD 7] := by
  unfold Nat.ModEq
  have e : 2 ^ (n + 3) = 2 ^ n * 8 := by
    rw [pow_add]; norm_num
  rw [e]
  generalize 2 ^ n = N
  omega

theorem pow_mod_cases (P : ℤ → Prop) (m : ℤ) (k : ℕ) (hm : 0 < m)
    (h : ∀ r : Fin m.toNat, P ((r : ℤ) ^ k % m)) (n : ℤ) : P (n ^ k % m) := by
  have e : n ^ k % m = (n % m) ^ k % m := (Int.mod_modEq n m).symm.pow k
  have h0 := Int.emod_nonneg n hm.ne'
  have h1 := Int.emod_lt_of_pos n hm
  have := h ⟨(n % m).toNat, by omega⟩
  rw [e, ← Int.toNat_of_nonneg h0]
  exact this

theorem int_sq_mod_ten (n : ℤ) : n ^ 2 % 10 = 0 ∨ n ^ 2 % 10 = 1 ∨ n ^ 2 % 10 = 4 ∨ n ^ 2 % 10 = 5 ∨ n ^ 2 % 10 = 6 ∨ n ^ 2 % 10 = 9 := pow_mod_cases (fun x => x = 0 ∨ x = 1 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 9) 10 2 (by decide) (by decide) n

lemma sq_mod_eight_aux_xyz (n : ℤ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := pow_mod_cases (fun x => x = 0 ∨ x = 1 ∨ x = 4) 8 2 (by decide) (by decide) n

theorem sum_three_squares_mod_eight_ne_seven (x y z : ℤ) : (x ^ 2 + y ^ 2 + z ^ 2) % 8 ≠ 7 := by
  have hx := sq_mod_eight_aux_xyz x
  have hy := sq_mod_eight_aux_xyz y
  have hz := sq_mod_eight_aux_xyz z
  generalize x ^ 2 = a at hx ⊢
  generalize y ^ 2 = b at hy ⊢
  generalize z ^ 2 = c at hz ⊢
  omega

theorem sixteen_dvd_odd_pow_four_sub_one (n : ℤ) (h : Odd n) : (16 : ℤ) ∣ n ^ 4 - 1 := by
  have h2 : n % 2 = 1 := Int.odd_iff.mp h
  have h1 : n ^ 4 % 16 = (n % 16) ^ 4 % 16 := by
    have := ((Int.mod_modEq n 16).symm.pow 4)
    exact this
  have hr : (n % 16) ^ 4 % 16 = 1 := by
    have h0 : 0 ≤ n % 16 := by omega
    have h3 : n % 16 < 16 := by omega
    have h4 : (n % 16) % 2 = 1 := by omega
    generalize n % 16 = r at *
    interval_cases r <;> first | omega | norm_num
  rw [hr] at h1
  generalize n ^ 4 = N at h1 ⊢
  omega

theorem int_cube_mod_seven (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := pow_mod_cases (fun x => x = 0 ∨ x = 1 ∨ x = 6) 7 3 (by decide) (by decide) n

theorem totient_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Nat.totient (p * q) = (p - 1) * (q - 1) := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr h), Nat.totient_prime hp, Nat.totient_prime hq]

theorem thirteen_dvd_pow_twenty_seven_sub_one (n : ℕ) : (13 : ℤ) ∣ 27 ^ n - 1 := by
  have h : (27:ℤ) ≡ 1 [ZMOD 13] := by
    unfold Int.ModEq; norm_num
  have h2 := h.pow n
  have h3 := h2.symm.dvd
  simpa using h3

theorem card_divisors_eq_two_iff_prime (n : ℕ) : (Nat.divisors n).card = 2 ↔ Nat.Prime n := by
  constructor
  · intro h
    obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp h
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at h
    have hn1 : n ≠ 1 := by
      rintro rfl
      simp at h
    have h2 : 2 ≤ n := by omega
    rw [Nat.prime_def_minFac]
    refine ⟨h2, ?_⟩
    by_contra hm
    have hmp : (n.minFac).Prime := Nat.minFac_prime hn1
    have hm1 : n.minFac ≠ 1 := hmp.one_lt.ne'
    have a1 : 1 ∈ Nat.divisors n := by simp [hn0]
    have a2 : n.minFac ∈ Nat.divisors n := by simp [hn0, Nat.minFac_dvd]
    have a3 : n ∈ Nat.divisors n := by simp [hn0]
    rw [hs] at a1 a2 a3
    simp only [Finset.mem_insert, Finset.mem_singleton] at a1 a2 a3
    have : (1:ℕ) ≠ n := fun e => hn1 e.symm
    omega
  · intro hp
    rw [Nat.Prime.divisors hp]
    exact Finset.card_pair hp.one_lt.ne

lemma aux_sq_dvd_one_add_pow_zq (p : ℤ) (k : ℕ) : p ^ 2 ∣ (1 + p) ^ k - 1 - (k : ℤ) * p := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨(1 + p) * c + k, ?_⟩
    have h : (1 + p) ^ k = 1 + (k : ℤ) * p + p ^ 2 * c := by linarith
    rw [pow_succ, h]
    push_cast
    ring

theorem sq_dvd_succ_pow_sub_one (n : ℕ) : (n : ℤ) ^ 2 ∣ ((n : ℤ) + 1) ^ n - 1 := by
  have h := aux_sq_dvd_one_add_pow_zq (n : ℤ) n
  have h2 : (n : ℤ) ^ 2 ∣ (n : ℤ) * n := ⟨1, by ring⟩
  have e : ((n : ℤ) + 1) ^ n - 1
      = ((1 + (n : ℤ)) ^ n - 1 - (n : ℤ) * n) + (n : ℤ) * n := by
    rw [add_comm (1 : ℤ) n]; ring
  rw [e]
  exact dvd_add h h2

theorem int_fourth_pow_mod_three (n : ℤ) : n ^ 4 % 3 = 0 ∨ n ^ 4 % 3 = 1 := pow_mod_cases (fun x => x = 0 ∨ x = 1) 3 4 (by decide) (by decide) n

theorem coprime_of_mul_modEq_one (a b n : ℕ) (h : a * b ≡ 1 [MOD n]) : Nat.Coprime a n := by
  have h1 : Nat.gcd (a * b) n = 1 := by
    have := h.gcd_eq
    simpa using this
  have d : Nat.gcd a n ∣ Nat.gcd (a * b) n :=
    Nat.gcd_dvd_gcd_of_dvd_left n (Dvd.intro b rfl)
  rw [h1] at d
  exact Nat.dvd_one.mp d

theorem coprime_mul_succ_two_mul_add_one (n : ℕ) : Nat.Coprime (n * (n + 1)) (2 * n + 1) := by
  refine Nat.coprime_mul_iff_left.mpr ⟨Nat.dvd_one.mp (gcd_dvd_of_lin_comb n (2 * n + 1) 2 1 1 (by ring)), ?_⟩
  exact Nat.Coprime.symm (Nat.dvd_one.mp (gcd_dvd_of_lin_comb (2 * n + 1) (n + 1) 1 2 1 (by ring)))

theorem sum_properDivisors_prime (p : ℕ) (hp : Nat.Prime p) : ∑ i ∈ Nat.properDivisors p, i = 1 := by
  rw [Nat.Prime.properDivisors hp]
  simp

theorem gcd_self_add_two_dvd_two (n : ℕ) : Nat.gcd n (n + 2) ∣ 2 := gcd_dvd_of_lin_comb n (n + 2) 1 1 2 (by ring)

theorem zmod_isUnit_iff_coprime (a n : ℕ) : IsUnit (a : ZMod n) ↔ Nat.Coprime a n := by
  exact ZMod.isUnit_iff_coprime a n

theorem prime_dvd_central_binom_of_lt_le (p n : ℕ) (hp : Nat.Prime p) (h1 : n < p) (h2 : p ≤ 2 * n) : p ∣ Nat.choose (2 * n) n := by
  have hd : p ∣ (2*n).factorial := (hp.dvd_factorial).mpr h2
  have e := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
  have e2 : 2*n - n = n := by omega
  rw [e2] at e
  rw [← e] at hd
  rcases hp.dvd_mul.mp hd with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · exact h
    · exfalso
      have := (hp.dvd_factorial).mp h
      omega
  · exfalso
    have := (hp.dvd_factorial).mp h
    omega

end NumberTheory
