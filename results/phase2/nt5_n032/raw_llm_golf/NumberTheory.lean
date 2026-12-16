import Mathlib

namespace NumberTheory

theorem prime_triple_p_add_two_add_four (p : ℕ) (hp : Nat.Prime p) (h2 : Nat.Prime (p + 2)) (h4 : Nat.Prime (p + 4)) : p = 3 := by
  rcases (by omega : 3 ∣ p ∨ 3 ∣ p + 2 ∨ 3 ∣ p + 4) with h | h | h
  · have := hp.eq_one_or_self_of_dvd 3 h; omega
  · have := h2.eq_one_or_self_of_dvd 3 h; have := hp.two_le; omega
  · have := h4.eq_one_or_self_of_dvd 3 h; omega

theorem totient_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Nat.totient (p * q) = (p - 1) * (q - 1) := by simp [Nat.totient_mul, Nat.totient_prime, Nat.coprime_primes, hp, hq, h]

theorem two_pow_add_three_modEq_seven (n : ℕ) : 2 ^ (n + 3) ≡ 2 ^ n [MOD 7] := by
  rw [Nat.ModEq, pow_add, Nat.mul_mod]
  norm_num

theorem pow_emod_cases (n m : ℤ) (k : ℕ) (hm : 0 < m) (P : ℤ → Prop)
    (h : ∀ r : Fin m.toNat, P (((r : ℕ) : ℤ) ^ k % m)) : P (n ^ k % m) := by
  have h0 := Int.emod_nonneg n hm.ne'
  have h1 := Int.emod_lt_of_pos n hm
  have : P ((((n % m).toNat : ℕ) : ℤ) ^ k % m) := h ⟨(n % m).toNat, by omega⟩
  rwa [Int.toNat_of_nonneg h0, ((Int.mod_modEq n m).pow k).eq] at this

theorem int_cube_mod_seven (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := pow_emod_cases n 7 3 (by norm_num) (fun v => v = 0 ∨ v = 1 ∨ v = 6) (by decide)

theorem int_sq_mod_ten (n : ℤ) : n ^ 2 % 10 = 0 ∨ n ^ 2 % 10 = 1 ∨ n ^ 2 % 10 = 4 ∨ n ^ 2 % 10 = 5 ∨ n ^ 2 % 10 = 6 ∨ n ^ 2 % 10 = 9 := pow_emod_cases n 10 2 (by norm_num)
    (fun v => v = 0 ∨ v = 1 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 9) (by decide)

theorem sum_three_squares_mod_eight_ne_seven (x y z : ℤ) : (x ^ 2 + y ^ 2 + z ^ 2) % 8 ≠ 7 := by
  have sq := fun x : ℤ =>
    pow_emod_cases x 8 2 (by norm_num) (fun v => v = 0 ∨ v = 1 ∨ v = 4) (by decide)
  have := sq x
  have := sq y
  have := sq z
  omega

theorem three_dvd_both_of_dvd_sum_two_squares (a b : ℤ) (h : (3 : ℤ) ∣ a ^ 2 + b ^ 2) : (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b := by
  have key : ∀ x y : ZMod 3, x^2 + y^2 = 0 → x = 0 ∧ y = 0 := by decide
  have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a^2+b^2) 3).2 (by exact_mod_cast h)
  push_cast at h1
  obtain ⟨ha, hb⟩ := key _ _ h1
  exact ⟨by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).1 ha,
    by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).1 hb⟩

theorem thirteen_dvd_pow_twenty_seven_sub_one (n : ℕ) : (13 : ℤ) ∣ 27 ^ n - 1 := by simpa using dvd_trans (by norm_num : (13:ℤ) ∣ 27 - 1) (sub_dvd_pow_sub_pow 27 1 n)

theorem exists_prime_between_and_factorial_succ (n : ℕ) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ Nat.factorial n + 1 := by
  have hp := Nat.minFac_prime (n := n.factorial + 1) (by have := n.factorial_pos; omega)
  refine ⟨_, hp, ?_, Nat.minFac_le (by omega)⟩
  by_contra h
  exact hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right (Nat.dvd_factorial hp.pos (not_lt.mp h))).mp (Nat.minFac_dvd _)))

theorem zmod_pow_mul_pow_eq_one_of_add (p : ℕ) [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) (m n : ℕ) (h : m + n = p - 1) : a ^ m * a ^ n = 1 := pow_add a m n ▸ h ▸ ZMod.pow_card_sub_one_eq_one ha

theorem int_pow_prime_sub_one_modEq_one (p : ℕ) (hp : Nat.Prime p) (a : ℤ) (h : ¬ (p : ℤ) ∣ a) : a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ)] := Int.ModEq.pow_card_sub_one_eq_one hp ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.2 h).symm

theorem zmod_isUnit_iff_coprime (a n : ℕ) : IsUnit (a : ZMod n) ↔ Nat.Coprime a n := ZMod.isUnit_iff_coprime a n

theorem two_pow_hundred_mod_seven : 2 ^ 100 % 7 = 2 := rfl

theorem int_fourth_pow_mod_three (n : ℤ) : n ^ 4 % 3 = 0 ∨ n ^ 4 % 3 = 1 := pow_emod_cases n 3 4 (by norm_num) (fun v => v = 0 ∨ v = 1) (by decide)

theorem gcd_dvd_of_lin (x y a b c : ℕ) (h : a * x = b * y + c) : Nat.gcd x y ∣ c := (Nat.dvd_add_right ((Nat.gcd_dvd_right x y).mul_left b)).mp (h ▸ (Nat.gcd_dvd_left x y).mul_left a)

theorem gcd_three_mul_add_two_five_mul_add_three (n : ℕ) : Nat.gcd (3 * n + 2) (5 * n + 3) = 1 := Nat.dvd_one.mp (gcd_dvd_of_lin _ _ 5 3 1 (by ring))

theorem sum_properDivisors_prime (p : ℕ) (hp : Nat.Prime p) : ∑ i ∈ Nat.properDivisors p, i = 1 := by simp [hp.properDivisors]

theorem sq_dvd_succ_pow_sub_one (n : ℕ) : (n : ℤ) ^ 2 ∣ ((n : ℤ) + 1) ^ n - 1 := by
  have key : ∀ k : ℕ, (n:ℤ)^2 ∣ ((n:ℤ)+1)^k - 1 - k*n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      convert dvd_add (dvd_mul_of_dvd_right ih ((n:ℤ)+1)) (dvd_mul_left ((n:ℤ)^2) k) using 1
      push_cast; ring
  convert dvd_add (key n) (dvd_mul_left ((n:ℤ)^2) 1) using 1
  ring

theorem two_pow_mod_nine_mem (n : ℕ) : 2 ^ n % 9 = 1 ∨ 2 ^ n % 9 = 2 ∨ 2 ^ n % 9 = 4 ∨ 2 ^ n % 9 = 5 ∨ 2 ^ n % 9 = 7 ∨ 2 ^ n % 9 = 8 := by
  induction n <;> simp [pow_succ] <;> omega

theorem thirteen_dvd_four_pow_add_three_pow (n : ℕ) : 13 ∣ 4 ^ (2 * n + 1) + 3 ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : 4 ^ (2 * (n + 1) + 1) + 3 ^ (n + 1 + 2)
        = 3 * (4 ^ (2 * n + 1) + 3 ^ (n + 2)) + 13 * 4 ^ (2 * n + 1) := by ring
    rw [h]
    omega

theorem coprime_of_mul_modEq_one (a b n : ℕ) (h : a * b ≡ 1 [MOD n]) : Nat.Coprime a n := Nat.coprime_of_mul_modEq_one b h

theorem prime_dvd_central_binom_of_lt_le (p n : ℕ) (hp : Nat.Prime p) (h1 : n < p) (h2 : p ≤ 2 * n) : p ∣ Nat.choose (2 * n) n := by
  have hd : p ∣ Nat.factorial (2*n) := hp.dvd_factorial.2 h2
  rw [← Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2*n), show 2*n-n = n by omega] at hd
  have hn : ¬ p ∣ Nat.factorial n := mt hp.dvd_factorial.1 (by omega)
  exact (hp.dvd_mul.1 ((hp.dvd_mul.1 hd).resolve_right hn)).resolve_right hn

theorem totient_thirty_six : Nat.totient 36 = 12 := by
  have h4 := Nat.totient_prime_pow (n := 2) Nat.prime_two two_pos
  have h9 := Nat.totient_prime_pow (n := 2) Nat.prime_three two_pos
  norm_num at h4 h9
  rw [show 36 = 4 * 9 by rfl, Nat.totient_mul (by norm_num), h4, h9]

theorem prime_fourth_pow_sub_one_dvd_240 (p : ℕ) (hp : Nat.Prime p) (h : 7 ≤ p) : 240 ∣ p ^ 4 - 1 := by
  have h2 := hp.eq_one_or_self_of_dvd 2
  have h3 := hp.eq_one_or_self_of_dvd 3
  have h5 := hp.eq_one_or_self_of_dvd 5
  have aux : ∀ r : ℕ, r < 240 → r % 2 ≠ 0 → r % 3 ≠ 0 → r % 5 ≠ 0 → r ^ 4 % 240 = 1 := by
    intro r hr a b c
    interval_cases r <;> omega
  have key : p ^ 4 % 240 = 1 := by
    rw [Nat.pow_mod]
    apply aux <;> omega
  omega

theorem sixteen_dvd_iff_sixteen_dvd_mod_ten_thousand (n : ℕ) : 16 ∣ n ↔ 16 ∣ n % 10000 := by
  omega

theorem gcd_self_add_two_dvd_two (n : ℕ) : Nat.gcd n (n + 2) ∣ 2 := by rw [Nat.gcd_self_add_right]; exact Nat.gcd_dvd_right _ _

theorem card_divisors_eq_two_iff_prime (n : ℕ) : (Nat.divisors n).card = 2 ↔ Nat.Prime n := by
  constructor
  · intro h
    obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp h
    obtain ⟨hn0, hn1⟩ : n ≠ 0 ∧ n ≠ 1 := by
      constructor <;> rintro rfl <;> simp at h
    have h1 : 1 ∈ n.divisors ∧ n ∈ n.divisors := by simp [hn0]
    rw [hs] at h1
    simp at h1
    refine Nat.prime_def.2 ⟨by omega, fun m hmd => ?_⟩
    have hm : m ∈ n.divisors := by simp [hn0, hmd]
    rw [hs] at hm
    simp at hm
    omega
  · intro hp
    rw [hp.divisors]
    exact Finset.card_pair hp.one_lt.ne

theorem not_prime_two_pow_odd_add_one (n : ℕ) (h : 1 ≤ n) : ¬ Nat.Prime (2 ^ (2 * n + 1) + 1) := by
  intro hp
  have h := hp.eq_one_or_self_of_dvd 3 (by simpa using (odd_two_mul_add_one n).nat_add_dvd_pow_add_pow 2 1)
  have h8 : 8 ≤ 2^(2*n+1) := by
    calc 8 = 2^3 := by norm_num
      _ ≤ 2^(2*n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem prime_succ_prime_eq_two (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : q = p + 1) : p = 2 := by
  have := hp.two_le
  cases hp.eq_two_or_odd <;> cases hq.eq_two_or_odd <;> omega

theorem sum_divisors_twenty : ∑ d ∈ Nat.divisors 20, d = 42 := by decide

theorem zmod_mul_pow_sub_two_eq_one (p : ℕ) [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) : a * a ^ (p - 2) = 1 := by
  simpa using zmod_pow_mul_pow_eq_one_of_add p a ha 1 (p - 2) (by have := (Fact.out : p.Prime).two_le; omega)

theorem modEq_lcm_of_modEq_of_modEq (a b m n : ℕ) (hm : a ≡ b [MOD m]) (hn : a ≡ b [MOD n]) : a ≡ b [MOD Nat.lcm m n] := Nat.modEq_and_modEq_iff_modEq_lcm.1 ⟨hm, hn⟩

end NumberTheory
