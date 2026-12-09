import Mathlib

namespace NumberTheory

theorem int_dvd_of_dvd_add_of_dvd_left (a b c : ℤ) (h1 : a ∣ b + c) (h2 : a ∣ b) : a ∣ c := by
  have h := dvd_sub h1 h2
  have e : b + c - b = c := by ring
  rw [e] at h
  exact h

theorem six_dvd_cube_sub_self (n : ℤ) : (6 : ℤ) ∣ n ^ 3 - n := by
  rw [Int.dvd_iff_emod_eq_zero]
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;> simp [h, pow_succ, Int.sub_emod, Int.mul_emod]

theorem sq_mod_four_zero_or_one (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  have h : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rw [Nat.pow_mod]
  interval_cases (n % 4) <;> simp

theorem odd_sq_mod_eight_eq_one (n : ℕ) (h : Odd n) : n ^ 2 % 8 = 1 := by
  obtain ⟨k, hk⟩ := h
  have h8 : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rw [Nat.pow_mod]
  rcases h8 with h | h | h | h <;> simp [h]

theorem three_dvd_cube_add_two_mul (n : ℤ) : (3 : ℤ) ∣ n ^ 3 + 2 * n := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  have hn : n = 3 * (n / 3) + n % 3 := by omega
  generalize n / 3 = k at hn
  rcases h with h | h | h
  · rw [h] at hn
    subst hn
    exact ⟨9 * k ^ 3 + 2 * k, by ring⟩
  · rw [h] at hn
    subst hn
    exact ⟨9 * k ^ 3 + 9 * k ^ 2 + 5 * k + 1, by ring⟩
  · rw [h] at hn
    subst hn
    exact ⟨9 * k ^ 3 + 18 * k ^ 2 + 14 * k + 4, by ring⟩

theorem six_dvd_three_consecutive_product (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  have h : ∀ x : ZMod 6, x * (x + 1) * (x + 2) = 0 := by decide
  have := h (n : ZMod 6)
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact this

theorem even_mul_succ_self (n : ℕ) : Even (n * (n + 1)) := by
  rcases Nat.even_or_odd n with h | h
  · exact h.mul_right (n + 1)
  · exact (Odd.add_one h).mul_left n

theorem pythagorean_triple_three_dvd_mul (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : (3 : ℤ) ∣ a * b := by
  have key : ∀ x y z : ZMod 3, x^2 + y^2 = z^2 → x*y = 0 := by decide
  have h2 : ((a:ZMod 3))^2 + (b:ZMod 3)^2 = (c:ZMod 3)^2 := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 3) h
  have h3 := key _ _ _ h2
  have h4 : ((a*b : ℤ) : ZMod 3) = 0 := by
    push_cast
    exact h3
  have h5 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a*b) 3).mp h4
  exact_mod_cast h5

theorem three_not_dvd_sq_add_one (n : ℤ) : ¬ (3 : ℤ) ∣ n ^ 2 + 1 := by
  intro h
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 2 + 1) 3).mpr h
  push_cast at h2
  generalize (n : ZMod 3) = x at h2
  revert x
  decide

theorem coprime_add_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a + b) (a * b) := by
  have h' : Nat.gcd a b = 1 := h
  have h1 : Nat.Coprime (a + b) a := by
    have hd1 : Nat.gcd (a + b) a ∣ a + b := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (a + b) a ∣ a := Nat.gcd_dvd_right _ _
    have hb : Nat.gcd (a + b) a ∣ b := by
      first
        | exact (Nat.dvd_add_right hd2).mp hd1
        | exact (Nat.dvd_add_iff_right hd2).mpr hd1
        | simpa using Nat.dvd_sub hd1 hd2
        | simpa using Nat.dvd_sub' hd1 hd2
    have : Nat.gcd (a + b) a ∣ Nat.gcd a b := Nat.dvd_gcd hd2 hb
    rw [h'] at this
    exact Nat.eq_one_of_dvd_one this
  have h2 : Nat.Coprime (a + b) b := by
    have hd1 : Nat.gcd (a + b) b ∣ a + b := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (a + b) b ∣ b := Nat.gcd_dvd_right _ _
    have ha : Nat.gcd (a + b) b ∣ a := by
      first
        | exact (Nat.dvd_add_left hd2).mp hd1
        | exact (Nat.dvd_add_iff_left hd2).mpr hd1
        | simpa using Nat.dvd_sub hd1 hd2
        | simpa using Nat.dvd_sub' hd1 hd2
    have : Nat.gcd (a + b) b ∣ Nat.gcd a b := Nat.dvd_gcd ha hd2
    rw [h'] at this
    exact Nat.eq_one_of_dvd_one this
  exact Nat.Coprime.mul_right h1 h2

theorem coprime_two_mul_add_one_nine_mul_add_four (n : ℕ) : Nat.Coprime (2 * n + 1) (9 * n + 4) := by
  have h1 : Nat.gcd (2*n+1) (9*n+4) ∣ 2*n+1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (2*n+1) (9*n+4) ∣ 9*n+4 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (2*n+1) (9*n+4) ∣ 9*(2*n+1) := Dvd.dvd.mul_left h1 9
  have h4 : Nat.gcd (2*n+1) (9*n+4) ∣ 2*(9*n+4) := Dvd.dvd.mul_left h2 2
  have h5 : 9*(2*n+1) = 2*(9*n+4) + 1 := by ring
  rw [h5] at h3
  have h6 : Nat.gcd (2*n+1) (9*n+4) ∣ 1 := (Nat.dvd_add_right h4).mp h3
  exact Nat.dvd_one.mp h6

theorem exists_mul_inverse_modEq_of_coprime (a n : ℕ) (h : Nat.Coprime a n) : ∃ x : ℕ, a * x ≡ 1 [MOD n] := by
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder h 0 1
  have hd : a ∣ k := (Nat.modEq_zero_iff_dvd).mp hk1
  obtain ⟨x, hx⟩ := hd
  refine ⟨x, ?_⟩
  rw [← hx]
  exact hk2

theorem int_gcd_eq_of_modEq (a b n : ℤ) (h : a ≡ b [ZMOD n]) : Int.gcd a n = Int.gcd b n := by
  obtain ⟨k, hk⟩ := h.dvd
  have hb : b = a + n * k := by linarith
  have ha : a = b - n * k := by linarith
  have h1 : (Int.gcd a n : ℤ) ∣ b := by
    rw [hb]
    exact dvd_add (Int.gcd_dvd_left ..) (dvd_mul_of_dvd_left (Int.gcd_dvd_right ..) k)
  have h2 : (Int.gcd b n : ℤ) ∣ a := by
    rw [ha]
    exact dvd_sub (Int.gcd_dvd_left ..) (dvd_mul_of_dvd_left (Int.gcd_dvd_right ..) k)
  apply Nat.dvd_antisymm
  · exact Int.dvd_gcd h1 (Int.gcd_dvd_right ..)
  · exact Int.dvd_gcd h2 (Int.gcd_dvd_right ..)

theorem factorial_add_not_prime (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) : ¬ Nat.Prime (Nat.factorial n + k) := by
  intro hp
  have h1 : k ∣ Nat.factorial n := Nat.dvd_factorial (by omega) hkn
  have h2 : k ∣ Nat.factorial n + k := (Nat.dvd_add_right h1).mpr (dvd_refl k)
  rcases hp.eq_one_or_self_of_dvd k h2 with h | h
  · omega
  · have := Nat.factorial_pos n
    omega

theorem zmod_prime_sq_eq_one_iff (p : ℕ) (hp : p.Prime) (x : ZMod p) (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  haveI := Fact.mk hp
  have h2 : (x - 1) * (x + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · left
    linear_combination h3
  · right
    linear_combination h3

theorem ten_pow_modEq_one_mod_nine (n : ℕ) : 10 ^ n ≡ 1 [MOD 9] := by
  have h : 10 ≡ 1 [MOD 9] := by decide
  have := h.pow n
  rwa [one_pow] at this

theorem two_pow_sub_one_dvd_of_dvd (m n : ℕ) (h : m ∣ n) : 2 ^ m - 1 ∣ 2 ^ n - 1 := by
  have key : ∀ a : ℕ, 1 ≤ a → ∀ k : ℕ, a - 1 ∣ a ^ k - 1 := by
    intro a ha k
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : 1 ≤ (b + 1) ^ k := Nat.one_le_pow _ _ (by omega)
      obtain ⟨c, hc⟩ : ∃ c, (b + 1) ^ k = c + 1 := ⟨(b + 1) ^ k - 1, by omega⟩
      have ih' : b ∣ c := by simpa [hc] using ih
      have e : (c + 1) * (b + 1) - 1 = b * (c + 1) + c := by
        have : (c + 1) * (b + 1) = (b * (c + 1) + c) + 1 := by ring
        omega
      have g : b + 1 - 1 = b := by omega
      rw [pow_succ, hc, e, g]
      exact dvd_add (dvd_mul_right _ _) ih'
  obtain ⟨k, rfl⟩ := h
  rw [pow_mul]
  exact key _ Nat.one_le_two_pow k

theorem twin_prime_six_dvd_succ (p : ℕ) (hp : p.Prime) (hq : (p + 2).Prime) (h : 5 ≤ p) : 6 ∣ p + 1 := by
  have h2 : ¬ 2 ∣ p := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 2 hd with h' | h' <;> omega
  have h3 : ¬ 3 ∣ p := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 3 hd with h' | h' <;> omega
  have h3' : ¬ 3 ∣ p + 2 := fun hd => by
    rcases hq.eq_one_or_self_of_dvd 3 hd with h' | h' <;> omega
  clear hp hq h
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 6 ∧ p = 6 * q + r :=
    ⟨p / 6, p % 6, by omega, by omega⟩
  interval_cases r <;> omega

theorem prime_sq_mod_24_eq_one (p : ℕ) (hp : p.Prime) (h : 5 ≤ p) : p ^ 2 % 24 = 1 := by
  have h2 : p % 2 ≠ 0 := by
    intro h0
    have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have h3 : p % 3 ≠ 0 := by
    intro h0
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hr : p ^ 2 % 24 = (p % 24) ^ 2 % 24 := Nat.pow_mod p 2 24
  have h2' : (p % 24) % 2 ≠ 0 := by omega
  have h3' : (p % 24) % 3 ≠ 0 := by omega
  have hlt : p % 24 < 24 := Nat.mod_lt _ (by norm_num)
  rw [hr]
  generalize p % 24 = r at h2' h3' hlt
  interval_cases r <;> first | omega | simp_all

theorem fermat_little_int_modEq (p : ℕ) (hp : p.Prime) (a : ℤ) : a ^ p ≡ a [ZMOD p] := by
  haveI := Fact.mk hp
  refine (ZMod.intCast_eq_intCast_iff _ _ p).mp ?_
  push_cast
  exact ZMod.pow_card _

theorem prime_of_prime_two_pow_sub_one (n : ℕ) (h : Nat.Prime (2 ^ n - 1)) : n.Prime := by
  have hn1 : n ≠ 1 := by
    rintro rfl
    norm_num at h
  first
    | exact (Nat.prime_of_pow_sub_one_prime hn1 h).2
    | exact (Nat.prime_of_pow_sub_one_prime h hn1).2

theorem totient_prime_sq (p : ℕ) (hp : p.Prime) : Nat.totient (p ^ 2) = p * (p - 1) := by
  have h := Nat.totient_prime_pow_succ hp 1
  simpa using h

theorem card_divisors_prime_sq (p : ℕ) (hp : p.Prime) : (p ^ 2).divisors.card = 3 := by
  first
  | (rw [Nat.divisors_prime_pow hp]; simp)
  | (rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range])
  | (simp [Nat.divisors_prime_pow hp])

theorem twenty_eight_is_perfect : ∑ d ∈ Nat.properDivisors 28, d = 28 := by
  first
    | decide
    | rfl
    | (simp [Nat.properDivisors, Finset.sum_filter, Finset.sum_range_succ])
    | (norm_num [Nat.properDivisors, Finset.sum_filter, Finset.sum_range_succ])

theorem fifth_pow_mod_ten (n : ℕ) : n ^ 5 % 10 = n % 10 := by
  have h : n % 10 < 10 := Nat.mod_lt _ (by norm_num)
  rw [Nat.pow_mod]
  generalize n % 10 = k at h ⊢
  interval_cases k <;> norm_num

theorem sum_two_squares_mod_four_ne_three (x y : ℤ) : (x ^ 2 + y ^ 2) % 4 ≠ 3 := by
  have hx2 : x^2 % 4 = (x%4)*(x%4) % 4 := by rw [pow_two, Int.mul_emod]
  have hy2 : y^2 % 4 = (y%4)*(y%4) % 4 := by rw [pow_two, Int.mul_emod]
  have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  have hy : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
  rcases hx with h | h | h | h <;> rcases hy with k | k | k | k <;>
    rw [h] at hx2 <;> rw [k] at hy2 <;> omega

end NumberTheory
