import Mathlib

namespace NumberTheory

theorem dvd_add_cancel_iff {R : Type*} [Ring R] {d x y : R}
    (h : d ∣ x) : d ∣ x + y ↔ d ∣ y := by
  refine ⟨fun H => ?_, dvd_add h⟩
  convert dvd_sub H h using 1 <;> abel

lemma nat_dvd_add_cancel_iff {d x y : ℕ} (h : d ∣ x) :
    d ∣ x + y ↔ d ∣ y := by
  have hi : (d : ℤ) ∣ (x : ℤ) := by exact_mod_cast h
  exact_mod_cast dvd_add_cancel_iff (y := (y : ℤ)) hi

theorem int_dvd_of_dvd_add_of_dvd_left (a b c : ℤ) (h1 : a ∣ b + c) (h2 : a ∣ b) : a ∣ c := (dvd_add_cancel_iff h2).mp h1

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

theorem dvd_in_short_window (n d : ℕ) (hd : d = 2 ∨ d = 3 := by decide) :
    d ∣ n ∨ d ∣ n + 1 ∨ (d = 3 ∧ d ∣ n + 2) := by
  rcases hd with rfl | rfl <;> omega

theorem six_dvd_three_consecutive_product (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  have := dvd_in_short_window n 2
  have := dvd_in_short_window n 3
  apply (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd <;>
    grind only [← dvd_mul_of_dvd_left, ← dvd_mul_of_dvd_right]

theorem even_mul_succ_self (n : ℕ) : Even (n * (n + 1)) := by
  rw [even_iff_two_dvd]
  have := dvd_in_short_window n 2
  grind only [← dvd_mul_of_dvd_left, ← dvd_mul_of_dvd_right]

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
  have aux (x y : ℕ) (hc : Nat.Coprime x y) : Nat.Coprime (x + y) x := by
    have hx := Nat.gcd_dvd_right (x + y) x
    have hy := (nat_dvd_add_cancel_iff hx).mp (Nat.gcd_dvd_left (x + y) x)
    have hd := Nat.dvd_gcd hx hy
    rw [show Nat.gcd x y = 1 from hc] at hd
    exact Nat.dvd_one.mp hd
  exact Nat.Coprime.mul_right (aux a b h) (by simpa [add_comm] using aux b a h.symm)

theorem coprime_two_mul_add_one_nine_mul_add_four (n : ℕ) : Nat.Coprime (2 * n + 1) (9 * n + 4) := by
  have hl := (Nat.gcd_dvd_left (2 * n + 1) (9 * n + 4)).mul_left 9
  have hr := (Nat.gcd_dvd_right (2 * n + 1) (9 * n + 4)).mul_left 2
  rw [show 9 * (2 * n + 1) = 2 * (9 * n + 4) + 1 by ring] at hl
  exact Nat.dvd_one.mp ((nat_dvd_add_cancel_iff hr).mp hl)

theorem exists_mul_inverse_modEq_of_coprime (a n : ℕ) (h : Nat.Coprime a n) : ∃ x : ℕ, a * x ≡ 1 [MOD n] := by
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder h 0 1
  have hd : a ∣ k := (Nat.modEq_zero_iff_dvd).mp hk1
  obtain ⟨x, hx⟩ := hd
  refine ⟨x, ?_⟩
  rw [← hx]
  exact hk2

theorem int_gcd_eq_of_modEq (a b n : ℤ) (h : a ≡ b [ZMOD n]) : Int.gcd a n = Int.gcd b n := by
  obtain ⟨k, hk⟩ := h.dvd
  have e : a + n * k = b := by linarith
  have aux (d : ℤ) (hd : d ∣ n) : d ∣ b ↔ d ∣ a := by
    rw [← e, add_comm a]
    exact dvd_add_cancel_iff (dvd_mul_of_dvd_left hd k)
  apply Nat.dvd_antisymm
  · exact Int.dvd_gcd ((aux _ (Int.gcd_dvd_right a n)).mpr (Int.gcd_dvd_left a n))
      (Int.gcd_dvd_right a n)
  · exact Int.dvd_gcd ((aux _ (Int.gcd_dvd_right b n)).mp (Int.gcd_dvd_left b n))
      (Int.gcd_dvd_right b n)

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
  have := dvd_in_short_window p 2
  have := dvd_in_short_window p 3
  apply (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd <;>
    grind only [→ Nat.Prime.eq_one_or_self_of_dvd]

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
