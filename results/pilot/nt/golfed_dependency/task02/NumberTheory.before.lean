import Mathlib

namespace NumberTheory

theorem int_dvd_of_dvd_add_of_dvd_left (a b c : ℤ) (h1 : a ∣ b + c) (h2 : a ∣ b) : a ∣ c := by convert dvd_sub h1 h2 <;> ring

theorem six_dvd_cube_sub_self (n : ℤ) : (6 : ℤ) ∣ n ^ 3 - n := by
  generalize h : n % 6 = r
  have : 0 ≤ r := by omega
  have : r < 6 := by omega
  interval_cases r <;>
    simp [*, Int.dvd_iff_emod_eq_zero, pow_succ, Int.sub_emod, Int.mul_emod]

theorem sq_mod_four_zero_or_one (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  have := Nat.mod_lt n (by decide : 0 < 4)
  rw [Nat.pow_mod]
  interval_cases (n % 4) <;> decide

theorem odd_sq_mod_eight_eq_one (n : ℕ) (h : Odd n) : n ^ 2 % 8 = 1 := by
  obtain ⟨k, hk⟩ := h
  rw [Nat.pow_mod]
  obtain h | h | h | h : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  all_goals simp [h]

theorem three_dvd_cube_add_two_mul (n : ℤ) : (3 : ℤ) ∣ n ^ 3 + 2 * n := by
  obtain ⟨k,r,rfl,h⟩ : ∃ k r : ℤ, n = 3*k+r ∧ (r=0 ∨ r=1 ∨ r=2) :=
    ⟨n/3,n%3,by omega⟩
  refine ⟨k*(9*k*(k+r)+3*r^2+2)+r^2, ?_⟩
  rcases h with rfl | rfl | rfl <;> ring

theorem six_dvd_three_consecutive_product (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact (by decide : ∀ x : ZMod 6, x * (x + 1) * (x + 2) = 0) n

theorem even_mul_succ_self (n : ℕ) : Even (n * (n + 1)) := (Nat.even_or_odd n).elim (·.mul_right _) (·.add_one.mul_left _)

theorem pythagorean_triple_three_dvd_mul (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : (3 : ℤ) ∣ a * b := by
  have key : ∀ x y z : ZMod 3, x^2 + y^2 = z^2 → x*y = 0 := by decide
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  apply key _ _ c
  exact_mod_cast congrArg (Int.cast : ℤ → ZMod 3) h

theorem three_not_dvd_sq_add_one (n : ℤ) : ¬ (3 : ℤ) ∣ n ^ 2 + 1 := by
  intro h
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 h
  push_cast at this
  generalize (n : ZMod 3) = x at this
  revert x
  decide

theorem coprime_add_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a + b) (a * b) := by
  have H : Nat.gcd a b = 1 := h
  refine Nat.Coprime.mul_right (Nat.eq_one_of_dvd_one ?_) (Nat.eq_one_of_dvd_one ?_) <;>
    rw [← H] <;> apply Nat.dvd_gcd <;>
    first
    | exact Nat.gcd_dvd_right ..
    | simpa using Nat.dvd_sub (Nat.gcd_dvd_left (a + b) a) (Nat.gcd_dvd_right (a + b) a)
    | simpa using Nat.dvd_sub (Nat.gcd_dvd_left (a + b) b) (Nat.gcd_dvd_right (a + b) b)

theorem coprime_two_mul_add_one_nine_mul_add_four (n : ℕ) : Nat.Coprime (2 * n + 1) (9 * n + 4) := by
  apply Nat.dvd_one.mp
  apply (Nat.dvd_add_right ((Nat.gcd_dvd_right _ _).mul_left 2)).mp
  rw [show 2 * (9 * n + 4) + 1 = 9 * (2 * n + 1) by ring]
  exact (Nat.gcd_dvd_left _ _).mul_left 9

theorem exists_mul_inverse_modEq_of_coprime (a n : ℕ) (h : Nat.Coprime a n) : ∃ x : ℕ, a * x ≡ 1 [MOD n] := let ⟨_, p, q⟩ := Nat.chineseRemainder h 0 1
   let ⟨x, e⟩ := Nat.modEq_zero_iff_dvd.mp p
   ⟨x, e ▸ q⟩

theorem int_gcd_eq_of_modEq (a b n : ℤ) (h : a ≡ b [ZMOD n]) : Int.gcd a n = Int.gcd b n := by
  obtain ⟨k, hk⟩ := h.dvd
  apply Nat.dvd_antisymm <;> refine Int.dvd_gcd ?_ (Int.gcd_dvd_right ..)
  all_goals
    first
    | rw [show b = a + n * k by linarith]
      apply dvd_add (Int.gcd_dvd_left ..)
    | rw [show a = b - n * k by linarith]
      apply dvd_sub (Int.gcd_dvd_left ..)
    exact dvd_mul_of_dvd_left (Int.gcd_dvd_right ..) k

theorem factorial_add_not_prime (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) : ¬ Nat.Prime (Nat.factorial n + k) := by
  intro hp
  have := hp.eq_one_or_self_of_dvd k
    ((Nat.dvd_add_right (Nat.dvd_factorial (by omega) hkn)).2 (dvd_refl k))
  have := Nat.factorial_pos n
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
  simpa only [one_pow] using (by decide : 10 ≡ 1 [MOD 9]).pow n

theorem two_pow_sub_one_dvd_of_dvd (m n : ℕ) (h : m ∣ n) : 2 ^ m - 1 ∣ 2 ^ n - 1 := by
  obtain ⟨k, rfl⟩ := h
  rw [pow_mul]
  have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  generalize 2 ^ m = a at *
  rcases a with _ | b
  · omega
  change b ∣ (b + 1) ^ k - 1
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have hp' : 1 ≤ (b + 1) ^ k := Nat.one_le_pow _ _ (by omega)
    generalize (b + 1) ^ k = x at *
    rcases x with _ | c
    · omega
    rw [show (c + 1) * (b + 1) = b * (c + 1) + c + 1 by ring]
    exact dvd_add (dvd_mul_right _ _) ih

theorem twin_prime_six_dvd_succ (p : ℕ) (hp : p.Prime) (hq : (p + 2).Prime) (h : 5 ≤ p) : 6 ∣ p + 1 := by
  have a : ¬ 2 ∣ p := fun d => by
    have := hp.eq_one_or_self_of_dvd 2 d
    omega
  have b : ¬ 3 ∣ p := fun d => by
    have := hp.eq_one_or_self_of_dvd 3 d
    omega
  have c : ¬ 3 ∣ p + 2 := fun d => by
    have := hq.eq_one_or_self_of_dvd 3 d
    omega
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 6 ∧ p = 6 * q + r :=
    ⟨p / 6, p % 6, by omega, by omega⟩
  interval_cases r <;> omega

theorem prime_sq_mod_24_eq_one (p : ℕ) (hp : p.Prime) (h : 5 ≤ p) : p ^ 2 % 24 = 1 := by
  obtain ⟨a, b⟩ : p % 2 ≠ 0 ∧ p % 3 ≠ 0 := by
    constructor <;> intro e <;>
      have := hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero e) <;> omega
  rw [Nat.pow_mod]
  have : p % 24 < 24 := by omega
  generalize e : p % 24 = r at *
  interval_cases r <;> first | rfl | omega

theorem fermat_little_int_modEq (p : ℕ) (hp : p.Prime) (a : ℤ) : a ^ p ≡ a [ZMOD p] := by
  haveI := Fact.mk hp
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  exact ZMod.pow_card _

theorem prime_of_prime_two_pow_sub_one (n : ℕ) (h : Nat.Prime (2 ^ n - 1)) : n.Prime := by
  refine (Nat.prime_of_pow_sub_one_prime (a := 2) ?_ ?_).2 <;> try assumption
  rintro rfl
  norm_num at h

theorem totient_prime_sq (p : ℕ) (hp : p.Prime) : Nat.totient (p ^ 2) = p * (p - 1) := by simpa using Nat.totient_prime_pow_succ hp 1

theorem card_divisors_prime_sq (p : ℕ) (hp : p.Prime) : (p ^ 2).divisors.card = 3 := by simp [Nat.divisors_prime_pow hp]

theorem twenty_eight_is_perfect : ∑ d ∈ Nat.properDivisors 28, d = 28 := by decide

theorem fifth_pow_mod_ten (n : ℕ) : n ^ 5 % 10 = n % 10 := by
  have := Nat.mod_lt n (by decide : 0 < 10)
  rw [Nat.pow_mod]
  generalize n % 10 = k at *
  interval_cases k <;> norm_num

theorem sum_two_squares_mod_four_ne_three (x y : ℤ) : (x ^ 2 + y ^ 2) % 4 ≠ 3 := by
  have h (z : ℤ) : z ^ 2 % 4 ≤ 1 := by
    rw [pow_two, Int.mul_emod]
    have : 0 ≤ z % 4 := by omega
    have : z % 4 < 4 := by omega
    interval_cases (z % 4) <;> decide
  have := h x
  have := h y
  omega

end NumberTheory
