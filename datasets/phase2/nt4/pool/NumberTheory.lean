import Mathlib

namespace NumberTheory

theorem six_dvd_n_succ_n_two_n_succ (n : ℕ) : 6 ∣ n * (n + 1) * (2 * n + 1) := by
  apply Nat.dvd_of_mod_eq_zero
  have : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases this with h|h|h|h|h|h <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem ten_dvd_fifth_power_sub_self (n : ℤ) : 10 ∣ n ^ 5 - n := by
  have key : ∀ x : ZMod 10, x ^ 5 - x = 0 := by decide
  have h : (((n ^ 5 - n : ℤ)) : ZMod 10) = 0 := by
    push_cast
    exact key _
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 5 - n) 10).mp h
  exact_mod_cast h2

theorem sq_mod_four_zero_or_one (n : ℤ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rw [pow_two, Int.mul_emod]
  rcases h with h | h | h | h <;> simp [h]

theorem odd_sq_mod_eight (n : ℤ) (h : Odd n) : n ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' k
  · subst hm
    have : (2 * (2 * m) + 1) ^ 2 = 8 * (2 * m ^ 2 + m) + 1 := by ring
    rw [this]
    omega
  · subst hm
    have : (2 * (2 * m + 1) + 1) ^ 2 = 8 * (2 * m ^ 2 + 3 * m + 1) + 1 := by ring
    rw [this]
    omega

theorem cube_mod_nine_cases (n : ℤ) : n ^ 3 % 9 = 0 ∨ n ^ 3 % 9 = 1 ∨ n ^ 3 % 9 = 8 := by
  have h : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 6 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
  have e : n ^ 3 % 9 = ((n % 9) * (n % 9) % 9 * (n % 9)) % 9 := by
    rw [pow_succ, pow_two, Int.mul_emod, Int.mul_emod n n]
  rw [e]
  rcases h with h|h|h|h|h|h|h|h|h <;> rw [h] <;> norm_num

theorem sum_two_squares_ne_four_mul_add_three (x y k : ℤ) : x ^ 2 + y ^ 2 ≠ 4 * k + 3 := by
  intro h
  obtain ⟨a, ha | ha⟩ := Int.even_or_odd' x <;>
  obtain ⟨b, hb | hb⟩ := Int.even_or_odd' y <;>
  subst ha hb
  · have h1 : 4 * (a^2 + b^2 - k) = 3 := by linarith
    generalize a^2 + b^2 - k = t at h1
    omega
  · have h1 : 4 * (a^2 + b^2 + b - k) = 2 := by nlinarith
    generalize a^2 + b^2 + b - k = t at h1
    omega
  · have h1 : 4 * (a^2 + a + b^2 - k) = 2 := by nlinarith
    generalize a^2 + a + b^2 - k = t at h1
    omega
  · have h1 : 4 * (a^2 + a + b^2 + b - k) = 1 := by nlinarith
    generalize a^2 + a + b^2 + b - k = t at h1
    omega

theorem sq_ne_three_mul_sq_add_two (x y : ℤ) : x ^ 2 ≠ 3 * y ^ 2 + 2 := by
  intro h
  have h1 : x^2 % 3 = 2 := by omega
  have h2 : x^2 % 3 = ((x%3)*(x%3)) % 3 := by rw [pow_two, Int.mul_emod]
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hx with hx | hx | hx <;> rw [hx] at h2 <;> omega

theorem prime_mod_six_of_gt_three (p : ℕ) (hp : Nat.Prime p) (h : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    omega
  have h3 : ¬ 3 ∣ p := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    omega
  omega

theorem prime_sq_mod_24_of_gt_three (p : ℕ) (hp : Nat.Prime p) (h : 3 < p) : p ^ 2 % 24 = 1 := by
  have h2 : p % 2 = 1 := by
    by_contra hc
    have hd : 2 ∣ p := by omega
    rcases (Nat.Prime.eq_one_or_self_of_dvd hp 2 hd) with h' | h' <;> omega
  have h3 : p % 3 ≠ 0 := by
    intro hc
    have hd : 3 ∣ p := by omega
    rcases (Nat.Prime.eq_one_or_self_of_dvd hp 3 hd) with h' | h' <;> omega
  have key : p^2 % 24 = (p%24)^2 % 24 := Nat.pow_mod p 2 24
  have hr : p % 24 < 24 := Nat.mod_lt _ (by norm_num)
  have a : (p%24) % 2 = 1 := by omega
  have b : (p%24) % 3 ≠ 0 := by omega
  rw [key]
  clear key h2 h3
  generalize p % 24 = r at *
  interval_cases r <;> first | omega | simp_all

theorem coprime_consecutive_odd_numbers (n : ℕ) : Nat.Coprime (2 * n + 1) (2 * n + 3) := by
  have h1 : Nat.gcd (2*n+1) (2*n+3) ∣ 2*n+1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (2*n+1) (2*n+3) ∣ 2*n+3 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (2*n+1) (2*n+3) ∣ 2 := by
    have e : 2*n+3 = (2*n+1) + 2 := by ring
    rw [e] at h2
    first
      | exact (Nat.dvd_add_right h1).mp h2
      | exact (Nat.dvd_add_iff_right h1).mpr h2
      | simpa using dvd_sub' h2 h1
  have h4 : Nat.gcd (2*n+1) (2*n+3) ≤ 2 := Nat.le_of_dvd (by norm_num) h3
  show Nat.gcd (2*n+1) (2*n+3) = 1
  generalize Nat.gcd (2*n+1) (2*n+3) = d at *
  interval_cases d
  · simp at h3
  · rfl
  · omega

theorem coprime_add_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a + b) (a * b) := by
  have h1 : Nat.Coprime (a + b) b := by
    first
    | exact Nat.coprime_add_self_left.mpr h
    | simpa using h
  have h2 : Nat.Coprime (a + b) a := by
    have : Nat.Coprime (b + a) a := by
      first
      | exact Nat.coprime_add_self_left.mpr h.symm
      | simpa using h.symm
    rwa [add_comm] at this
  exact Nat.Coprime.mul_right h2 h1

theorem gcd_add_mul_right_eq (a b k : ℕ) : Nat.gcd (a + k * b) b = Nat.gcd a b := by
  calc Nat.gcd (a + k*b) b = Nat.gcd b (a + k*b) := Nat.gcd_comm _ _
    _ = Nat.gcd ((a + k*b) % b) b := Nat.gcd_rec _ _
    _ = Nat.gcd (a % b) b := by rw [Nat.add_mul_mod_self_right]
    _ = Nat.gcd b a := (Nat.gcd_rec _ _).symm
    _ = Nat.gcd a b := Nat.gcd_comm _ _

theorem int_gcd_add_self_right (a b : ℤ) : Int.gcd a (a + b) = Int.gcd a b := by
  first
  | exact Int.gcd_self_add_right a b
  | (apply Nat.dvd_antisymm
     · rw [← Int.natCast_dvd_natCast]
       have h1 : ((Int.gcd a (a + b) : ℕ) : ℤ) ∣ a := Int.gcd_dvd_left ..
       have h2 : ((Int.gcd a (a + b) : ℕ) : ℤ) ∣ a + b := Int.gcd_dvd_right ..
       have h3 : ((Int.gcd a (a + b) : ℕ) : ℤ) ∣ b := by
         have := dvd_sub h2 h1
         simpa using this
       exact Int.dvd_gcd h1 h3
     · rw [← Int.natCast_dvd_natCast]
       have h1 : ((Int.gcd a b : ℕ) : ℤ) ∣ a := Int.gcd_dvd_left ..
       have h2 : ((Int.gcd a b : ℕ) : ℤ) ∣ b := Int.gcd_dvd_right ..
       exact Int.dvd_gcd h1 (dvd_add h1 h2))

theorem int_gcd_eq_of_modeq (a b : ℤ) (n : ℕ) (h : Int.ModEq (n : ℤ) a b) : Int.gcd a n = Int.gcd b n := by
  have key : ∀ x y : ℤ, (n:ℤ) ∣ y - x → Int.gcd x n ∣ Int.gcd y n := by
    intro x y hd
    have h1 : ((Int.gcd x n : ℕ):ℤ) ∣ x := by
      first | exact Int.gcd_dvd_left | exact Int.gcd_dvd_left _ _
    have h2 : ((Int.gcd x n : ℕ):ℤ) ∣ (n:ℤ) := by
      first | exact Int.gcd_dvd_right | exact Int.gcd_dvd_right _ _
    have h3 : ((Int.gcd x n : ℕ):ℤ) ∣ y := by
      have := dvd_add h1 (dvd_trans h2 hd)
      simpa using this
    have h4 : ((Int.gcd x n : ℕ):ℤ) ∣ ((Int.gcd y n : ℕ):ℤ) := by
      first | exact Int.dvd_gcd h3 h2 | exact Int.dvd_coe_gcd h3 h2
    exact Int.natCast_dvd_natCast.mp h4
  apply Nat.dvd_antisymm
  · exact key a b (Int.modEq_iff_dvd.mp h)
  · exact key b a (Int.modEq_iff_dvd.mp h.symm)

theorem int_bezout_exists (a b : ℤ) : ∃ x y : ℤ, (Int.gcd a b : ℤ) = a * x + b * y := by
  exact ⟨Int.gcdA a b, Int.gcdB a b, Int.gcd_eq_gcd_ab a b⟩

theorem modeq_mul_of_coprime_moduli (m n a b : ℕ) (h : Nat.Coprime m n) (hm : Nat.ModEq m a b) (hn : Nat.ModEq n a b) : Nat.ModEq (m * n) a b := by
  first
  | exact (Nat.modEq_and_modEq_iff_modEq_mul h).1 ⟨hm, hn⟩
  | (rw [Nat.modEq_iff_dvd] at *
     have h' : IsCoprime (m : ℤ) (n : ℤ) := by
       rw [Nat.isCoprime_iff_coprime]; exact h
     push_cast
     exact h'.mul_dvd hm hn)

theorem exists_inverse_mod_of_coprime (a n : ℕ) (h : Nat.Coprime a n) : ∃ x : ℕ, Nat.ModEq n (a * x) 1 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h' : Nat.gcd a 0 = 1 := h
    simp at h'
    subst h'
    exact ⟨1, by simp [Nat.ModEq]⟩
  · have key := Nat.gcd_eq_gcd_ab a n
    rw [Nat.Coprime.gcd_eq_one h] at key
    push_cast at key
    obtain ⟨x, hx⟩ : ∃ x : ℕ, (x : ℤ) = Nat.gcdA a n % (n : ℤ) :=
      ⟨(Nat.gcdA a n % (n : ℤ)).toNat,
        Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))⟩
    refine ⟨x, ?_⟩
    rw [Nat.modEq_iff_dvd]
    push_cast
    rw [hx, Int.emod_def]
    refine ⟨Nat.gcdB a n + a * (Nat.gcdA a n / n), ?_⟩
    linear_combination key

theorem int_dvd_antisymm_up_to_sign (a b : ℤ) (h1 : a ∣ b) (h2 : b ∣ a) : a = b ∨ a = -b := by
  exact Int.natAbs_eq_natAbs_iff.mp (Int.natAbs_eq_of_dvd_dvd h1 h2)

theorem gcd_two_pow_sub_one (a b : ℕ) : Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ (Nat.gcd a b) - 1 := by
  have key : ∀ m x t : ℕ, Nat.gcd m (x + m * t) = Nat.gcd m x := by
    intro m x t
    apply Nat.dvd_antisymm
    · have h1 : Nat.gcd m (x + m * t) ∣ m := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd m (x + m * t) ∣ x + m * t := Nat.gcd_dvd_right _ _
      have h3 : Nat.gcd m (x + m * t) ∣ m * t := Dvd.dvd.mul_right h1 t
      have h2' : Nat.gcd m (x + m * t) ∣ m * t + x := by
        rw [Nat.add_comm (m * t) x]
        exact h2
      have h4 : Nat.gcd m (x + m * t) ∣ x := (Nat.dvd_add_right h3).mp h2'
      exact Nat.dvd_gcd h1 h4
    · have h1 : Nat.gcd m x ∣ m := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd m x ∣ x := Nat.gcd_dvd_right _ _
      exact Nat.dvd_gcd h1 (dvd_add h2 (Dvd.dvd.mul_right h1 t))
  have aux : ∀ c q : ℕ, ∃ k, (c + 1) ^ q = c * k + 1 := by
    intro c q
    induction q with
    | zero => exact ⟨0, by simp⟩
    | succ q ihq =>
      obtain ⟨k, hk⟩ := ihq
      exact ⟨k * (c + 1) + 1, by rw [pow_succ, hk]; ring⟩
  induction a, b using Nat.gcd.induction with
  | H0 n => simp
  | H1 m n hm ih =>
    rw [Nat.gcd_rec m n, ← ih, Nat.gcd_comm (2 ^ (n % m) - 1)]
    have hc : 2 ^ m - 1 + 1 = 2 ^ m := Nat.sub_add_cancel (Nat.one_le_two_pow)
    obtain ⟨k, hk⟩ := aux (2 ^ m - 1) (n / m)
    rw [hc] at hk
    have h2 : 2 ^ n = 2 ^ (n % m) * (2 ^ m) ^ (n / m) := by
      conv_lhs => rw [← Nat.mod_add_div n m]
      rw [pow_add, pow_mul]
    have hY : 1 ≤ 2 ^ (n % m) := Nat.one_le_two_pow
    have hb : 2 ^ n - 1 = (2 ^ (n % m) - 1) + (2 ^ m - 1) * (2 ^ (n % m) * k) := by
      rw [h2, hk]
      generalize 2 ^ m - 1 = c
      generalize 2 ^ (n % m) = Y at hY ⊢
      have e : Y * (c * k + 1) = Y * (c * k) + Y := by ring
      have e2 : c * (Y * k) = Y * (c * k) := by ring
      rw [e, e2]
      generalize Y * (c * k) = Z
      omega
    rw [hb, key]

theorem prime_exponent_of_prime_two_pow_sub_one (n : ℕ) (h : Nat.Prime (2 ^ n - 1)) : Nat.Prime n := by
  have hn : n ≠ 1 := by
    rintro rfl
    norm_num at h
  exact (Nat.prime_of_pow_sub_one_prime hn h).2

theorem add_dvd_odd_pow_add_pow (a b : ℤ) (n : ℕ) : a + b ∣ a ^ (2 * n + 1) + b ^ (2 * n + 1) := by
  exact Odd.add_dvd_pow_add_pow a b (odd_two_mul_add_one n)

theorem nine_dvd_ten_pow_sub_one (n : ℕ) : 9 ∣ 10 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 1 ≤ 10 ^ n := Nat.one_le_pow _ _ (by norm_num)
    obtain ⟨k, hk⟩ := ih
    rw [pow_succ]
    exact ⟨10 * k + 1, by omega⟩

theorem card_divisors_of_prime (p : ℕ) (hp : Nat.Prime p) : (Nat.divisors p).card = 2 := by
  rw [Nat.Prime.divisors hp]
  exact Finset.card_pair hp.one_lt.ne

theorem sum_divisors_prime_pow_eq_geom_sum (p k : ℕ) (hp : Nat.Prime p) : ∑ d ∈ Nat.divisors (p ^ k), d = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  exact Nat.sum_divisors_prime_pow (f := fun d => d) hp

theorem totient_prime_sq (p : ℕ) (hp : Nat.Prime p) : Nat.totient (p ^ 2) = p * (p - 1) := by
  rw [Nat.totient_prime_pow hp (by norm_num)]
  simp

theorem prime_dvd_factorial_add_one_gt (p n : ℕ) (hp : Nat.Prime p) (h : p ∣ Nat.factorial n + 1) : n < p := by
  by_contra hn
  have hn' : p ≤ n := not_lt.mp hn
  have h1 : p ∣ Nat.factorial n := Nat.dvd_factorial hp.pos hn'
  have h2 : p ∣ 1 := by
    first
      | exact (Nat.dvd_add_right h1).mp h
      | exact (Nat.dvd_add_iff_right h1).mpr h
      | (have h4 := Nat.dvd_sub h h1
         have h3 : Nat.factorial n + 1 - Nat.factorial n = 1 := by omega
         rw [h3] at h4
         exact h4)
  exact hp.one_lt.ne' (Nat.dvd_one.mp h2)

theorem prime_sq_sub_one_forces_two (n : ℕ) (h2 : 2 ≤ n) (h : Nat.Prime (n ^ 2 - 1)) : n = 2 := by
  by_contra hne
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have e : (m+3)^2 - 1 = (m+2)*(m+4) := by
    have : (m+3)^2 = (m+2)*(m+4)+1 := by ring
    omega
  rw [e] at h
  rcases Nat.prime_mul_iff.mp h with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega

theorem sq_modeq_one_prime_cases (p : ℕ) (a : ℤ) (hp : Nat.Prime p) (h : Int.ModEq (p : ℤ) (a ^ 2) 1) : Int.ModEq (p : ℤ) a 1 ∨ Int.ModEq (p : ℤ) a (-1) := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h1 : (p : ℤ) ∣ 1 - a ^ 2 := (Int.modEq_iff_dvd.mp h)
  have h2 : (p : ℤ) ∣ (a - 1) * (a + 1) := by
    have : (a - 1) * (a + 1) = -(1 - a ^ 2) := by ring
    rw [this]
    exact (dvd_neg).mpr h1
  rcases hp'.dvd_or_dvd h2 with h3 | h3
  · left
    apply Int.modEq_iff_dvd.mpr
    have : (1 : ℤ) - a = -(a - 1) := by ring
    rw [this]
    exact (dvd_neg).mpr h3
  · right
    apply Int.modEq_iff_dvd.mpr
    have : (-1 : ℤ) - a = -(a + 1) := by ring
    rw [this]
    exact (dvd_neg).mpr h3

theorem add_pow_prime_modeq (p a b : ℕ) (hp : Nat.Prime p) : Nat.ModEq p ((a + b) ^ p) (a ^ p + b ^ p) := by
  have := Fact.mk hp
  apply (ZMod.natCast_eq_natCast_iff _ _ _).1
  push_cast
  first
    | exact add_pow_char (ZMod p) (a : ZMod p) (b : ZMod p)
    | exact add_pow_char (a : ZMod p) (b : ZMod p)
    | exact add_pow_char p (a : ZMod p) (b : ZMod p)
    | exact add_pow_char _ _ _
    | exact add_pow_char _ _

theorem prime_dvd_pow_sub_self_int (p : ℕ) (a : ℤ) (hp : Nat.Prime p) : (p : ℤ) ∣ a ^ p - a := by
  haveI := Fact.mk hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card]
  simp

theorem wilson_int_modeq (p : ℕ) (hp : Nat.Prime p) : Int.ModEq (p : ℤ) (Nat.factorial (p - 1) : ℤ) (-1) := by
  haveI := Fact.mk hp
  apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
  have h := ZMod.wilsons_lemma (p := p)
  simpa using h

theorem three_dvd_iff_three_dvd_digit_sum (n : ℕ) : 3 ∣ n ↔ 3 ∣ (Nat.digits 10 n).sum := by
  first
    | exact Nat.three_dvd_iff n
    | exact (Nat.ModEq.dvd_iff (Nat.modEq_three_digits_sum n) (dvd_refl 3))

theorem divisors_of_twelve : Nat.divisors 12 = {1, 2, 3, 4, 6, 12} := by
  first
  | decide
  | rfl
  | (ext n; simp [Nat.mem_divisors]; constructor <;> intro h <;> omega)

theorem prime_dvd_prime_imp_eq (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ∣ q) : p = q := by
  exact (Nat.prime_dvd_prime_iff_eq hp hq).mp h

theorem factorization_prime_pow_self (p k : ℕ) (hp : Nat.Prime p) : (p ^ k).factorization p = k := by
  rw [Nat.factorization_pow]
  simp [hp.factorization_self]

theorem even_sq_add_self (n : ℕ) : Even (n ^ 2 + n) := by
  first
  | (have h : n ^ 2 + n = n * (n + 1) := by ring
     rw [h]
     exact Nat.even_mul_succ_self n)
  | (rw [Nat.even_add, Nat.even_pow]
     simp)

theorem gcd_mul_dvd_mul_gcd (a b c : ℕ) : Nat.gcd (a * b) c ∣ Nat.gcd a c * Nat.gcd b c := by
  have h1 : Nat.gcd a c * Nat.gcd b c = Nat.gcd (a * Nat.gcd b c) (c * Nat.gcd b c) :=
    (Nat.gcd_mul_right a (Nat.gcd b c) c).symm
  rw [h1]
  apply Nat.dvd_gcd
  · rw [← Nat.gcd_mul_left a b c]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_mul_left c a))
  · exact dvd_trans (Nat.gcd_dvd_right _ _) (dvd_mul_right c (Nat.gcd b c))

theorem gcd_dvd_lcm (a b : ℕ) : Nat.gcd a b ∣ Nat.lcm a b := by
  exact dvd_trans (Nat.gcd_dvd_left a b) (Nat.dvd_lcm_left a b)

theorem fermat_little_int_modeq (p : ℕ) (a : ℤ) (hp : Nat.Prime p) (h : ¬ (p : ℤ) ∣ a) : Int.ModEq (p : ℤ) (a ^ (p - 1)) 1 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h1 : IsCoprime (p : ℤ) a := (Irreducible.coprime_iff_not_dvd hpZ.irreducible).mpr h
  exact Int.ModEq.pow_card_sub_one_eq_one hp h1.symm

theorem dvd_pow_totient_sub_one (a n : ℕ) (h : Nat.Coprime a n) : n ∣ a ^ Nat.totient n - 1 := by
  have h1 : a ^ Nat.totient n ≡ 1 [MOD n] := Nat.ModEq.pow_totient h
  by_cases h0 : a ^ Nat.totient n = 0
  · rw [h0]
    simp
  · have hpos : 1 ≤ a ^ Nat.totient n := Nat.one_le_iff_ne_zero.mpr h0
    exact (Nat.modEq_iff_dvd' hpos).mp h1.symm

theorem prime_gt_two_odd (p : ℕ) (hp : Nat.Prime p) (h : 2 < p) : Odd p := by
  exact hp.odd_of_ne_two (by omega)

theorem prime_pow_dvd_pow_of_dvd_pow (p a n : ℕ) (hp : Nat.Prime p) (h : p ∣ a ^ n) : p ^ n ∣ a ^ n := by
  have h1 : p ∣ a := hp.dvd_of_dvd_pow h
  exact pow_dvd_pow_of_dvd h1 n

theorem modeq_cancel_left_of_coprime (a b c n : ℕ) (h : Nat.Coprime a n) (hmod : Nat.ModEq n (a * b) (a * c)) : Nat.ModEq n b c := by
  first
  | exact Nat.ModEq.cancel_left_of_coprime h.symm hmod
  | exact Nat.ModEq.cancel_left_of_coprime (by simpa [Nat.Coprime, Nat.gcd_comm] using h) hmod
  | (rw [Nat.modEq_iff_dvd] at hmod ⊢
     have hc : IsCoprime (n:ℤ) (a:ℤ) := (Nat.isCoprime_iff_coprime).2 h.symm
     have h2 : (n:ℤ) ∣ ((c:ℤ) - b) * a := by
       have : ((a * c : ℕ) : ℤ) - ((a * b : ℕ) : ℤ) = ((c:ℤ) - b) * a := by
         push_cast; ring
       rw [← this]; exact hmod
     exact hc.dvd_of_dvd_mul_right h2)

theorem coprime_sq_cube_of_coprime (a b : ℕ) (h : Nat.gcd a b = 1) : Nat.gcd (a ^ 2) (b ^ 3) = 1 := by
  exact Nat.Coprime.pow 2 3 h

theorem dvd_of_sq_dvd_sq_nat (a b : ℕ) (h : a ^ 2 ∣ b ^ 2) : a ∣ b := by
  first
    | exact (Nat.pow_dvd_pow_iff (by norm_num)).mp h
    | exact (Nat.pow_dvd_pow_iff (by norm_num : (2:ℕ) ≠ 0)).mp h
    | exact (Nat.pow_dvd_pow_iff_left (by norm_num)).mp h

theorem prime_not_dvd_both_consecutive (p n : ℕ) (hp : Nat.Prime p) : ¬ (p ∣ n ∧ p ∣ n + 1) := by
  rintro ⟨h1, h2⟩
  have h3 : p ∣ 1 := (Nat.dvd_add_right h1).mp h2
  exact hp.not_dvd_one h3

theorem distinct_primes_coprime (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Nat.Coprime p q := by
  exact (Nat.coprime_primes hp hq).mpr h

theorem sq_mod_three_zero_or_one (n : ℤ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rw [pow_two, Int.mul_emod]
  rcases h with h | h | h <;> rw [h] <;> norm_num

theorem sq_mod_eight_cases (n : ℤ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  have h : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
  have h2 : n ^ 2 % 8 = ((n % 8) * (n % 8)) % 8 := by
    rw [pow_two, Int.mul_emod]
  rcases h with h | h | h | h | h | h | h | h <;> simp [h2, h]

theorem fourth_power_mod_sixteen (n : ℤ) : n ^ 4 % 16 = 0 ∨ n ^ 4 % 16 = 1 := by
  have h : n % 16 = 0 ∨ n % 16 = 1 ∨ n % 16 = 2 ∨ n % 16 = 3 ∨ n % 16 = 4 ∨ n % 16 = 5 ∨ n % 16 = 6 ∨ n % 16 = 7 ∨ n % 16 = 8 ∨ n % 16 = 9 ∨ n % 16 = 10 ∨ n % 16 = 11 ∨ n % 16 = 12 ∨ n % 16 = 13 ∨ n % 16 = 14 ∨ n % 16 = 15 := by
    omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp [pow_succ, Int.mul_emod, h]

theorem fourth_power_mod_five (n : ℤ) : n ^ 4 % 5 = 0 ∨ n ^ 4 % 5 = 1 := by
  have h2 : n ^ 4 % 5 = (n % 5) ^ 4 % 5 := ((Int.mod_modEq n 5).symm.pow 4)
  have h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h with h | h | h | h | h <;> simp [h2, h]

theorem forty_two_dvd_seventh_power_sub_self (n : ℤ) : 42 ∣ n ^ 7 - n := by
  have h : ∀ x : ZMod 42, x ^ 7 - x = 0 := by decide
  have h2 : ((n ^ 7 - n : ℤ) : ZMod 42) = 0 := by
    push_cast
    exact h _
  have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 7 - n) 42).mp h2
  exact_mod_cast h3

theorem twenty_four_dvd_four_consecutive (n : ℕ) : 24 ∣ n * (n + 1) * (n + 2) * (n + 3) := by
  apply Nat.dvd_of_mod_eq_zero
  have h : n % 24 < 24 := Nat.mod_lt n (by norm_num)
  interval_cases hn : n % 24 <;> simp [Nat.mul_mod, Nat.add_mod, hn]

theorem nine_dvd_sum_three_consecutive_cubes (n : ℕ) : 9 ∣ n ^ 3 + (n + 1) ^ 3 + (n + 2) ^ 3 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : (n + 1) ^ 3 + (n + 1 + 1) ^ 3 + (n + 1 + 2) ^ 3
        = (n ^ 3 + (n + 1) ^ 3 + (n + 2) ^ 3) + 9 * (n ^ 2 + 3 * n + 3) := by
      ring
    rw [h]
    exact dvd_add ih (Dvd.intro _ rfl)

theorem sum_three_squares_ne_eight_mul_add_seven (x y z k : ℤ) : x ^ 2 + y ^ 2 + z ^ 2 ≠ 8 * k + 7 := by
  intro h
  have key : ∀ t : ℤ, t ^ 2 % 8 = 0 ∨ t ^ 2 % 8 = 1 ∨ t ^ 2 % 8 = 4 := by
    intro t
    have : t % 8 = 0 ∨ t % 8 = 1 ∨ t % 8 = 2 ∨ t % 8 = 3 ∨ t % 8 = 4 ∨ t % 8 = 5 ∨ t % 8 = 6 ∨ t % 8 = 7 := by omega
    rcases this with h | h | h | h | h | h | h | h <;> simp [pow_two, Int.mul_emod, h]
  have hx := key x
  have hy := key y
  have hz := key z
  omega

theorem sum_three_cubes_mod_nine (x y z : ℤ) : (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 4 ∧ (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 5 := by
  have h : ∀ a : ℤ, a^3 % 9 = 0 ∨ a^3 % 9 = 1 ∨ a^3 % 9 = 8 := by
    intro a
    have : a % 9 = 0 ∨ a % 9 = 1 ∨ a % 9 = 2 ∨ a % 9 = 3 ∨ a % 9 = 4 ∨ a % 9 = 5 ∨ a % 9 = 6 ∨ a % 9 = 7 ∨ a % 9 = 8 := by omega
    rcases this with h|h|h|h|h|h|h|h|h <;> simp [pow_succ, Int.mul_emod, h]
  have hx := h x
  have hy := h y
  have hz := h z
  generalize x^3 = a at *
  generalize y^3 = b at *
  generalize z^3 = c at *
  omega

theorem three_dvd_pythagorean_leg_product (x y z : ℤ) (h : x ^ 2 + y ^ 2 = z ^ 2) : 3 ∣ x * y := by
  have h1 : (x*x + y*y) % 3 = (z*z) % 3 := by
    have : x*x + y*y = z*z := by nlinarith [h]
    rw [this]
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  have hz : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
  rw [Int.dvd_iff_emod_eq_zero]
  rw [Int.add_emod, Int.mul_emod x x, Int.mul_emod y y, Int.mul_emod z z] at h1
  rw [Int.mul_emod]
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rcases hz with hz | hz | hz <;>
    simp [hx, hy, hz] at h1 ⊢

theorem not_three_dvd_sq_add_one (n : ℤ) : ¬ ((3 : ℤ) ∣ n ^ 2 + 1) := by
  intro h
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (n^2+1) 3).mpr h
  push_cast at h2
  generalize (n : ZMod 3) = x at h2
  revert x
  decide

theorem three_dvd_two_pow_add_one_of_odd (n : ℕ) (h : Odd n) : 3 ∣ 2 ^ n + 1 := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h2 : 2^(2*(k+1)+1) = 4 * 2^(2*k+1) := by ring
    rw [h2]
    generalize 2^(2*k+1) = x at ih ⊢
    omega

theorem sixty_four_dvd_nine_pow_sub_eight_mul_sub_one (n : ℕ) : (64 : ℤ) ∣ 9 ^ n - 8 * (n : ℤ) - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨9 * m + k, by push_cast; rw [pow_succ]; linarith⟩

theorem one_thirty_three_dvd_eleven_twelve_pow (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : (11:ℕ)^(n+1+2) + 12^(2*(n+1)+1)
        = 11 * (11^(n+2) + 12^(2*n+1)) + 133 * 12^(2*n+1) := by ring
    rw [h1]
    exact dvd_add (Dvd.dvd.mul_left ih 11) (Dvd.intro _ rfl)

theorem ten_pow_modeq_neg_one_pow_mod_eleven (n : ℕ) : Int.ModEq 11 ((10 : ℤ) ^ n) ((-1) ^ n) := by
  have h : (10 : ℤ) ≡ -1 [ZMOD 11] := by
    unfold Int.ModEq
    norm_num
  exact h.pow n

theorem five_dvd_iff_last_digit_zero_or_five (n : ℕ) : 5 ∣ n ↔ n % 10 = 0 ∨ n % 10 = 5 := by
  omega

theorem gcd_self_add_two_dvd_two (n : ℕ) : Nat.gcd n (n + 2) ∣ 2 := by
  exact (Nat.dvd_add_right (Nat.gcd_dvd_left n (n+2))).mp (Nat.gcd_dvd_right n (n+2))

theorem gcd_sq_add_one_succ_dvd_two (n : ℕ) : Nat.gcd (n ^ 2 + 1) (n + 1) ∣ 2 := by
  have h1 : Nat.gcd (n ^ 2 + 1) (n + 1) ∣ n ^ 2 + 1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (n ^ 2 + 1) (n + 1) ∣ n + 1 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (n ^ 2 + 1) (n + 1) ∣ (n + 1) * (n + 1) := Dvd.dvd.mul_right h2 _
  have e : (n + 1) * (n + 1) = (n ^ 2 + 1) + 2 * n := by ring
  rw [e] at h3
  have h4 : Nat.gcd (n ^ 2 + 1) (n + 1) ∣ 2 * n := (Nat.dvd_add_right h1).mp h3
  have h5 : Nat.gcd (n ^ 2 + 1) (n + 1) ∣ 2 * (n + 1) := Dvd.dvd.mul_left h2 2
  have e2 : 2 * (n + 1) = 2 * n + 2 := by ring
  rw [e2] at h5
  exact (Nat.dvd_add_right h4).mp h5

theorem coprime_two_mul_add_one_nine_mul_add_four (n : ℕ) : Nat.Coprime (2 * n + 1) (9 * n + 4) := by
  have h : Nat.gcd (2 * n + 1) (9 * n + 4) ∣ 1 := by
    have h1 : Nat.gcd (2 * n + 1) (9 * n + 4) ∣ 9 * (2 * n + 1) :=
      Dvd.dvd.mul_left (Nat.gcd_dvd_left _ _) 9
    have h2 : Nat.gcd (2 * n + 1) (9 * n + 4) ∣ 2 * (9 * n + 4) :=
      Dvd.dvd.mul_left (Nat.gcd_dvd_right _ _) 2
    have e : 9 * (2 * n + 1) = 2 * (9 * n + 4) + 1 := by ring
    rw [e] at h1
    exact (Nat.dvd_add_right h2).mp h1
  exact Nat.dvd_one.mp h

theorem coprime_self_sq_add_one (n : ℕ) : Nat.Coprime n (n ^ 2 + 1) := by
  have h1 : Nat.gcd n (n^2+1) ∣ n := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd n (n^2+1) ∣ n^2+1 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd n (n^2+1) ∣ n^2 := Dvd.dvd.pow h1 (by norm_num)
  have h4 : Nat.gcd n (n^2+1) ∣ 1 := (Nat.dvd_add_right h3).mp h2
  exact Nat.dvd_one.mp h4

theorem coprime_factorial_add_one_of_le (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) : Nat.Coprime (Nat.factorial n + 1) k := by
  have h : k ∣ Nat.factorial n := Nat.dvd_factorial hk hkn
  have h1 : Nat.gcd (Nat.factorial n + 1) k ∣ Nat.factorial n + 1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (Nat.factorial n + 1) k ∣ Nat.factorial n :=
    dvd_trans (Nat.gcd_dvd_right _ _) h
  have h3 : Nat.gcd (Nat.factorial n + 1) k ∣ 1 := (Nat.dvd_add_right h2).mp h1
  exact Nat.dvd_one.mp h3

theorem int_gcd_add_mul_self_right (a b k : ℤ) : Int.gcd a (b + k * a) = Int.gcd a b := by
  first
    | exact Int.gcd_add_mul_right_right a b k
    | simp [Int.gcd_add_mul_right_right]
    | (apply Nat.dvd_antisymm
       · have h1 : (Int.gcd a (b + k * a) : ℤ) ∣ a := Int.gcd_dvd_left
         have h2 : (Int.gcd a (b + k * a) : ℤ) ∣ b + k * a := Int.gcd_dvd_right
         have h3 : (Int.gcd a (b + k * a) : ℤ) ∣ b := by
           have := dvd_sub h2 (dvd_mul_of_dvd_right h1 k)
           simpa using this
         exact Int.natCast_dvd_natCast.mp (Int.dvd_gcd h1 h3)
       · have h1 : (Int.gcd a b : ℤ) ∣ a := Int.gcd_dvd_left
         have h2 : (Int.gcd a b : ℤ) ∣ b := Int.gcd_dvd_right
         exact Int.natCast_dvd_natCast.mp (Int.dvd_gcd h1 (dvd_add h2 (dvd_mul_of_dvd_right h1 k))))

theorem int_gcd_add_mul_eq_one_of_gcd_eq_one (a b : ℤ) (h : Int.gcd a b = 1) : Int.gcd (a + b) (a * b) = 1 := by
  have hc : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr h
  obtain ⟨u, v, huv⟩ := hc
  have h1 : IsCoprime (a+b) a := ⟨v, u-v, by linear_combination huv⟩
  have h2 : IsCoprime (a+b) b := ⟨u, v-u, by linear_combination huv⟩
  exact Int.isCoprime_iff_gcd_eq_one.mp (h1.mul_right h2)

theorem int_linear_diophantine_solvable_iff (a b c : ℤ) : (∃ x y : ℤ, a * x + b * y = c) ↔ (Int.gcd a b : ℤ) ∣ c := by
  constructor
  · rintro ⟨x, y, h⟩
    have h1 : (Int.gcd a b : ℤ) ∣ a := by exact Int.gcd_dvd_left ..
    have h2 : (Int.gcd a b : ℤ) ∣ b := by exact Int.gcd_dvd_right ..
    rw [← h]
    exact dvd_add (dvd_mul_of_dvd_left h1 x) (dvd_mul_of_dvd_left h2 y)
  · rintro ⟨k, hk⟩
    refine ⟨Int.gcdA a b * k, Int.gcdB a b * k, ?_⟩
    have := Int.gcd_eq_gcd_ab a b
    rw [hk, this]
    ring

theorem linear_congruence_solvable_of_gcd_dvd (a b : ℤ) (n : ℕ) (h : (Int.gcd a (n : ℤ) : ℤ) ∣ b) : ∃ x : ℤ, Int.ModEq (n : ℤ) (a * x) b := by
  obtain ⟨k, hk⟩ := h
  refine ⟨Int.gcdA a n * k, ?_⟩
  rw [Int.modEq_iff_dvd]
  refine ⟨Int.gcdB a n * k, ?_⟩
  have h2 := Int.gcd_eq_gcd_ab a (n : ℤ)
  linear_combination hk + k * h2

theorem int_modeq_lcm_of_modeq_both (a b : ℤ) (m n : ℕ) (h1 : Int.ModEq (m : ℤ) a b) (h2 : Int.ModEq (n : ℤ) a b) : Int.ModEq ((Nat.lcm m n : ℕ) : ℤ) a b := by
  have h1' : m ∣ (b - a).natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr (Int.modEq_iff_dvd.mp h1)
    simpa using this
  have h2' : n ∣ (b - a).natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr (Int.modEq_iff_dvd.mp h2)
    simpa using this
  rw [Int.modEq_iff_dvd]
  apply Int.natAbs_dvd_natAbs.mp
  simpa using Nat.lcm_dvd h1' h2'

theorem chinese_remainder_three_five_seven : ∃ x : ℕ, Nat.ModEq 3 x 2 ∧ Nat.ModEq 5 x 3 ∧ Nat.ModEq 7 x 2 := by
  refine ⟨23, ?_, ?_, ?_⟩ <;> decide

theorem exists_three_five_representation (n : ℕ) (h : 8 ≤ n) : ∃ a b : ℕ, n = 3 * a + 5 * b := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h8 : n < 11
    · interval_cases n
      · exact ⟨1, 1, by norm_num⟩
      · exact ⟨3, 0, by norm_num⟩
      · exact ⟨0, 2, by norm_num⟩
    · obtain ⟨a, b, hab⟩ := ih (n - 3) (by omega) (by omega)
      exact ⟨a + 1, b, by omega⟩

theorem card_divisors_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : (Nat.divisors (p * q)).card = 4 := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 h
  have hm := (ArithmeticFunction.isMultiplicative_sigma (k := 0)).map_mul_of_coprime hcop
  rw [ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply] at hm
  rw [hm, Nat.Prime.divisors hp, Nat.Prime.divisors hq,
    Finset.card_pair hp.one_lt.ne, Finset.card_pair hq.one_lt.ne]
  norm_num

theorem card_divisors_prime_pow (p k : ℕ) (hp : Nat.Prime p) : (Nat.divisors (p ^ k)).card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

theorem sum_divisors_prime (p : ℕ) (hp : Nat.Prime p) : ∑ d ∈ Nat.divisors p, d = p + 1 := by
  rw [Nat.Prime.divisors hp, Finset.sum_pair hp.one_lt.ne]
  exact add_comm _ _

theorem divisors_prime_sq (p : ℕ) (hp : Nat.Prime p) : Nat.divisors (p ^ 2) = {1, p, p ^ 2} := by
  ext d
  rw [Nat.mem_divisors]
  constructor
  · rintro ⟨h, _⟩
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).1 h
    interval_cases i <;> simp
  · intro h
    refine ⟨?_, pow_ne_zero 2 hp.ne_zero⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · rw [h]; exact one_dvd _
    · rw [h]; exact dvd_pow_self p two_ne_zero
    · rw [h]

theorem card_divisors_thirty_six : (Nat.divisors 36).card = 9 := by
  first
    | rfl
    | decide
    | simp [Nat.divisors]

theorem sum_proper_divisors_twenty_eight : ∑ d ∈ Nat.properDivisors 28, d = 28 := by
  first
  | decide
  | rfl
  | (simp [Nat.properDivisors, Finset.sum_filter, Finset.sum_range_succ, Finset.sum_Ico_eq_sum_range])

theorem totient_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Nat.totient (p * q) = (p - 1) * (q - 1) := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr h), Nat.totient_prime hp, Nat.totient_prime hq]

theorem totient_two_mul_of_odd (n : ℕ) (h : Odd n) : Nat.totient (2 * n) = Nat.totient n := by
  have hc : Nat.Coprime 2 n := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro hd
    obtain ⟨k, hk⟩ := h
    omega
  rw [Nat.totient_mul hc, Nat.totient_two, one_mul]

theorem prime_dvd_prime_pow_imp_eq (p q k : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ∣ q ^ k) : p = q := by
  have h1 : p ∣ q := hp.dvd_of_dvd_pow h
  exact (Nat.prime_dvd_prime_iff_eq hp hq).mp h1

theorem prime_mul_dvd_of_distinct_primes_dvd (p q n : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n) : p * q ∣ n := by
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hq).mpr hpq) hpn hqn

theorem prime_add_prime_odd_imp_two (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : Odd (p + q)) : p = 2 ∨ q = 2 := by
  rcases hp.eq_two_or_odd' with h1 | h1
  · left; exact h1
  · rcases hq.eq_two_or_odd' with h2 | h2
    · right; exact h2
    · exfalso
      have he : Even (p + q) := Odd.add_odd h1 h2
      exact (Nat.not_even_iff_odd.mpr h) he

theorem prime_triple_p_add_two_add_four_eq_three (p : ℕ) (h1 : Nat.Prime p) (h2 : Nat.Prime (p + 2)) (h3 : Nat.Prime (p + 4)) : p = 3 := by
  have h : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h with h | h | h
  · have h3' : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h1).mp h3'
    omega
  · have h3' : 3 ∣ p + 2 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h2).mp h3'
    have hp : p = 1 := by omega
    rw [hp] at h1
    exact absurd h1 Nat.not_prime_one
  · have h3' : 3 ∣ p + 4 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h3).mp h3'
    omega

theorem not_prime_pow_four_add_four (n : ℕ) (h : 2 ≤ n) : ¬ Nat.Prime (n ^ 4 + 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have key : (m + 2) ^ 4 + 4 = ((m + 2) ^ 2 + 2 * (m + 2) + 2) * (m ^ 2 + 2 * m + 2) := by
    ring
  rw [key]
  intro hp
  rcases (Nat.prime_mul_iff).1 hp with ⟨_, h⟩ | ⟨_, h⟩
  · nlinarith [sq_nonneg m]
  · nlinarith [sq_nonneg m]

theorem prime_sq_sub_sq_imp_succ (a b : ℕ) (h : b < a) (hp : Nat.Prime (a ^ 2 - b ^ 2)) : a = b + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = b + k + 1 := ⟨a - b - 1, by omega⟩
  have e : (b + k + 1) ^ 2 - b ^ 2 = (k + 1) * (2 * b + k + 1) := by
    have h2 : (b + k + 1) ^ 2 = b ^ 2 + (k + 1) * (2 * b + k + 1) := by ring
    rw [h2]
    exact Nat.add_sub_cancel_left _ _
  rw [e] at hp
  rcases Nat.prime_mul_iff.mp hp with ⟨_, h1⟩ | ⟨_, h1⟩
  · omega
  · omega

theorem prime_dvd_sq_sub_sq_int (p : ℕ) (a b : ℤ) (hp : Nat.Prime p) (h : (p : ℤ) ∣ a ^ 2 - b ^ 2) : (p : ℤ) ∣ a - b ∨ (p : ℤ) ∣ a + b := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h2 : (p : ℤ) ∣ (a - b) * (a + b) := by
    have : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
    rw [this]; exact h
  exact hp'.dvd_or_dvd h2

theorem exists_prime_gt_le_factorial_add_one (n : ℕ) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ Nat.factorial n + 1 := by
  have hne : n.factorial + 1 ≠ 1 := by
    have := Nat.factorial_pos n
    omega
  have hp : Nat.Prime (Nat.minFac (n.factorial + 1)) := Nat.minFac_prime hne
  refine ⟨Nat.minFac (n.factorial + 1), hp, ?_, ?_⟩
  · by_contra hlt
    push_neg at hlt
    have h1 : Nat.minFac (n.factorial + 1) ∣ n.factorial :=
      Nat.dvd_factorial hp.pos hlt
    have h2 : Nat.minFac (n.factorial + 1) ∣ n.factorial + 1 := Nat.minFac_dvd _
    have h3 : Nat.minFac (n.factorial + 1) ∣ 1 := (Nat.dvd_add_right h1).mp h2
    exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
  · exact Nat.le_of_dvd (Nat.succ_pos _) (Nat.minFac_dvd _)

theorem pseudoprime_341_base_two : Nat.ModEq 341 (2 ^ 340) 1 ∧ ¬ Nat.Prime 341 := by
  constructor
  · show 2 ^ 340 % 341 = 1 % 341
    have h : (2:ℕ) ^ 340 = (2 ^ 10) ^ 34 := by
      rw [← pow_mul]
    rw [h, Nat.pow_mod]
    norm_num
  · norm_num

theorem mersenne_eleven_composite_and_fermat_factor : ¬ Nat.Prime (2 ^ 11 - 1) ∧ 641 ∣ 2 ^ 32 + 1 := by
  constructor
  · intro h
    have := Nat.Prime.eq_one_or_self_of_dvd h 23 (by norm_num)
    norm_num at this
  · norm_num

theorem three_dvd_cube_add_two_mul (n : ℕ) : 3 ∣ n ^ 3 + 2 * n := by
  apply Nat.dvd_of_mod_eq_zero
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;>
    simp [Nat.add_mod, Nat.pow_mod, Nat.mul_mod, h]

theorem five_dvd_fifth_power_sub_self (n : ℤ) : 5 ∣ n ^ 5 - n := by
  have h : ∀ x : ZMod 5, x ^ 5 - x = 0 := by decide
  have h2 : ((n ^ 5 - n : ℤ) : ZMod 5) = 0 := by
    push_cast
    exact h _
  have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 5 - n) 5).mp h2
  exact_mod_cast h3

theorem eight_dvd_odd_sq_sub_one (n : ℤ) (h : Odd n) : 8 ∣ n ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := h
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · exact ⟨2*m^2 + m, by ring⟩
  · exact ⟨2*m^2 + 3*m + 1, by ring⟩

theorem sq_mod_five_cases (n : ℤ) : n ^ 2 % 5 = 0 ∨ n ^ 2 % 5 = 1 ∨ n ^ 2 % 5 = 4 := by
  have h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  have h2 : n ^ 2 % 5 = ((n % 5) * (n % 5)) % 5 := by
    rw [pow_two, Int.mul_emod]
  rcases h with h | h | h | h | h <;> rw [h2, h] <;> norm_num

theorem twelve_dvd_fourth_power_sub_sq (n : ℤ) : 12 ∣ n ^ 4 - n ^ 2 := by
  have h : ∀ x : ZMod 12, x ^ 4 - x ^ 2 = 0 := by decide
  have h2 : ((n ^ 4 - n ^ 2 : ℤ) : ZMod 12) = 0 := by
    push_cast
    exact h _
  have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 4 - n ^ 2) 12).mp h2
  exact_mod_cast h3

theorem coprime_sq_add_self_add_one_succ (n : ℕ) : Nat.Coprime (n ^ 2 + n + 1) (n + 1) := by
  have h1 : Nat.gcd (n^2+n+1) (n+1) ∣ n+1 := Nat.gcd_dvd_right _ _
  have h2 : Nat.gcd (n^2+n+1) (n+1) ∣ n^2+n+1 := Nat.gcd_dvd_left _ _
  have h3 : n^2+n+1 = (n+1)*n + 1 := by ring
  have h2' : Nat.gcd (n^2+n+1) (n+1) ∣ (n+1)*n + 1 := by
    rw [← h3]
    exact h2
  have h4 : Nat.gcd (n^2+n+1) (n+1) ∣ 1 :=
    (Nat.dvd_add_right (Dvd.dvd.mul_right h1 n)).mp h2'
  show Nat.gcd _ _ = 1
  exact Nat.dvd_one.mp h4

theorem int_gcd_sub_self_left (a b : ℤ) : Int.gcd (a - b) b = Int.gcd a b := by
  have h1 : Int.gcd (a-b) b ∣ Int.gcd a b := by
    apply Int.dvd_gcd
    · have h2 : (Int.gcd (a-b) b : ℤ) ∣ a - b := Int.gcd_dvd_left ..
      have h3 : (Int.gcd (a-b) b : ℤ) ∣ b := Int.gcd_dvd_right ..
      have := dvd_add h2 h3
      rwa [sub_add_cancel] at this
    · exact Int.gcd_dvd_right ..
  have h2 : Int.gcd a b ∣ Int.gcd (a-b) b := by
    apply Int.dvd_gcd
    · have h2 : (Int.gcd a b : ℤ) ∣ a := Int.gcd_dvd_left ..
      have h3 : (Int.gcd a b : ℤ) ∣ b := Int.gcd_dvd_right ..
      exact dvd_sub h2 h3
    · exact Int.gcd_dvd_right ..
  exact Nat.dvd_antisymm h1 h2

theorem int_gcd_add_sub_dvd_two (a b : ℤ) (h : Int.gcd a b = 1) : Int.gcd (a + b) (a - b) ∣ 2 := by
  have h1 : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ a + b := Int.gcd_dvd_left ..
  have h2 : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ a - b := Int.gcd_dvd_right ..
  have h3 : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ 2 * a := by
    have e : (2:ℤ) * a = (a + b) + (a - b) := by ring
    rw [e]
    exact dvd_add h1 h2
  have h4 : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ 2 * b := by
    have e : (2:ℤ) * b = (a + b) - (a - b) := by ring
    rw [e]
    exact dvd_sub h1 h2
  have hb := Int.gcd_eq_gcd_ab a b
  rw [h] at hb
  push_cast at hb
  have e2 : (2:ℤ) = (2 * a) * Int.gcdA a b + (2 * b) * Int.gcdB a b := by
    linear_combination 2 * hb
  have key : ((Int.gcd (a+b) (a-b) : ℕ) : ℤ) ∣ (2 * a) * Int.gcdA a b + (2 * b) * Int.gcdB a b :=
    dvd_add (dvd_mul_of_dvd_left h3 _) (dvd_mul_of_dvd_left h4 _)
  rw [← e2] at key
  exact_mod_cast key

theorem nat_lcm_pow_pow (a b n : ℕ) : Nat.lcm (a ^ n) (b ^ n) = (Nat.lcm a b) ^ n := by
  obtain ⟨a', b', hc, ha, hb⟩ := Nat.exists_coprime a b
  generalize Nat.gcd a b = g at ha hb
  subst ha
  subst hb
  rw [mul_pow, mul_pow, Nat.lcm_mul_right, Nat.lcm_mul_right, (Nat.Coprime.pow n n hc).lcm_eq_mul, hc.lcm_eq_mul, mul_pow, mul_pow]

theorem prime_sq_add_two_forces_three (p : ℕ) (hp : Nat.Prime p) (h : Nat.Prime (p ^ 2 + 2)) : p = 3 := by
  by_contra hne
  have h3 : ¬ 3 ∣ p := by
    intro hd
    have : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
    exact hne this
  have hdiv : 3 ∣ p^2+2 := by
    have : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases this with h1 | h1
    · apply Nat.dvd_of_mod_eq_zero
      norm_num [Nat.add_mod, Nat.pow_mod, h1]
    · apply Nat.dvd_of_mod_eq_zero
      norm_num [Nat.add_mod, Nat.pow_mod, h1]
  have h4 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h).mp hdiv
  have hp2 := hp.two_le
  nlinarith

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
  refine ⟨(n : ZMod p), ?_⟩
  have h2 : ((n ^ 2 + 1 : ℕ) : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p _).mpr h
  push_cast at h2
  linear_combination (-1 : ZMod p) * h2

theorem four_dvd_iff_four_dvd_mod_hundred (n : ℕ) : 4 ∣ n ↔ 4 ∣ n % 100 := by
  omega

theorem not_exists_six_mul_add_nine_mul_eq_one : ¬ ∃ x y : ℤ, 6 * x + 9 * y = 1 := by
  rintro ⟨x, y, h⟩
  omega

theorem exists_twelve_eighteen_combination_eq_six : ∃ x y : ℤ, 12 * x + 18 * y = 6 := by
  exact ⟨-1, 1, by norm_num⟩

theorem sq_sub_sq_ne_four_mul_add_two (x y k : ℤ) : x ^ 2 - y ^ 2 ≠ 4 * k + 2 := by
  intro h
  have hx' : x = 2*(x/2) + x%2 := by omega
  have hy' : y = 2*(y/2) + y%2 := by omega
  generalize x/2 = a at hx'
  generalize y/2 = b at hy'
  rcases Int.emod_two_eq_zero_or_one x with hx | hx <;>
  rcases Int.emod_two_eq_zero_or_one y with hy | hy
  · rw [hx] at hx'
    rw [hy] at hy'
    have e1 : x^2 = 4*(a^2) := by rw [hx']; ring
    have e2 : y^2 = 4*(b^2) := by rw [hy']; ring
    omega
  · rw [hx] at hx'
    rw [hy] at hy'
    have e1 : x^2 = 4*(a^2) := by rw [hx']; ring
    have e2 : y^2 = 4*(b^2) + 4*b + 1 := by rw [hy']; ring
    omega
  · rw [hx] at hx'
    rw [hy] at hy'
    have e1 : x^2 = 4*(a^2) + 4*a + 1 := by rw [hx']; ring
    have e2 : y^2 = 4*(b^2) := by rw [hy']; ring
    omega
  · rw [hx] at hx'
    rw [hy] at hy'
    have e1 : x^2 = 4*(a^2) + 4*a + 1 := by rw [hx']; ring
    have e2 : y^2 = 4*(b^2) + 4*b + 1 := by rw [hy']; ring
    omega

theorem cube_add_cube_ne_nine_mul_add_four (x y k : ℤ) : x ^ 3 + y ^ 3 ≠ 9 * k + 4 := by
  intro h
  have cube : ∀ x : ℤ, x ^ 3 % 9 = 0 ∨ x ^ 3 % 9 = 1 ∨ x ^ 3 % 9 = 8 := by
    intro x
    have h : x % 9 = 0 ∨ x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 3 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨ x % 9 = 6 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
    rcases h with h | h | h | h | h | h | h | h | h <;>
      simp [pow_succ, Int.mul_emod, h]
  have hx := cube x
  have hy := cube y
  generalize x ^ 3 = a at hx h
  generalize y ^ 3 = b at hy h
  omega

theorem seven_dvd_both_of_seven_dvd_sum_two_squares (x y : ℤ) (h : (7 : ℤ) ∣ x ^ 2 + y ^ 2) : (7 : ℤ) ∣ x ∧ (7 : ℤ) ∣ y := by
  have key : ∀ a b : ZMod 7, a^2 + b^2 = 0 → a = 0 ∧ b = 0 := by decide
  have h1 : (((x^2 + y^2 : ℤ)) : ZMod 7) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast h
  push_cast at h1
  obtain ⟨hx, hy⟩ := key _ _ h1
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx hy
  exact ⟨by exact_mod_cast hx, by exact_mod_cast hy⟩

theorem sq_mod_three_eq_one_of_not_dvd (n : ℤ) (h : ¬ (3 : ℤ) ∣ n) : n ^ 2 % 3 = 1 := by
  have h0 : n % 3 ≠ 0 := fun h0 => h (Int.dvd_of_emod_eq_zero h0)
  have h12 : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h12 with h1 | h1
  · simp [pow_two, Int.mul_emod, h1]
  · simp [pow_two, Int.mul_emod, h1]

theorem odd_sq_mod_sixteen (n : ℤ) (h : Odd n) : n ^ 2 % 16 = 1 ∨ n ^ 2 % 16 = 9 := by
  have h2 : n % 2 = 1 := Int.odd_iff.mp h
  have h1 : n % 16 = 0 ∨ n % 16 = 1 ∨ n % 16 = 2 ∨ n % 16 = 3 ∨ n % 16 = 4 ∨ n % 16 = 5 ∨ n % 16 = 6 ∨ n % 16 = 7 ∨ n % 16 = 8 ∨ n % 16 = 9 ∨ n % 16 = 10 ∨ n % 16 = 11 ∨ n % 16 = 12 ∨ n % 16 = 13 ∨ n % 16 = 14 ∨ n % 16 = 15 := by omega
  rcases h1 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals first
    | (exfalso; omega)
    | (simp [pow_two, Int.mul_emod, h])

theorem odd_fourth_power_mod_sixteen (n : ℤ) (h : Odd n) : n ^ 4 % 16 = 1 := by
  have h2 : n % 2 = 1 := Int.odd_iff.mp h
  have hm : (n % 16) ^ 4 % 16 = n ^ 4 % 16 := ((Int.mod_modEq n 16).pow 4)
  rw [← hm]
  have h16 : n % 16 = 1 ∨ n % 16 = 3 ∨ n % 16 = 5 ∨ n % 16 = 7 ∨ n % 16 = 9 ∨ n % 16 = 11 ∨ n % 16 = 13 ∨ n % 16 = 15 := by
    omega
  rcases h16 with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num

theorem twenty_four_dvd_sq_sub_one_of_coprime_six (n : ℤ) (h2 : ¬ (2 : ℤ) ∣ n) (h3 : ¬ (3 : ℤ) ∣ n) : (24 : ℤ) ∣ n ^ 2 - 1 := by
  have h2' : n % 2 ≠ 0 := by omega
  have h3' : n % 3 ≠ 0 := by omega
  have h : n % 24 = 0 ∨ n % 24 = 1 ∨ n % 24 = 2 ∨ n % 24 = 3 ∨ n % 24 = 4 ∨ n % 24 = 5 ∨ n % 24 = 6 ∨ n % 24 = 7 ∨ n % 24 = 8 ∨ n % 24 = 9 ∨ n % 24 = 10 ∨ n % 24 = 11 ∨ n % 24 = 12 ∨ n % 24 = 13 ∨ n % 24 = 14 ∨ n % 24 = 15 ∨ n % 24 = 16 ∨ n % 24 = 17 ∨ n % 24 = 18 ∨ n % 24 = 19 ∨ n % 24 = 20 ∨ n % 24 = 21 ∨ n % 24 = 22 ∨ n % 24 = 23 := by omega
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
  first
  | omega
  | (apply Int.dvd_of_emod_eq_zero
     rw [Int.sub_emod, pow_two, Int.mul_emod, h]
     norm_num)

theorem add_pow_prime_int_modeq (p : ℕ) (a b : ℤ) (hp : Nat.Prime p) : Int.ModEq (p : ℤ) ((a + b) ^ p) (a ^ p + b ^ p) := by
  have := Fact.mk hp
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  exact add_pow_char (a : ZMod p) (b : ZMod p) p

theorem not_prime_factorial_add_of_two_le_le (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) : ¬ Nat.Prime (Nat.factorial n + k) := by
  intro hp
  have h1 : k ∣ Nat.factorial n := Nat.dvd_factorial (by omega) hkn
  have h2 : k ∣ Nat.factorial n + k := dvd_add h1 (dvd_refl k)
  rcases hp.eq_one_or_self_of_dvd k h2 with h | h
  · omega
  · have := Nat.factorial_pos n
    omega

theorem dvd_sum_range_of_odd (n : ℕ) (h : Odd n) : n ∣ ∑ i ∈ Finset.range n, i := by
  obtain ⟨k, rfl⟩ := h
  have h1 := Finset.sum_range_id_mul_two (2*k+1)
  have e : 2*k+1-1 = 2*k := by omega
  rw [e] at h1
  have h2 : (∑ i ∈ Finset.range (2*k+1), i) = (2*k+1)*k := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by norm_num)
    rw [h1]; ring
  rw [h2]
  exact Dvd.intro k rfl

theorem int_modeq_inverse_unique (a x y n : ℤ) (hx : Int.ModEq n (a * x) 1) (hy : Int.ModEq n (a * y) 1) : Int.ModEq n x y := by
  have h1 : x * (a*y) ≡ x * 1 [ZMOD n] := hy.mul_left x
  have h2 : (a*x)*y ≡ 1*y [ZMOD n] := hx.mul_right y
  calc x = x*1 := by ring
    _ ≡ x*(a*y) [ZMOD n] := h1.symm
    _ = (a*x)*y := by ring
    _ ≡ 1*y [ZMOD n] := h2
    _ = y := by ring

theorem not_seven_dvd_two_pow_add_one (n : ℕ) : ¬ 7 ∣ 2 ^ n + 1 := by
  have h : ∀ n : ℕ, 2 ^ n % 7 = 1 ∨ 2 ^ n % 7 = 2 ∨ 2 ^ n % 7 = 4 := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      omega
  intro hd
  have := h n
  omega

theorem seven_dvd_three_pow_odd_add_two_pow (n : ℕ) : 7 ∣ 3 ^ (2 * n + 1) + 2 ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : 3^(2*(n+1)+1) = 9 * 3^(2*n+1) := by ring
    have h2 : 2^(n+1+2) = 2 * 2^(n+2) := by ring
    rw [h1, h2]
    generalize 3^(2*n+1) = a at *
    generalize 2^(n+2) = b at *
    omega

theorem odd_sq_add_self_add_one (n : ℕ) : Odd (n ^ 2 + n + 1) := by
  have h : Even (n * (n + 1)) := Nat.even_mul_succ_self n
  have h2 : n ^ 2 + n = n * (n + 1) := by ring
  rw [h2]
  exact h.add_one

theorem not_prime_forty_sq_add_forty_add_forty_one : ¬ Nat.Prime (40 ^ 2 + 40 + 41) := by
  norm_num

theorem prime_seven_nine_one_nine : Nat.Prime 7919 := by
  norm_num

theorem sum_divisors_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : ∑ d ∈ Nat.divisors (p * q), d = (p + 1) * (q + 1) := by
  have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 h
  have h1 := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc
  simp only [ArithmeticFunction.sigma_one_apply] at h1
  rw [h1, Nat.Prime.sum_divisors hp, Nat.Prime.sum_divisors hq] <;> ring

theorem primeFactors_mul_of_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) : Nat.primeFactors (p * q) = {p, q} := by
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
  first | rfl | simp [Finset.insert_eq] | simp

theorem card_primeFactors_prime_pow (p k : ℕ) (hp : Nat.Prime p) (hk : k ≠ 0) : (Nat.primeFactors (p ^ k)).card = 1 := by
  first
    | rw [Nat.primeFactors_prime_pow hk hp]; simp
    | rw [Nat.primeFactors_pow _ hk, hp.primeFactors]; simp

theorem totient_two_pow_succ (k : ℕ) : Nat.totient (2 ^ (k + 1)) = 2 ^ k := by
  rw [Nat.totient_prime_pow_succ Nat.prime_two]
  simp

theorem totient_sq_eq_mul_totient (n : ℕ) (hn : 0 < n) : Nat.totient (n ^ 2) = n * Nat.totient n := by
  have h := Nat.totient_gcd_mul_totient_mul n n
  rw [Nat.gcd_self] at h
  have hp : 0 < Nat.totient n := by
    first
      | exact Nat.totient_pos.mpr hn
      | exact Nat.totient_pos hn
  rw [pow_two]
  apply Nat.eq_of_mul_eq_mul_left hp
  calc Nat.totient n * Nat.totient (n * n) = Nat.totient n * Nat.totient n * n := h
    _ = Nat.totient n * (n * Nat.totient n) := by ring

theorem totient_thirty : Nat.totient 30 = 8 := by
  first
  | decide
  | rfl
  | (have h : (30:ℕ) = 2 * 3 * 5 := by norm_num
     rw [h, Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
       Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num),
       Nat.totient_prime (by norm_num)])

theorem sq_ne_two_mul_sq_nat (a b : ℕ) (hb : 0 < b) : a ^ 2 ≠ 2 * b ^ 2 := by
  have key : ∀ b : ℕ, ∀ a : ℕ, 0 < b → a ^ 2 ≠ 2 * b ^ 2 := by
    intro b
    induction b using Nat.strong_induction_on with
    | _ b ih =>
      intro a hb h
      have ha : 2 ∣ a := by
        have : 2 ∣ a ^ 2 := ⟨b ^ 2, h⟩
        exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two this
      obtain ⟨c, rfl⟩ := ha
      have h2 : b ^ 2 = 2 * c ^ 2 := by nlinarith
      have hc : 0 < c := by
        by_contra h0
        have hc0 : c = 0 := by omega
        subst hc0
        simp at h2
        omega
      have hlt : c < b := by
        by_contra hle
        push_neg at hle
        have : b ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hle 2
        nlinarith [pow_pos hc 2]
      exact ih c hlt b hc h2
  exact key b a hb

theorem squarefree_mul_distinct_primes (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : Squarefree (p * q) := by
  have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr h
  first
    | exact Nat.squarefree_mul_iff.mpr ⟨hc, hp.squarefree, hq.squarefree⟩
    | exact (Nat.squarefree_mul hc).mpr ⟨hp.squarefree, hq.squarefree⟩

theorem coprime_sq_add_sq_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a ^ 2 + b ^ 2) (a * b) := by
  have hc : Nat.Coprime (a^2) (b^2) := Nat.Coprime.pow 2 2 h
  have h1 : Nat.Coprime (a^2+b^2) a := by
    have d1 : Nat.gcd (a^2+b^2) a ∣ a^2 :=
      Dvd.dvd.pow (Nat.gcd_dvd_right _ _) (by norm_num)
    have d2 : Nat.gcd (a^2+b^2) a ∣ a^2+b^2 := Nat.gcd_dvd_left _ _
    have d3 : Nat.gcd (a^2+b^2) a ∣ b^2 := (Nat.dvd_add_right d1).mp d2
    have := Nat.dvd_gcd d1 d3
    rw [hc.gcd_eq_one] at this
    exact Nat.dvd_one.mp this
  have h2 : Nat.Coprime (a^2+b^2) b := by
    have d1 : Nat.gcd (a^2+b^2) b ∣ b^2 :=
      Dvd.dvd.pow (Nat.gcd_dvd_right _ _) (by norm_num)
    have d2 : Nat.gcd (a^2+b^2) b ∣ a^2+b^2 := Nat.gcd_dvd_left _ _
    have d3 : Nat.gcd (a^2+b^2) b ∣ a^2 := (Nat.dvd_add_left d1).mp d2
    have := Nat.dvd_gcd d3 d1
    rw [hc.gcd_eq_one] at this
    exact Nat.dvd_one.mp this
  exact Nat.Coprime.mul_right h1 h2

theorem prime_dvd_factorial_pred_add_one (p : ℕ) (hp : Nat.Prime p) : p ∣ Nat.factorial (p - 1) + 1 := by
  haveI := Fact.mk hp
  have h := ZMod.wilsons_lemma (p := p)
  have h2 : (((Nat.factorial (p - 1) + 1 : ℕ)) : ZMod p) = 0 := by
    push_cast
    rw [h]
    ring
  exact (ZMod.natCast_eq_zero_iff _ _).mp h2

theorem prime_dvd_two_pow_sub_two (p : ℕ) (hp : Nat.Prime p) : p ∣ 2 ^ p - 2 := by
  haveI := Fact.mk hp
  have h2 : 2 ≤ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp.pos
  have h : (2 : ZMod p) ^ p = 2 := ZMod.pow_card (2 : ZMod p)
  have this : ((2 ^ p - 2 : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_sub h2]
    push_cast
    rw [h]
    ring
  first
    | exact (ZMod.natCast_eq_zero_iff _ _).mp this
    | exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp this
    | exact (ZMod.natCast_self_eq_zero).mp this

theorem odd_prime_dvd_two_pow_pred_sub_one (p : ℕ) (hp : Nat.Prime p) (h2 : p ≠ 2) : p ∣ 2 ^ (p - 1) - 1 := by
  haveI := Fact.mk hp
  have h0 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2:ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  have h1 := ZMod.pow_card_sub_one_eq_one h0
  rw [← ZMod.natCast_eq_zero_iff]
  have hle : 1 ≤ 2 ^ (p-1) := Nat.one_le_two_pow
  rw [Nat.cast_sub hle]
  push_cast
  rw [h1]; simp

theorem nat_modeq_pow_self_of_prime (p a : ℕ) (hp : Nat.Prime p) : Nat.ModEq p (a ^ p) a := by
  haveI := Fact.mk hp
  first
    | exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [Nat.cast_pow]; exact ZMod.pow_card _)
    | exact (ZMod.eq_iff_modEq_nat _).mp (by rw [Nat.cast_pow]; exact ZMod.pow_card _)

theorem exists_four_seven_representation (n : ℕ) (h : 18 ≤ n) : ∃ a b : ℕ, n = 4 * a + 7 * b := by
  have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h4 with h0 | h1 | h2 | h3
  · exact ⟨n / 4, 0, by omega⟩
  · exact ⟨(n - 21) / 4, 3, by omega⟩
  · exact ⟨(n - 14) / 4, 2, by omega⟩
  · exact ⟨(n - 7) / 4, 1, by omega⟩

theorem prime_pow_sub_one_forces_base_two (a n : ℕ) (ha : 2 ≤ a) (hn : 2 ≤ n) (h : Nat.Prime (a ^ n - 1)) : a = 2 := by
  have key : ∀ m k : ℕ, m ∣ (m + 1) ^ k - 1 := by
    intro m k
    induction k with
    | zero => simp
    | succ k ih =>
      have hpos : 1 ≤ (m + 1) ^ k := Nat.one_le_pow _ _ (by omega)
      obtain ⟨c, hc⟩ := ih
      have hk : (m + 1) ^ k = m * c + 1 := by omega
      refine ⟨(m + 1) * c + 1, ?_⟩
      rw [pow_succ, hk]
      have : (m * c + 1) * (m + 1) = m * ((m + 1) * c + 1) + 1 := by ring
      rw [this]
      simp
  have hd : a - 1 ∣ a ^ n - 1 := by
    obtain ⟨m, hm⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
    subst hm
    simpa using key m n
  rcases h.eq_one_or_self_of_dvd _ hd with h1 | h1
  · omega
  · have h2 : a ^ 2 ≤ a ^ n := Nat.pow_le_pow_right (by omega) hn
    have h3 : 2 * a ≤ a * a := Nat.mul_le_mul_right a ha
    rw [pow_two] at h2
    omega

theorem three_dvd_two_pow_add_one_iff_odd (n : ℕ) : 3 ∣ 2 ^ n + 1 ↔ Odd n := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h : 4 ^ k % 3 = 1 := by
      rw [Nat.pow_mod]; norm_num
    have e : 2 ^ (2 * k) = 4 ^ k := by
      rw [pow_mul]; norm_num
    rw [e]
    generalize 4 ^ k = m at h ⊢
    constructor
    · intro hd
      exfalso
      omega
    · intro ho
      exfalso
      rcases ho with ⟨j, hj⟩
      omega
  · have h : 4 ^ k % 3 = 1 := by
      rw [Nat.pow_mod]; norm_num
    have e : 2 ^ (2 * k + 1) = 4 ^ k * 2 := by
      rw [pow_succ, pow_mul]; norm_num
    rw [e]
    generalize 4 ^ k = m at h ⊢
    constructor
    · intro _
      exact ⟨k, rfl⟩
    · intro _
      omega

theorem two_pow_modeq_one_mod_seven_iff_three_dvd (n : ℕ) : Nat.ModEq 7 (2 ^ n) 1 ↔ 3 ∣ n := by
  constructor
  · intro h
    by_contra hn
    have h8 : 2^(3*(n/3)) % 7 = 1 := by
      rw [pow_mul, Nat.pow_mod]
      norm_num
    have hr : n % 3 = 1 ∨ n % 3 = 2 := by omega
    have e : 2^n = 2^(3*(n/3)) * 2^(n%3) := by
      rw [← pow_add]
      congr 1
      omega
    have h' : 2^n % 7 = 1 % 7 := h
    rw [e, Nat.mul_mod, h8] at h'
    rcases hr with hr | hr <;> rw [hr] at h' <;> norm_num at h'
  · rintro ⟨k, rfl⟩
    show 2^(3*k) % 7 = 1 % 7
    rw [pow_mul, Nat.pow_mod]
    norm_num

theorem two_thousand_seven_hundred_thirty_dvd_pow_thirteen_sub_self (n : ℤ) : 2730 ∣ n ^ 13 - n := by
  have key : ∀ (p : ℕ) [NeZero p], (∀ x : ZMod p, x ^ 13 - x = 0) → (p : ℤ) ∣ n ^ 13 - n := by
    intro p _ h
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact h _
  have h2 : (2:ℤ) ∣ n ^ 13 - n := by exact_mod_cast key 2 (by decide)
  have h3 : (3:ℤ) ∣ n ^ 13 - n := by exact_mod_cast key 3 (by decide)
  have h5 : (5:ℤ) ∣ n ^ 13 - n := by exact_mod_cast key 5 (by decide)
  have h7 : (7:ℤ) ∣ n ^ 13 - n := by exact_mod_cast key 7 (by decide)
  have h13 : (13:ℤ) ∣ n ^ 13 - n := by exact_mod_cast key 13 (by decide)
  omega

theorem sq_mod_seven_cases (n : ℤ) : n ^ 2 % 7 = 0 ∨ n ^ 2 % 7 = 1 ∨ n ^ 2 % 7 = 2 ∨ n ^ 2 % 7 = 4 := by
  have h : n ^ 2 % 7 = (n % 7) * (n % 7) % 7 := by
    rw [pow_two, Int.mul_emod]
  have h2 : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by
    omega
  rw [h]
  rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 <;> rw [h2] <;> norm_num

theorem cube_mod_seven_cases (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  have h : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  have e : n ^ 3 = n * n * n := by ring
  rw [e]
  rcases h with h | h | h | h | h | h | h <;>
  · rw [Int.mul_emod, Int.mul_emod n n, h]
    norm_num

theorem sq_mod_ten_cases (n : ℤ) : n ^ 2 % 10 = 0 ∨ n ^ 2 % 10 = 1 ∨ n ^ 2 % 10 = 4 ∨ n ^ 2 % 10 = 5 ∨ n ^ 2 % 10 = 6 ∨ n ^ 2 % 10 = 9 := by
  have h : n % 10 = 0 ∨ n % 10 = 1 ∨ n % 10 = 2 ∨ n % 10 = 3 ∨ n % 10 = 4 ∨ n % 10 = 5 ∨ n % 10 = 6 ∨ n % 10 = 7 ∨ n % 10 = 8 ∨ n % 10 = 9 := by omega
  rw [pow_two, Int.mul_emod]
  rcases h with h | h | h | h | h | h | h | h | h | h <;> simp [h]

theorem fourth_power_mod_five_of_not_dvd (n : ℤ) (h : ¬ (5 : ℤ) ∣ n) : n ^ 4 % 5 = 1 := by
  have h5 : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h5 with hr | hr | hr | hr <;>
    simp [pow_succ, Int.mul_emod, hr]

theorem not_five_dvd_sq_add_self_add_one (n : ℤ) : ¬ ((5 : ℤ) ∣ n ^ 2 + n + 1) := by
  intro h
  have h1 : (n ^ 2 + n + 1) % 5 = 0 := Int.emod_eq_zero_of_dvd h
  have h2 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h2 with h3 | h3 | h3 | h3 | h3 <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, h3] at h1

theorem five_dvd_pythagorean_triple_product (x y z : ℤ) (h : x ^ 2 + y ^ 2 = z ^ 2) : 5 ∣ x * y * z := by
  have key : ∀ a b c : ZMod 5, a^2 + b^2 = c^2 → a * b * c = 0 := by decide
  have h2 : ((x:ZMod 5))^2 + (y:ZMod 5)^2 = (z:ZMod 5)^2 := by
    have := congrArg (Int.cast : ℤ → ZMod 5) h
    push_cast at this
    exact this
  have h3 := key _ _ _ h2
  have h4 : ((x*y*z : ℤ) : ZMod 5) = 0 := by
    push_cast
    exact h3
  have h5 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h4
  exact_mod_cast h5

theorem coprime_factorial_succ_factorial (n : ℕ) : Nat.Coprime (Nat.factorial n) (Nat.factorial n + 1) := by
  have h1 : Nat.gcd (Nat.factorial n) (Nat.factorial n + 1) ∣ Nat.factorial n := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (Nat.factorial n) (Nat.factorial n + 1) ∣ Nat.factorial n + 1 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (Nat.factorial n) (Nat.factorial n + 1) ∣ 1 := by
    first
      | exact (Nat.dvd_add_right h1).mp h2
      | simpa using Nat.dvd_sub h2 h1
      | simpa using Nat.dvd_sub' h2 h1
  exact Nat.dvd_one.mp h3

theorem exists_pow_of_coprime_mul_eq_pow (a b c k : ℕ) (h : Nat.Coprime a b) (hab : a * b = c ^ k) : ∃ d : ℕ, a = d ^ k := by
  exact exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr h) hab

theorem chinese_remainder_int_exists (m n : ℕ) (h : Nat.Coprime m n) (a b : ℤ) : ∃ x : ℤ, Int.ModEq (m : ℤ) x a ∧ Int.ModEq (n : ℤ) x b := by
  have hc : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.mpr h
  obtain ⟨u, v, huv⟩ := hc
  refine ⟨a * v * n + b * u * m, ?_, ?_⟩
  · apply Int.modEq_iff_dvd.mpr
    exact ⟨a * u - b * u, by linear_combination (-a) * huv⟩
  · apply Int.modEq_iff_dvd.mpr
    exact ⟨b * v - a * v, by linear_combination (-b) * huv⟩

theorem nat_gcd_fib_eq_fib_gcd (m n : ℕ) : Nat.gcd (Nat.fib m) (Nat.fib n) = Nat.fib (Nat.gcd m n) := by
  exact (Nat.fib_gcd m n).symm

theorem exists_two_pow_of_prime_two_pow_add_one (n : ℕ) (hn : 0 < n) (h : Nat.Prime (2 ^ n + 1)) : ∃ k : ℕ, n = 2 ^ k := by
  exact Nat.pow_of_pow_add_prime (by norm_num) (Nat.pos_iff_ne_zero.mp hn) h

theorem sum_divisors_twelve : ∑ d ∈ Nat.divisors 12, d = 28 := by
  first
  | decide
  | rfl
  | simp [Nat.divisors, Finset.sum_filter, Finset.sum_Ico_succ_top]

theorem sum_totient_divisors_thirty : ∑ d ∈ Nat.divisors 30, Nat.totient d = 30 := by
  first
    | exact Nat.sum_totient 30
    | decide
    | rfl

theorem totient_thirty_six : Nat.totient 36 = 12 := by
  first
    | decide
    | rfl
    | (have h : Nat.totient 36 = Nat.totient 4 * Nat.totient 9 := by
         rw [← Nat.totient_mul (by norm_num)]
       rw [h]
       decide)

theorem primeFactors_sixty : Nat.primeFactors 60 = {2, 3, 5} := by
  have h : (60:ℕ) = 2^2*3*5 := by norm_num
  rw [h, Nat.primeFactors_mul (a := 2^2*3) (b := 5) (by norm_num) (by norm_num),
    Nat.primeFactors_mul (a := 2^2) (b := 3) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (by norm_num : (2:ℕ) ≠ 0) Nat.prime_two,
    Nat.prime_three.primeFactors, Nat.prime_five.primeFactors]
  decide

theorem prime_ninety_seven_and_not_prime_ninety_one : Nat.Prime 97 ∧ ¬ Nat.Prime 91 := by
  constructor
  · norm_num
  · intro h
    have : (7 : ℕ) ∣ 91 := by norm_num
    have h2 := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 7) h).mp this
    omega

theorem zmod_thirteen_pow_twelve_eq_one : ∀ a : ZMod 13, a ≠ 0 → a ^ 12 = 1 := by
  intro a ha
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  simpa using ZMod.pow_card_sub_one_eq_one ha

theorem zmod_thirteen_exists_sq_eq_neg_one : ∃ x : ZMod 13, x ^ 2 = -1 := by
  exact ⟨5, by decide⟩

theorem zmod_seven_no_sq_eq_neg_one : ¬ ∃ x : ZMod 7, x ^ 2 = -1 := by
  have h : ∀ x : ZMod 7, x ^ 2 ≠ -1 := by decide
  rintro ⟨x, hx⟩
  exact h x hx

theorem orderOf_two_zmod_eleven : orderOf (2 : ZMod 11) = 10 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> first | decide | simp | norm_num

theorem three_pow_hundred_mod_seven : (3 : ℕ) ^ 100 % 7 = 4 := by
  norm_num

theorem seven_pow_2024_mod_hundred : (7 : ℕ) ^ 2024 % 100 = 1 := by
  have h : (7:ℕ)^2024 = (7^4)^506 := by
    rw [← pow_mul]
  rw [h, Nat.pow_mod]
  norm_num

theorem nat_modeq_nine_digits_sum (n : ℕ) : Nat.ModEq 9 n (Nat.digits 10 n).sum := by
  first
  | exact Nat.modEq_nine_digits_sum n
  | exact Nat.modEq_digits_sum 9 10 (by decide) n

theorem int_gcd_sq_add_self_add_one_sq_sub_self_add_one (n : ℤ) : Int.gcd (n ^ 2 + n + 1) (n ^ 2 - n + 1) = 1 := by
  have h1 : IsCoprime (n^2+n+1) n := ⟨1, -(n+1), by ring⟩
  obtain ⟨k, hk⟩ := Int.even_mul_succ_self n
  have h2 : IsCoprime (n^2+n+1) 2 := ⟨1, -k, by linear_combination hk⟩
  have h3 : IsCoprime (n^2+n+1) (n*2) := h1.mul_right h2
  obtain ⟨u, v, h⟩ := h3
  exact Int.isCoprime_iff_gcd_eq_one.mp ⟨u+v, -v, by linear_combination h⟩

theorem coprime_three_mul_add_two_five_mul_add_three (n : ℕ) : Nat.Coprime (3 * n + 2) (5 * n + 3) := by
  unfold Nat.Coprime
  have h1 : Nat.gcd (3 * n + 2) (5 * n + 3) ∣ 3 * n + 2 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (3 * n + 2) (5 * n + 3) ∣ 5 * n + 3 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (3 * n + 2) (5 * n + 3) ∣ 5 * (3 * n + 2) := Dvd.dvd.mul_left h1 5
  have h4 : Nat.gcd (3 * n + 2) (5 * n + 3) ∣ 3 * (5 * n + 3) := Dvd.dvd.mul_left h2 3
  have h5 : 5 * (3 * n + 2) = 3 * (5 * n + 3) + 1 := by ring
  rw [h5] at h3
  have h6 : Nat.gcd (3 * n + 2) (5 * n + 3) ∣ 1 := (Nat.dvd_add_right h4).mp h3
  exact Nat.dvd_one.mp h6

theorem nat_gcd_two_pow_two_pow (a b : ℕ) : Nat.gcd (2 ^ a) (2 ^ b) = 2 ^ (min a b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]; exact Nat.gcd_eq_left (pow_dvd_pow 2 h)
  · rw [min_eq_right h]; exact Nat.gcd_eq_right (pow_dvd_pow 2 h)

theorem nat_pow_sub_one_dvd_pow_sub_one (a m n : ℕ) (h : m ∣ n) : a ^ m - 1 ∣ a ^ n - 1 := by
  obtain ⟨k, rfl⟩ := h
  have h1 : a ^ m - 1 ∣ (a ^ m) ^ k - 1 ^ k := by
    first
      | exact Nat.sub_dvd_pow_sub_pow _ _ _
      | exact nat_sub_dvd_pow_sub_pow _ _ _
  simpa [one_pow, pow_mul] using h1

theorem sq_dvd_succ_pow_sub_one (n : ℕ) : ((n : ℤ)) ^ 2 ∣ ((n : ℤ) + 1) ^ n - 1 := by
  have key : ∀ m : ℕ, ((n:ℤ))^2 ∣ ((n:ℤ)+1)^m - 1 - (m:ℤ)*n := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨((n:ℤ)+1)*c + k, ?_⟩
      push_cast
      linear_combination ((n:ℤ)+1)*hc
  obtain ⟨c, hc⟩ := key n
  exact ⟨c+1, by linear_combination hc⟩

theorem not_prime_eight_mul_add_one_of_prime_eight_mul_sub_one (p : ℕ) (hp : Nat.Prime p) (h : Nat.Prime (8 * p - 1)) : ¬ Nat.Prime (8 * p + 1) := by
  have h2 := hp.two_le
  by_contra hq
  have : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases this with h0|h1|h2'
  · have h3 : 3 ∣ p := by omega
    have : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3).symm
    subst this
    norm_num at hq
  · have h3 : 3 ∣ 8*p+1 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3
    omega
  · have h3 : 3 ∣ 8*p-1 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h).mp h3
    omega

theorem not_prime_cube_add_one (n : ℕ) (h : 2 ≤ n) : ¬ Nat.Prime (n ^ 3 + 1) := by
  intro hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hd : (m + 1) + 1 ∣ (m + 1) ^ 3 + 1 := ⟨m ^ 2 + m + 1, by ring⟩
  rcases (Nat.Prime.eq_one_or_self_of_dvd hp _ hd) with h1 | h1
  · omega
  · have hm : 1 ≤ m := by omega
    nlinarith [sq_nonneg m, Nat.mul_le_mul hm hm, pow_pos (by omega : 0 < m) 3]

theorem irrational_sqrt_of_prime (p : ℕ) (hp : Nat.Prime p) : Irrational (Real.sqrt (p : ℝ)) := by
  first
  | exact hp.irrational_sqrt
  | exact (irrational_sqrt_natCast_iff.mpr (by
      rintro ⟨r, hr⟩
      have hd : r ∣ p := ⟨r, hr⟩
      rcases (Nat.dvd_prime hp).mp hd with h | h
      · subst h
        simp at hr
        exact hp.one_lt.ne' hr
      · subst h
        have h2 := hp.two_le
        nlinarith))

theorem squarefree_thirty_and_not_squarefree_twelve : Squarefree (30 : ℕ) ∧ ¬ Squarefree (12 : ℕ) := by
  constructor
  · intro x hx
    have hle : x * x ≤ 30 := Nat.le_of_dvd (by norm_num) hx
    have h5 : x ≤ 5 := by nlinarith
    interval_cases x <;> first | exact isUnit_one | (exfalso; revert hx; decide)
  · intro h
    have h2 := h 2 (by norm_num)
    exact absurd (Nat.isUnit_iff.mp h2) (by norm_num)

theorem card_divisors_sixty : (Nat.divisors 60).card = 12 := by
  first
    | rfl
    | decide
    | simp [Nat.divisors]

theorem not_exists_three_five_representation_seven : ¬ ∃ a b : ℕ, 7 = 3 * a + 5 * b := by
  rintro ⟨a, b, h⟩
  omega

theorem exists_four_five_representation (n : ℕ) (h : 12 ≤ n) : ∃ a b : ℕ, n = 4 * a + 5 * b := by
  have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h4 with h0 | h1 | h2 | h3
  · exact ⟨n / 4, 0, by omega⟩
  · exact ⟨n / 4 - 1, 1, by omega⟩
  · exact ⟨n / 4 - 2, 2, by omega⟩
  · exact ⟨n / 4 - 3, 3, by omega⟩

theorem bertrand_postulate_nat (n : ℕ) (hn : n ≠ 0) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ 2 * n := by
  exact Nat.exists_prime_lt_and_le_two_mul n hn

theorem exists_prime_gt_modeq_one (k n : ℕ) (hk : k ≠ 0) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ Nat.ModEq k p 1 := by
  first
    | exact Nat.exists_prime_gt_modEq_one n hk
    | exact Nat.exists_prime_gt_modEq_one hk n

theorem wilson_iff_prime_zmod (n : ℕ) (hn : n ≠ 1) : Nat.Prime n ↔ ((Nat.factorial (n - 1) : ℕ) : ZMod n) = -1 := by
  exact Nat.prime_iff_fac_equiv_neg_one hn

theorem nat_gcd_eq_of_modeq (a b n : ℕ) (h : Nat.ModEq n a b) : Nat.gcd a n = Nat.gcd b n := by
  first
  | exact h.gcd_eq
  | (have h' : a % n = b % n := h
     rw [Nat.gcd_comm a n, Nat.gcd_comm b n, Nat.gcd_rec n a, Nat.gcd_rec n b, h'])

theorem not_prime_sq (n : ℕ) : ¬ Nat.Prime (n ^ 2) := by
  intro h
  have hd : n ∣ n^2 := dvd_pow_self n (by norm_num)
  rcases (Nat.dvd_prime h).mp hd with h1 | h1
  · subst h1
    norm_num at h
  · have hp : Nat.Prime n := by
      have := h
      rwa [← h1] at this
    have h2 := hp.two_le
    nlinarith

theorem not_prime_mul_of_two_le (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) : ¬ Nat.Prime (a * b) := by
  intro h
  rw [Nat.prime_mul_iff] at h
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

theorem coprime_sq_succ_sq (n : ℕ) : Nat.Coprime (n ^ 2) ((n + 1) ^ 2) := by
  have h : Nat.Coprime n (n+1) := by
    first
      | simp
      | exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
      | (show Nat.gcd n (n+1) = 1
         rw [Nat.gcd_comm, Nat.gcd_succ]
         simp)
  exact Nat.Coprime.pow 2 2 h

theorem zmod_seven_exists_inverse : ∀ a : ZMod 7, a ≠ 0 → ∃ b : ZMod 7, a * b = 1 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  intro a ha
  exact ⟨a⁻¹, mul_inv_cancel₀ ha⟩

theorem nat_lcm_self_succ (n : ℕ) : Nat.lcm n (n + 1) = n * (n + 1) := by
  have h : Nat.Coprime n (n + 1) := by
    have h1 : Nat.gcd n (n + 1) ∣ n := Nat.gcd_dvd_left n (n + 1)
    have h2 : Nat.gcd n (n + 1) ∣ n + 1 := Nat.gcd_dvd_right n (n + 1)
    have h3 : Nat.gcd n (n + 1) ∣ 1 := (Nat.dvd_add_right h1).mp h2
    exact Nat.dvd_one.mp h3
  exact Nat.Coprime.lcm_eq_mul h

theorem coprime_sq_add_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a ^ 2) (a + b) := by
  have h2 : Nat.Coprime a (a + b) := by
    rw [add_comm]
    exact Nat.coprime_add_self_right.mpr h
  exact h2.pow_left 2

theorem sum_range_choose_prime_modeq_two (p : ℕ) (hp : Nat.Prime p) : Nat.ModEq p (∑ k ∈ Finset.range (p + 1), Nat.choose p k) 2 := by
  rw [Nat.sum_range_choose]
  haveI := Fact.mk hp
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  exact ZMod.pow_card 2

theorem sq_mod_nine_cases (n : ℤ) : n ^ 2 % 9 = 0 ∨ n ^ 2 % 9 = 1 ∨ n ^ 2 % 9 = 4 ∨ n ^ 2 % 9 = 7 := by
  have this : n^2 % 9 = ((n%9)*(n%9)) % 9 := by
    rw [pow_two, Int.mul_emod]
  have h : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 6 ∨ n % 9 = 7 ∨ n % 9 = 8 := by
    omega
  rw [this]
  rcases h with h|h|h|h|h|h|h|h|h <;> rw [h] <;> norm_num

theorem odd_sq_add_odd_sq_mod_eight (x y : ℤ) (hx : Odd x) (hy : Odd y) : (x ^ 2 + y ^ 2) % 8 = 2 := by
  have h : ∀ z : ℤ, Odd z → z^2 % 8 = 1 := by
    intro z hz
    obtain ⟨a, rfl⟩ := hz
    rcases Int.even_or_odd' a with ⟨k, hk | hk⟩
    · subst hk
      have : (2 * (2 * k) + 1)^2 = 8 * (2 * k^2 + k) + 1 := by ring
      rw [this]
      omega
    · subst hk
      have : (2 * (2 * k + 1) + 1)^2 = 8 * (2 * k^2 + 3 * k + 1) + 1 := by ring
      rw [this]
      omega
  have h1 := h x hx
  have h2 := h y hy
  omega

theorem prime_sq_mod_eight_of_gt_two (p : ℕ) (hp : Nat.Prime p) (h : 2 < p) : p ^ 2 % 8 = 1 := by
  have h2 : p % 2 = 1 := by
    by_contra hne
    have hdvd : 2 ∣ p := by omega
    rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | h1 <;> omega
  have h8 : p % 8 = 0 ∨ p % 8 = 1 ∨ p % 8 = 2 ∨ p % 8 = 3 ∨ p % 8 = 4 ∨ p % 8 = 5 ∨ p % 8 = 6 ∨ p % 8 = 7 := by omega
  rw [Nat.pow_mod]
  rcases h8 with h8|h8|h8|h8|h8|h8|h8|h8 <;> first | omega | (rw [h8])

theorem brahmagupta_two_squares_identity (a b c d : ℤ) : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 := by
  ring

theorem exists_sq_sub_sq_of_odd (n : ℤ) (h : Odd n) : ∃ a b : ℤ, n = a ^ 2 - b ^ 2 := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, k, by subst hk; ring⟩

theorem exists_sq_sub_sq_of_four_dvd (n : ℤ) (h : 4 ∣ n) : ∃ a b : ℤ, n = a ^ 2 - b ^ 2 := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, k - 1, by rw [hk]; ring⟩

theorem sum_four_squares_nat (n : ℕ) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n := by
  first
  | exact Nat.sum_four_squares n
  | simpa using Nat.sum_four_squares n

theorem prime_sum_two_squares_of_mod_four_eq_one (p : ℕ) (hp : Nat.Prime p) (h : p % 4 = 1) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := by
  haveI : Fact p.Prime := ⟨hp⟩
  exact Nat.Prime.sq_add_sq (by omega)

theorem zmod_isSquare_neg_one_iff (p : ℕ) [Fact p.Prime] : IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3 := by
  exact ZMod.exists_sq_eq_neg_one_iff

theorem zmod_euler_criterion_square (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a : ZMod p) (ha : a ≠ 0) : IsSquare a ↔ a ^ (p / 2) = 1 := by
  first
    | exact ZMod.euler_criterion p ha
    | exact ZMod.euler_criterion ha

theorem zmod_mul_pow_sub_two_eq_one (p : ℕ) [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) : a * a ^ (p - 2) = 1 := by
  have h2 := (Fact.out : p.Prime).two_le
  have h : p - 1 = (p - 2) + 1 := by omega
  rw [← pow_succ', ← h]
  exact ZMod.pow_card_sub_one_eq_one ha

theorem zmod_prime_sq_eq_one_iff (p : ℕ) [Fact p.Prime] (a : ZMod p) : a ^ 2 = 1 ↔ a = 1 ∨ a = -1 := by
  constructor
  · intro h
    have h2 : (a - 1) * (a + 1) = 0 := by
      have : (a - 1) * (a + 1) = a ^ 2 - 1 := by ring
      rw [this, h]; ring
    rcases mul_eq_zero.mp h2 with h3 | h3
    · left
      exact sub_eq_zero.mp h3
    · right
      exact eq_neg_of_add_eq_zero_left h3
  · rintro (h | h)
    · rw [h]; norm_num
    · rw [h]; norm_num

theorem zmod_isUnit_natCast_iff_coprime (n a : ℕ) : IsUnit (a : ZMod n) ↔ Nat.Coprime a n := by
  first
    | exact ZMod.isUnit_iff_coprime a n
    | exact (ZMod.isUnit_iff_coprime a n)
    | exact ZMod.isUnit_prime_iff_not_dvd a n

theorem int_gcd_eq_one_iff_isCoprime (a b : ℤ) : Int.gcd a b = 1 ↔ IsCoprime a b := by
  first
  | exact Int.isCoprime_iff_gcd_eq_one.symm
  | exact ⟨fun h => ⟨Int.gcdA a b, Int.gcdB a b, by
      have := Int.gcd_eq_gcd_ab a b
      rw [h] at this
      push_cast at this
      linarith⟩, fun h => Int.isCoprime_iff_gcd_eq_one.mp h⟩

theorem nat_lcm_eq_mul_iff_coprime (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : Nat.lcm a b = a * b ↔ Nat.Coprime a b := by
  constructor
  · intro h
    have h1 := Nat.gcd_mul_lcm a b
    rw [h] at h1
    have hpos : 0 < a * b := Nat.mul_pos ha hb
    have h2 : Nat.gcd a b * (a * b) = 1 * (a * b) := by
      rw [one_mul]; exact h1
    exact Nat.eq_of_mul_eq_mul_right hpos h2
  · intro h
    exact Nat.Coprime.lcm_eq_mul h

theorem prime_dvd_lcm_imp_dvd_or_dvd (p a b : ℕ) (hp : Nat.Prime p) (h : p ∣ Nat.lcm a b) : p ∣ a ∨ p ∣ b := by
  have h2 : Nat.lcm a b ∣ a * b := Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a)
  exact (Nat.Prime.dvd_mul hp).mp (h.trans h2)

theorem coprime_two_pow_add_one_two_pow_sub_one (n : ℕ) (hn : 1 ≤ n) : Nat.Coprime (2 ^ n + 1) (2 ^ n - 1) := by
  have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  unfold Nat.Coprime
  have h1 : Nat.gcd (2^n+1) (2^n-1) ∣ 2^n+1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (2^n+1) (2^n-1) ∣ 2^n-1 := Nat.gcd_dvd_right _ _
  have e1 : 2^n+1 = (2^n-1)+2 := by omega
  have e2 : 2^n = (2^n-1)+1 := by omega
  have h1' : Nat.gcd (2^n+1) (2^n-1) ∣ (2^n-1)+2 := by
    rw [← e1]; exact h1
  have h3 : Nat.gcd (2^n+1) (2^n-1) ∣ 2 := (Nat.dvd_add_right h2).mp h1'
  have h4 : Nat.gcd (2^n+1) (2^n-1) ∣ 2^n :=
    dvd_trans h3 (dvd_pow_self 2 (by omega))
  have h4' : Nat.gcd (2^n+1) (2^n-1) ∣ (2^n-1)+1 := by
    rw [← e2]; exact h4
  have h6 : Nat.gcd (2^n+1) (2^n-1) ∣ 1 := (Nat.dvd_add_right h2).mp h4'
  exact Nat.dvd_one.mp h6

theorem coprime_fermat_numbers (m n : ℕ) (h : m ≠ n) : Nat.Coprime (2 ^ (2 ^ m) + 1) (2 ^ (2 ^ n) + 1) := by
  first
    | exact Nat.coprime_fermatNumber_fermatNumber h.symm
    | exact Nat.coprime_fermatNumber_fermatNumber h
    | simpa [Nat.fermatNumber] using Nat.coprime_fermatNumber_fermatNumber h.symm

theorem int_add_one_dvd_pow_even_sub_one (a : ℤ) (n : ℕ) : a + 1 ∣ a ^ (2 * n) - 1 := by
  have h := sub_dvd_pow_sub_pow (a^2) 1 n
  rw [one_pow, ← pow_mul] at h
  exact dvd_trans ⟨a - 1, by ring⟩ h

theorem sum_divisors_mul_of_coprime (m n : ℕ) (h : Nat.Coprime m n) : ∑ d ∈ Nat.divisors (m * n), d = (∑ d ∈ Nat.divisors m, d) * ∑ d ∈ Nat.divisors n, d := by
  have h1 := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h
  simp only [ArithmeticFunction.sigma_one_apply] at h1
  exact h1

theorem sum_properDivisors_two_pow_mul_mersenne (k : ℕ) (hp : Nat.Prime (2 ^ (k + 1) - 1)) : ∑ i ∈ Nat.properDivisors (2 ^ k * (2 ^ (k + 1) - 1)), i = 2 ^ k * (2 ^ (k + 1) - 1) := by
  have hpos : 0 < 2 ^ k := by positivity
  have hm1 : (2 ^ (k + 1) - 1) + 1 = 2 * 2 ^ k := by
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega
  have hodd : ¬ 2 ∣ 2 ^ (k + 1) - 1 := by
    intro h
    omega
  have h2 : 0 < 2 ^ k * (2 ^ (k + 1) - 1) := by
    have := hp.pos
    positivity
  have hcop : Nat.Coprime (2 ^ k) (2 ^ (k + 1) - 1) :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hodd)
  have hs : ∀ j : ℕ, ∑ i ∈ Finset.range j, 2 ^ i + 1 = 2 ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  rw [← Nat.perfect_iff_sum_properDivisors h2, Nat.perfect_iff_sum_divisors_eq_two_mul h2]
  rw [← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two,
    ArithmeticFunction.sigma_one_apply, Nat.Prime.sum_divisors hp]
  have hS : ∑ i ∈ Finset.range (k + 1), 2 ^ i = 2 ^ (k + 1) - 1 := by
    have := hs (k + 1)
    omega
  rw [hS, hm1]
  ring

theorem card_divisors_eq_one_iff (n : ℕ) : (Nat.divisors n).card = 1 ↔ n = 1 := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
    have hn : n ≠ 0 := by
      rintro rfl
      simp at h
    have h1 : 1 ∈ Nat.divisors n := Nat.one_mem_divisors.mpr hn
    have h2 : n ∈ Nat.divisors n := Nat.mem_divisors_self n hn
    rw [ha] at h1 h2
    simp at h1 h2
    omega
  · rintro rfl
    simp

theorem card_divisors_eq_two_iff_prime (n : ℕ) : (Nat.divisors n).card = 2 ↔ Nat.Prime n := by
  constructor
  · intro h
    have h' := h
    rw [Finset.card_eq_two] at h
    obtain ⟨x, y, hxy, hs⟩ := h
    have hn : n ≠ 0 := by
      rintro rfl
      simp at h'
    have hn1 : n ≠ 1 := by
      rintro rfl
      simp at h'
    have h1 : 1 ∈ n.divisors := by simp [hn]
    have h2 : n ∈ n.divisors := by simp [hn]
    have key : 2 ≤ n ∧ ∀ m, m ∣ n → m = 1 ∨ m = n := by
      refine ⟨by omega, ?_⟩
      intro m hm
      have hm' : m ∈ n.divisors := by simp [hn, hm]
      rw [hs] at hm' h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm' h1 h2
      rcases hm' with h3 | h3 <;> rcases h1 with h4 | h4 <;> rcases h2 with h5 | h5 <;> omega
    first
      | exact Nat.prime_def.2 key
      | exact Nat.prime_def_lt''.2 key
  · intro hp
    rw [Nat.Prime.divisors hp]
    exact Finset.card_pair (hp.one_lt.ne)

theorem totient_eq_pred_iff_prime (n : ℕ) (hn : 0 < n) : Nat.totient n = n - 1 ↔ Nat.Prime n := by
  exact Nat.totient_eq_iff_prime hn

theorem totient_mul_of_coprime (m n : ℕ) (h : Nat.Coprime m n) : Nat.totient (m * n) = Nat.totient m * Nat.totient n := by
  exact Nat.totient_mul h

theorem totient_prime_pow_succ (p k : ℕ) (hp : Nat.Prime p) : Nat.totient (p ^ (k + 1)) = p ^ k * (p - 1) := by
  rw [Nat.totient_prime_pow hp (Nat.succ_pos k)]
  simp

theorem totient_even_of_two_lt (n : ℕ) (h : 2 < n) : Even (Nat.totient n) := by
  exact Nat.totient_even h

theorem not_prime_two_pow_add_one_of_odd (n : ℕ) (hodd : Odd n) (h : 1 < n) : ¬ Nat.Prime (2 ^ n + 1) := by
  intro hp
  have h3 : 3 ∣ 2^n + 1 := by
    have := Odd.nat_add_dvd_pow_add_pow 2 1 hodd
    rw [one_pow] at this
    exact this
  have h4 : 3 = 2^n+1 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3
  have h5 : 2^2 ≤ 2^n := Nat.pow_le_pow_right (by norm_num) h
  omega

theorem exists_prime_free_interval (k : ℕ) : ∃ n : ℕ, ∀ i : ℕ, i < k → ¬ Nat.Prime (n + i) := by
  refine ⟨Nat.factorial (k+1) + 2, fun i hi hp => ?_⟩
  have hd : (i+2) ∣ Nat.factorial (k+1) := Nat.dvd_factorial (by omega) (by omega)
  have h2 : (i+2) ∣ Nat.factorial (k+1) + 2 + i := by
    have : Nat.factorial (k+1) + 2 + i = Nat.factorial (k+1) + (i+2) := by ring
    rw [this]
    exact dvd_add hd dvd_rfl
  rcases (Nat.dvd_prime hp).1 h2 with h | h
  · omega
  · have := Nat.factorial_pos (k+1)
    omega

theorem prime_succ_prime_imp_eq_two (p : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime (p + 1)) : p = 2 := by
  rcases hp.eq_two_or_odd' with h | h
  · exact h
  · obtain ⟨k, hk⟩ := h
    have he : Even (p + 1) := ⟨k + 1, by omega⟩
    have h2 := (hq.even_iff).mp he
    have := hp.two_le
    omega

theorem nine_dvd_iff_nine_dvd_digit_sum (n : ℕ) : 9 ∣ n ↔ 9 ∣ (Nat.digits 10 n).sum := by
  first
  | exact Nat.nine_dvd_iff n
  | (have h := Nat.modEq_nine_digits_sum n
     unfold Nat.ModEq at h
     rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, h])

theorem eleven_dvd_iff_alternating_digit_sum (n : ℕ) : 11 ∣ n ↔ (11 : ℤ) ∣ List.alternatingSum ((Nat.digits 10 n).map (fun d : ℕ => (d : ℤ))) := by
  exact Nat.eleven_dvd_iff

theorem eight_dvd_iff_eight_dvd_mod_thousand (n : ℕ) : 8 ∣ n ↔ 8 ∣ n % 1000 := by
  omega

theorem seven_dvd_iff_truncate_sub_double_last (n : ℕ) : 7 ∣ n ↔ (7 : ℤ) ∣ ((n / 10 : ℕ) : ℤ) - 2 * ((n % 10 : ℕ) : ℤ) := by
  have h := Nat.div_add_mod n 10
  generalize n / 10 = q at *
  generalize n % 10 = r at *
  omega

theorem coprime_pow_pow_succ (n a b : ℕ) : Nat.Coprime (n ^ a) ((n + 1) ^ b) := by
  have h : Nat.Coprime n (n + 1) := by
    first
      | exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
      | simp
      | (show Nat.gcd n (n+1) = 1
         exact Nat.dvd_one.mp ((Nat.dvd_add_right (Nat.gcd_dvd_left n (n+1))).mp (Nat.gcd_dvd_right n (n+1))))
  exact Nat.Coprime.pow a b h

theorem six_dvd_three_consecutive_product (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  rw [Nat.dvd_iff_mod_eq_zero]
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;>
    simp [h, Nat.mul_mod, Nat.add_mod]

theorem card_multiples_in_Icc (d n : ℕ) : ((Finset.Icc 1 n).filter (fun k => d ∣ k)).card = n / d := by
  have h : Finset.Icc 1 n = Finset.Ioc 0 n := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    constructor <;> intro hx <;> omega
  rw [h]
  exact Nat.Ioc_filter_dvd_card_eq_div n d

theorem factorial_mul_factorial_dvd_factorial_add (a b : ℕ) : Nat.factorial a * Nat.factorial b ∣ Nat.factorial (a + b) := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at h
  exact Dvd.intro_left ((a + b).choose a) (by rw [← h]; ring)

theorem prime_dvd_factorial_iff_le (p n : ℕ) (hp : Nat.Prime p) : p ∣ Nat.factorial n ↔ p ≤ n := by
  exact hp.dvd_factorial

theorem gcd_one_two_three_four_five_six_and_seven_eight_nine_zero : Nat.gcd 123456 7890 = 6 := by
  norm_num

theorem lcm_twelve_eighteen : Nat.lcm 12 18 = 36 := by
  decide

theorem int_gcd_neg_forty_eight_eighteen : Int.gcd (-48) 18 = 6 := by
  first | norm_num | decide | rfl

theorem totient_one_hundred : Nat.totient 100 = 40 := by
  first
  | decide
  | (have h : Nat.totient (4 * 25) = Nat.totient 4 * Nat.totient 25 :=
        Nat.totient_mul (by norm_num)
     have h4 : Nat.totient 4 = 2 := by
       have := Nat.totient_prime_pow (p := 2) Nat.prime_two (n := 2) (by norm_num)
       simpa using this
     have h25 : Nat.totient 25 = 20 := by
       have := Nat.totient_prime_pow (p := 5) (by norm_num) (n := 2) (by norm_num)
       simpa using this
     rw [show (100:ℕ) = 4 * 25 by norm_num, h, h4, h25])

theorem five_pow_hundred_mod_thirteen : (5 : ℕ) ^ 100 % 13 = 1 := by
  norm_num

theorem prime_1009_and_not_prime_1001 : Nat.Prime 1009 ∧ ¬ Nat.Prime 1001 := by
  constructor
  · norm_num
  · norm_num

theorem minFac_sq_le_of_not_prime (n : ℕ) (h2 : 2 ≤ n) (h : ¬ Nat.Prime n) : n.minFac ^ 2 ≤ n := by
  exact Nat.minFac_sq_le_self (by omega) h

theorem zmod_natCast_eq_iff_modeq (a b n : ℕ) : (a : ZMod n) = (b : ZMod n) ↔ Nat.ModEq n a b := by
  first
    | exact ZMod.natCast_eq_natCast_iff a b n
    | exact (ZMod.eq_iff_modEq_nat n).symm.symm
    | exact ZMod.eq_iff_modEq_nat n

theorem int_dvd_of_dvd_mul_of_gcd_eq_one (a b c : ℤ) (h : Int.gcd a b = 1) (hd : a ∣ b * c) : a ∣ c := by
  have hc : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr h
  exact hc.dvd_of_dvd_mul_left hd

theorem coprime_two_mul_add_one_self (n : ℕ) : Nat.Coprime (2 * n + 1) n := by
  show Nat.gcd (2*n+1) n = 1
  have h1 : Nat.gcd (2*n+1) n ∣ 2*n+1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (2*n+1) n ∣ n := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (2*n+1) n ∣ 2*n := Dvd.dvd.mul_left h2 2
  have h4 : Nat.gcd (2*n+1) n ∣ 1 := (Nat.dvd_add_right h3).mp h1
  exact Nat.dvd_one.mp h4

theorem gcd_self_add_dvd_offset (n k : ℕ) : Nat.gcd n (n + k) ∣ k := by
  have h1 : Nat.gcd n (n + k) ∣ n := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd n (n + k) ∣ n + k := Nat.gcd_dvd_right _ _
  first
    | exact (Nat.dvd_add_right h1).mp h2
    | exact (Nat.dvd_add_iff_right h1).mpr h2
    | simpa using Nat.dvd_sub h2 h1

theorem coprime_add_mul_iff_coprime (a b : ℕ) : Nat.Coprime (a + b) (a * b) ↔ Nat.Coprime a b := by
  constructor
  · intro h
    unfold Nat.Coprime at *
    have h1 : Nat.gcd a b ∣ a + b :=
      dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have h2 : Nat.gcd a b ∣ a * b :=
      Dvd.dvd.mul_right (Nat.gcd_dvd_left _ _) _
    have h3 : Nat.gcd a b ∣ Nat.gcd (a + b) (a * b) := Nat.dvd_gcd h1 h2
    rw [h] at h3
    exact Nat.dvd_one.mp h3
  · intro h
    have hg : Nat.gcd a b = 1 := h
    have h1 : Nat.Coprime (a + b) a := by
      unfold Nat.Coprime
      have hd1 : Nat.gcd (a + b) a ∣ a + b := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd (a + b) a ∣ a := Nat.gcd_dvd_right _ _
      have hd3 : Nat.gcd (a + b) a ∣ b := by
        first
          | exact (Nat.dvd_add_right hd2).mp hd1
          | exact (Nat.dvd_add_left hd2).mp hd1
          | simpa using Nat.dvd_sub hd1 hd2
          | simpa using Nat.dvd_sub (by omega) hd1 hd2
      have h4 : Nat.gcd (a + b) a ∣ Nat.gcd a b := Nat.dvd_gcd hd2 hd3
      rw [hg] at h4
      exact Nat.dvd_one.mp h4
    have h2 : Nat.Coprime (a + b) b := by
      unfold Nat.Coprime
      have hd1 : Nat.gcd (a + b) b ∣ a + b := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd (a + b) b ∣ b := Nat.gcd_dvd_right _ _
      have hd3 : Nat.gcd (a + b) b ∣ a := by
        first
          | exact (Nat.dvd_add_left hd2).mp hd1
          | exact (Nat.dvd_add_right hd2).mp hd1
          | simpa using Nat.dvd_sub hd1 hd2
          | simpa using Nat.dvd_sub (by omega) hd1 hd2
      have h4 : Nat.gcd (a + b) b ∣ Nat.gcd a b := Nat.dvd_gcd hd3 hd2
      rw [hg] at h4
      exact Nat.dvd_one.mp h4
    exact Nat.Coprime.mul_right h1 h2

theorem gcd_mul_of_coprime_left (a b c : ℕ) (h : Nat.Coprime a b) : Nat.gcd a (b * c) = Nat.gcd a c := by
  first
    | exact Nat.Coprime.gcd_mul_left_cancel_right c h.symm
    | exact
      Nat.dvd_antisymm
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
          (Nat.Coprime.dvd_of_dvd_mul_left
            (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left a (b*c)) h)
            (Nat.gcd_dvd_right a (b*c))))
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
          (Dvd.dvd.mul_left (Nat.gcd_dvd_right a c) b))

theorem lcm_dvd_mul_nat (a b : ℕ) : Nat.lcm a b ∣ a * b := by
  exact Nat.lcm_dvd (Nat.dvd_mul_right a b) (Nat.dvd_mul_left b a)

theorem lcm_odd_self_add_two (n : ℕ) (h : Odd n) : Nat.lcm n (n + 2) = n * (n + 2) := by
  have hcop : Nat.Coprime n (n + 2) := by
    obtain ⟨d, hd⟩ : ∃ d, d = Nat.gcd n (n+2) := ⟨_, rfl⟩
    have h1 : d ∣ n := hd ▸ Nat.gcd_dvd_left n (n+2)
    have h2 : d ∣ n + 2 := hd ▸ Nat.gcd_dvd_right n (n+2)
    have h3 : d ∣ 2 := (Nat.dvd_add_right h1).mp h2
    have h4 : d ≤ 2 := Nat.le_of_dvd (by norm_num) h3
    unfold Nat.Coprime
    rw [← hd]
    interval_cases d
    · simp at h3
    · rfl
    · exfalso
      obtain ⟨k, hk⟩ := h
      obtain ⟨m, hm⟩ := h1
      omega
  exact Nat.Coprime.lcm_eq_mul hcop

theorem three_dvd_sq_sub_one_iff (n : ℤ) : (3 : ℤ) ∣ n ^ 2 - 1 ↔ ¬ (3 : ℤ) ∣ n := by
  obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + n % 3 := ⟨n / 3, by omega⟩
  have h0 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h0 with h0 | h0 | h0
  · have hn : n = 3 * k := by omega
    constructor
    · intro hd
      exfalso
      have h2 : (3 : ℤ) ∣ 2 := by
        have e : (2 : ℤ) = (n ^ 2 - 1) - 3 * (3 * k ^ 2 - 1) := by
          rw [hn]; ring
        rw [e]
        exact dvd_sub hd (dvd_mul_right _ _)
      omega
    · intro hn'
      exfalso
      apply hn'
      omega
  · have hn : n = 3 * k + 1 := by omega
    constructor
    · intro _
      omega
    · intro _
      refine ⟨3 * k ^ 2 + 2 * k, ?_⟩
      rw [hn]; ring
  · have hn : n = 3 * k + 2 := by omega
    constructor
    · intro _
      omega
    · intro _
      refine ⟨3 * k ^ 2 + 4 * k + 1, ?_⟩
      rw [hn]; ring

theorem not_four_dvd_sq_add_two (n : ℤ) : ¬ ((4 : ℤ) ∣ n ^ 2 + 2) := by
  intro h
  obtain ⟨c, hc⟩ := h
  rcases Int.even_or_odd' n with ⟨k, hk | hk⟩
  · subst hk
    have h2 : 4*(k*k) + 2 = 4*c := by rw [← hc]; ring
    generalize k*k = t at h2
    omega
  · subst hk
    have h2 : 4*(k*k + k) + 3 = 4*c := by rw [← hc]; ring
    generalize k*k + k = t at h2
    omega

theorem not_seven_dvd_sq_add_one (n : ℤ) : ¬ ((7 : ℤ) ∣ n ^ 2 + 1) := by
  intro h
  have h1 : (n ^ 2 + 1) % 7 = 0 := Int.emod_eq_zero_of_dvd h
  have h2 : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, h2] at h1

theorem three_dvd_sq_add_self_add_one_iff (n : ℤ) : (3 : ℤ) ∣ n ^ 2 + n + 1 ↔ n % 3 = 1 := by
  rw [Int.dvd_iff_emod_eq_zero]
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [pow_two, Int.add_emod, Int.mul_emod, h]

theorem two_dvd_both_of_four_dvd_sum_two_squares (x y : ℤ) (h : (4 : ℤ) ∣ x ^ 2 + y ^ 2) : (2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨a, ha | ha⟩ := Int.even_or_odd' x <;>
  obtain ⟨b, hb | hb⟩ := Int.even_or_odd' y
  · exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  · exfalso
    subst ha hb
    have h1 : 4 * (a^2 + b^2 + b) + 1 = 4 * c := by nlinarith
    generalize a^2 + b^2 + b = t at h1
    omega
  · exfalso
    subst ha hb
    have h1 : 4 * (a^2 + a + b^2) + 1 = 4 * c := by nlinarith
    generalize a^2 + a + b^2 = t at h1
    omega
  · exfalso
    subst ha hb
    have h1 : 4 * (a^2 + a + b^2 + b) + 2 = 4 * c := by nlinarith
    generalize a^2 + a + b^2 + b = t at h1
    omega

theorem even_sq_add_sq_iff (a b : ℤ) : Even (a ^ 2 + b ^ 2) ↔ (Even a ↔ Even b) := by
  rw [Int.even_add, Int.even_pow, Int.even_pow]
  simp

theorem two_dvd_iff_four_dvd_sq (n : ℤ) : (2 : ℤ) ∣ n ↔ (4 : ℤ) ∣ n ^ 2 := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k^2, by ring⟩
  · intro h
    have h2 : (2:ℤ) ∣ n^2 := dvd_trans (by norm_num) h
    exact Int.prime_two.dvd_of_dvd_pow h2

theorem sixth_power_mod_seven_of_not_dvd (n : ℤ) (h : ¬ (7 : ℤ) ∣ n) : n ^ 6 % 7 = 1 := by
  have h1 : n % 7 ≠ 0 := by
    intro h0
    exact h (Int.dvd_of_emod_eq_zero h0)
  have h3 : n ^ 6 % 7 = (n % 7) ^ 6 % 7 :=
    ((Int.mod_modEq n 7).symm.pow 6)
  obtain ⟨r, hr⟩ : ∃ r, r = n % 7 := ⟨_, rfl⟩
  have h4 : 0 ≤ r := by rw [hr]; omega
  have h5 : r < 7 := by rw [hr]; omega
  have h6 : r ≠ 0 := by rw [hr]; exact h1
  rw [h3, ← hr]
  clear hr h3 h1 h
  interval_cases r
  · exact absurd rfl h6
  all_goals norm_num

theorem nat_fifth_power_mod_ten (n : ℕ) : n ^ 5 % 10 = n % 10 := by
  rw [Nat.pow_mod]
  have h : n % 10 < 10 := Nat.mod_lt _ (by norm_num)
  generalize n % 10 = r at h ⊢
  interval_cases r <;> first | rfl | norm_num

theorem one_twenty_dvd_five_consecutive (n : ℕ) : 120 ∣ n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
  have key : ∀ r < 120, r*(r+1)*(r+2)*(r+3)*(r+4) % 120 = 0 := by
    decide +kernel
  have hm := Nat.mod_modEq n 120
  have h2 := ((((hm.mul (hm.add_right 1)).mul (hm.add_right 2)).mul (hm.add_right 3)).mul (hm.add_right 4))
  have h3 := key (n % 120) (Nat.mod_lt _ (by norm_num))
  apply Nat.dvd_of_mod_eq_zero
  unfold Nat.ModEq at h2
  rw [← h2]
  exact h3

theorem twenty_five_dvd_two_pow_three_pow_add (n : ℕ) : (25 : ℤ) ∣ 2 ^ (n + 2) * 3 ^ n + 5 * (n : ℤ) - 4 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨6 * k - n + 1, ?_⟩
    have h1 : (2:ℤ) ^ (n + 1 + 2) * 3 ^ (n + 1) = 6 * (2 ^ (n + 2) * 3 ^ n) := by ring
    push_cast
    linarith [h1, hk]

theorem two_pow_succ_dvd_three_pow_two_pow_sub_one (n : ℕ) : (2 : ℤ) ^ (n + 1) ∣ 3 ^ (2 ^ n) - 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    have h : (3:ℤ)^(2^n) = 2^(n+1)*k+1 := by linarith
    have h2 : (3:ℤ)^(2^(n+1)) = (3^(2^n))^2 := by
      rw [← pow_mul, ← pow_succ]
    refine ⟨k*(2^n*k+1), ?_⟩
    rw [h2, h]
    ring

theorem add_dvd_pow_two_mul_sub_pow_two_mul (a b : ℤ) (n : ℕ) : a + b ∣ a ^ (2 * n) - b ^ (2 * n) := by
  have h1 : a^2 - b^2 ∣ (a^2)^n - (b^2)^n := sub_dvd_pow_sub_pow _ _ _
  have h2 : a + b ∣ a^2 - b^2 := ⟨a - b, by ring⟩
  rw [pow_mul, pow_mul]
  exact h2.trans h1

theorem int_pow_dvd_pow_iff_dvd (a b : ℤ) (n : ℕ) (hn : n ≠ 0) : a ^ n ∣ b ^ n ↔ a ∣ b := by
  first
    | exact Int.pow_dvd_pow_iff hn
    | exact pow_dvd_pow_iff hn
    | exact ⟨fun h => (Int.pow_dvd_pow_iff hn).mp h, fun h => pow_dvd_pow_of_dvd h n⟩
    | exact pow_dvd_pow_iff_of_ne_zero hn

theorem prime_mod_ten_of_gt_five (p : ℕ) (hp : Nat.Prime p) (h : 5 < p) : p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9 := by
  have h2 : p % 2 ≠ 0 := by
    intro h
    have h' : 2 ∣ p := Nat.dvd_of_mod_eq_zero h
    have := Nat.Prime.eq_one_or_self_of_dvd hp 2 h'
    omega
  have h5 : p % 5 ≠ 0 := by
    intro h
    have h' : 5 ∣ p := Nat.dvd_of_mod_eq_zero h
    have := Nat.Prime.eq_one_or_self_of_dvd hp 5 h'
    omega
  omega

theorem prime_add_ten_add_twenty_forces_three (p : ℕ) (h1 : Nat.Prime p) (h2 : Nat.Prime (p + 10)) (h3 : Nat.Prime (p + 20)) : p = 3 := by
  have h : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hp2 := h1.two_le
  rcases h with h | h | h
  · have hd : 3 ∣ p := by omega
    rcases h1.eq_one_or_self_of_dvd 3 hd with h' | h'
    · omega
    · omega
  · have hd : 3 ∣ p + 20 := by omega
    rcases h3.eq_one_or_self_of_dvd 3 hd with h' | h'
    · omega
    · omega
  · have hd : 3 ∣ p + 10 := by omega
    rcases h2.eq_one_or_self_of_dvd 3 hd with h' | h'
    · omega
    · omega

theorem not_squarefree_prime_sq (p : ℕ) (hp : Nat.Prime p) : ¬ Squarefree (p ^ 2) := by
  intro h
  have h1 : IsUnit p := h p ⟨1, by ring⟩
  rw [Nat.isUnit_iff] at h1
  have := hp.one_lt
  omega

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
    have := ZMod.natCast_self (k + 2)
    push_cast at this
    exact this
  push_cast
  linear_combination ((Nat.factorial k : ℕ) : ZMod (k + 2)) * h - w

theorem totient_two_mul_odd_prime (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : Nat.totient (2 * p) = p - 1 := by
  have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (fun e => h e.symm)
  rw [Nat.totient_mul hc, Nat.totient_two, Nat.totient_prime hp, one_mul]

theorem card_divisors_sq_mul_prime (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) : (Nat.divisors (p ^ 2 * q)).card = 6 := by
  have hc : Nat.Coprime (p^2) q :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp hq).mpr h)
  rw [Nat.Coprime.card_divisors_mul hc]
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range, hq.divisors,
    Finset.card_pair hq.one_lt.ne] <;> norm_num

theorem sum_divisors_two_pow (k : ℕ) : ∑ d ∈ Nat.divisors (2 ^ k), d = 2 ^ (k + 1) - 1 := by
  have key : ∀ n : ℕ, ∑ i ∈ Finset.range (n+1), 2 ^ i = 2 ^ (n+1) - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have h : 0 < 2 ^ (n+1) := by positivity
      rw [pow_succ 2 (n+1)]
      omega
  rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
  exact key k

theorem divisors_of_twenty_eight : Nat.divisors 28 = {1, 2, 4, 7, 14, 28} := by
  first
    | decide
    | rfl
    | (simp [Nat.divisors]; decide)
    | (ext n
       simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
       constructor
       · rintro ⟨h, _⟩
         have hn : n ≤ 28 := Nat.le_of_dvd (by norm_num) h
         interval_cases n <;> simp_all
       · rintro (h | h | h | h | h | h) <;> subst h <;> norm_num)

theorem orderOf_three_zmod_seven : orderOf (3 : ZMod 7) = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

theorem not_exists_four_mul_modeq_three_mod_six : ¬ ∃ x : ℤ, Int.ModEq 6 (4 * x) 3 := by
  rintro ⟨x, hx⟩
  unfold Int.ModEq at hx
  omega

theorem int_modeq_three_mul_iff_mod_seven (x : ℤ) : Int.ModEq 7 (3 * x) 4 ↔ Int.ModEq 7 x 6 := by
  unfold Int.ModEq
  omega

theorem card_coprime_range_twelve : ((Finset.range 12).filter (fun k => Nat.Coprime k 12)).card = 4 := by
  first
  | decide
  | rfl
  | simp [Finset.filter, Finset.range, Nat.Coprime]

theorem prime_dvd_choose_prime_self (p k : ℕ) (hp : Nat.Prime p) (hk0 : 0 < k) (hkp : k < p) : p ∣ Nat.choose p k := by
  exact Nat.Prime.dvd_choose_self hp hk0.ne' hkp

theorem gcd_two_mul_two_mul_add_two (n : ℕ) : Nat.gcd (2 * n) (2 * n + 2) = 2 := by
  have h : 2 * n + 2 = 2 * (n + 1) := by ring
  rw [h, Nat.gcd_mul_left]
  have h2 : Nat.gcd n (n + 1) = 1 := by
    first
      | simp
      | exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n))
      | (rw [Nat.gcd_comm, Nat.gcd_succ]; simp)
  rw [h2]

theorem coprime_two_mul_add_one_sq_add_self (n : ℕ) : Nat.Coprime (2 * n + 1) (n ^ 2 + n) := by
  have h1 : Nat.gcd (2*n+1) (n^2+n) ∣ 1 := by
    have a : Nat.gcd (2*n+1) (n^2+n) ∣ 2*n+1 := Nat.gcd_dvd_left _ _
    have b : Nat.gcd (2*n+1) (n^2+n) ∣ n^2+n := Nat.gcd_dvd_right _ _
    have c : Nat.gcd (2*n+1) (n^2+n) ∣ (2*n+1)*(2*n+1) := Dvd.dvd.mul_right a _
    have d : Nat.gcd (2*n+1) (n^2+n) ∣ 4*(n^2+n) := Dvd.dvd.mul_left b _
    have e : (2*n+1)*(2*n+1) = 4*(n^2+n)+1 := by ring
    rw [e] at c
    exact (Nat.dvd_add_right d).mp c
  exact Nat.dvd_one.mp h1

theorem two_pow_add_three_modeq_mod_seven (n : ℕ) : Nat.ModEq 7 (2 ^ (n + 3)) (2 ^ n) := by
  have h : (2^3 : ℕ) ≡ 1 [MOD 7] := by decide
  have h2 := Nat.ModEq.mul_left (2^n) h
  rw [mul_one, ← pow_add] at h2
  exact h2

theorem pow_add_four_modeq_mod_ten (n k : ℕ) (hk : 1 ≤ k) : Nat.ModEq 10 (n ^ (k + 4)) (n ^ k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  clear hk
  have base : ∀ m : ℕ, m ^ 5 ≡ m [MOD 10] := by
    intro m
    unfold Nat.ModEq
    have h := Nat.mod_lt m (by norm_num : 10 > 0)
    rw [Nat.pow_mod]
    generalize m % 10 = r at *
    interval_cases r <;> simp
  induction j with
  | zero =>
    show n ^ 5 ≡ n ^ 1 [MOD 10]
    simpa using base n
  | succ j ih =>
    have h1 : n ^ (j + 1 + 1 + 4) = n * n ^ (j + 1 + 4) := by ring
    have h2 : n ^ (j + 1 + 1) = n * n ^ (j + 1) := by ring
    rw [h1, h2]
    exact Nat.ModEq.mul_left n ih

theorem prime_sq_add_one_imp_one_or_even (n : ℕ) (h : Nat.Prime (n ^ 2 + 1)) : n = 1 ∨ Even n := by
  by_cases he : Even n
  · exact Or.inr he
  · left
    have ho : Odd n := Nat.not_even_iff_odd.mp he
    have h2 : Odd (n ^ 2) := ho.pow
    have h3 : Even (n ^ 2 + 1) := Odd.add_odd h2 odd_one
    have h4 : n ^ 2 + 1 = 2 := (Nat.Prime.even_iff h).mp h3
    have h5 : n ≤ 1 := by nlinarith
    interval_cases n
    · exfalso
      exact he (by decide)
    · rfl

theorem three_dvd_odd_step_triple_product (n : ℕ) : 3 ∣ n * (n + 2) * (n + 4) := by
  apply Nat.dvd_of_mod_eq_zero
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem eight_dvd_sq_sub_sq_of_odd (a b : ℤ) (ha : Odd a) (hb : Odd b) : (8 : ℤ) ∣ a ^ 2 - b ^ 2 := by
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨m, rfl⟩ := hb
  obtain ⟨r, hr⟩ := Int.even_mul_succ_self k
  obtain ⟨s, hs⟩ := Int.even_mul_succ_self m
  exact ⟨r - s, by nlinarith⟩

theorem prime_two_pow_thirteen_sub_one_and_not_prime_two_pow_nine_sub_one : Nat.Prime (2 ^ 13 - 1) ∧ ¬ Nat.Prime (2 ^ 9 - 1) := by
  constructor
  · norm_num
  · norm_num

theorem gcd_one_zero_seven_one_four_six_two : Nat.gcd 1071 462 = 21 := by
  first
    | norm_num
    | rfl
    | decide

theorem card_divisors_one_hundred : (Nat.divisors 100).card = 9 := by
  first
    | rfl
    | decide
    | simp (config := {decide := true}) [Nat.divisors]

theorem totient_ninety_seven : Nat.totient 97 = 96 := by
  have h : Nat.Prime 97 := by norm_num
  simp [Nat.totient_prime h]

theorem zmod_eleven_not_sq_eq_two : ¬ ∃ x : ZMod 11, x ^ 2 = 2 := by
  rintro ⟨x, hx⟩
  revert x
  decide

theorem twenty_five_dvd_iff_twenty_five_dvd_mod_hundred (n : ℕ) : 25 ∣ n ↔ 25 ∣ n % 100 := by
  omega

theorem thirteen_dvd_iff_truncate_add_four_last (n : ℕ) : 13 ∣ n ↔ 13 ∣ n / 10 + 4 * (n % 10) := by
  omega

theorem nineteen_dvd_iff_truncate_add_two_last (n : ℕ) : 19 ∣ n ↔ 19 ∣ n / 10 + 2 * (n % 10) := by
  omega

end NumberTheory
