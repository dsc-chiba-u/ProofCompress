import Mathlib

namespace NumberTheory

theorem int_dvd_of_dvd_add_left (a b c : ℤ) (h : a ∣ b + c) (hb : a ∣ b) : a ∣ c := by
  have := dvd_sub h hb
  simpa using this

theorem int_eq_or_eq_neg_of_dvd_antisymm (a b : ℤ) (h1 : a ∣ b) (h2 : b ∣ a) : a = b ∨ a = -b := by
  have h : a.natAbs = b.natAbs := Int.natAbs_eq_of_dvd_dvd h1 h2
  exact Int.natAbs_eq_natAbs_iff.mp h

theorem int_natAbs_le_of_dvd_of_ne_zero (a b : ℤ) (h : a ∣ b) (hb : b ≠ 0) : a.natAbs ≤ b.natAbs := by
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (Int.natAbs_dvd_natAbs.mpr h)

theorem int_sq_dvd_sq_iff_dvd (a b : ℤ) : a ^ 2 ∣ b ^ 2 ↔ a ∣ b := by
  first
    | exact Int.pow_dvd_pow_iff (by norm_num)
    | exact pow_dvd_pow_iff (by norm_num)
    | exact (pow_dvd_pow_iff_of_ne_zero (by norm_num))

theorem int_pow_dvd_pow_iff_dvd_of_ne_zero (a b : ℤ) (n : ℕ) (hn : n ≠ 0) : a ^ n ∣ b ^ n ↔ a ∣ b := by
  first
    | exact pow_dvd_pow_iff hn
    | exact Int.pow_dvd_pow_iff hn
    | exact Int.pow_dvd_pow_iff (Nat.pos_of_ne_zero hn)
    | exact pow_dvd_pow_iff (Nat.pos_of_ne_zero hn)

theorem int_eq_one_or_neg_one_of_dvd_one (a : ℤ) (h : a ∣ 1) : a = 1 ∨ a = -1 := by
  exact Int.isUnit_iff.mp (isUnit_of_dvd_one h)

theorem int_mul_eq_one_cases (a b : ℤ) (h : a * b = 1) : (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1) := by
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h with rfl | rfl
  · left
    exact ⟨rfl, by linarith⟩
  · right
    exact ⟨rfl, by linarith⟩

theorem int_sub_dvd_sq_sub_sq (a b : ℤ) : a - b ∣ a ^ 2 - b ^ 2 := by
  exact Dvd.intro (a + b) (by ring)

theorem int_sub_one_dvd_pow_sub_one (a : ℤ) (n : ℕ) : a - 1 ∣ a ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : a ^ (k+1) - 1 = a * (a ^ k - 1) + (a - 1) := by ring
    rw [h]
    exact dvd_add (Dvd.dvd.mul_left ih a) (dvd_refl _)

theorem int_add_one_dvd_odd_pow_add_one (a : ℤ) (n : ℕ) (h : Odd n) : a + 1 ∣ a ^ n + 1 := by
  have := Odd.add_dvd_pow_add_pow a 1 h
  simpa using this

theorem int_two_dvd_add_iff (a b : ℤ) : 2 ∣ a + b ↔ (2 ∣ a ↔ 2 ∣ b) := by
  omega

theorem even_sq_add_self (n : ℕ) : Even (n ^ 2 + n) := by
  have h := Nat.even_mul_succ_self n
  have e : n ^ 2 + n = n * (n + 1) := by ring
  rw [e]
  exact h

theorem two_dvd_mul_succ (n : ℕ) : 2 ∣ n * (n + 1) := by
  exact even_iff_two_dvd.mp (Nat.even_mul_succ_self n)

theorem six_dvd_mul_succ_mul_add_two (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  apply Nat.dvd_of_mod_eq_zero
  have : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases this with h | h | h | h | h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem six_dvd_cube_sub_self_int (n : ℤ) : 6 ∣ n ^ 3 - n := by
  rw [Int.dvd_iff_emod_eq_zero]
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;>
    simp [pow_succ, Int.mul_emod, Int.sub_emod, h]

theorem thirty_dvd_fifth_pow_sub_self_int (n : ℤ) : 30 ∣ n ^ 5 - n := by
  have h : ∀ x : ZMod 30, x^5 - x = 0 := by decide
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd (n^5 - n) 30).mp (by push_cast; exact h _)
  simpa using this

theorem three_dvd_cube_add_two_mul (n : ℕ) : 3 ∣ n ^ 3 + 2 * n := by
  apply Nat.dvd_of_mod_eq_zero
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h]

theorem six_dvd_cube_add_five_mul (n : ℕ) : 6 ∣ n ^ 3 + 5 * n := by
  apply Nat.dvd_of_mod_eq_zero
  obtain ⟨r, hr, hn⟩ : ∃ r, r < 6 ∧ n % 6 = r := ⟨n % 6, Nat.mod_lt _ (by norm_num), rfl⟩
  rw [Nat.add_mod, Nat.pow_mod, Nat.mul_mod, hn]
  interval_cases r <;> norm_num

theorem eight_dvd_odd_sq_sub_one (n : ℤ) (h : Odd n) : 8 ∣ n ^ 2 - 1 := by
  obtain ⟨k, hk⟩ := h
  subst hk
  rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · subst hm
    exact ⟨m * (2 * m + 1), by ring⟩
  · subst hm
    exact ⟨(2 * m + 1) * (m + 1), by ring⟩

theorem twentyfour_dvd_prime_sq_sub_one (p : ℕ) (hp : p.Prime) (h : 3 < p) : 24 ∣ p ^ 2 - 1 := by
  have h2 : ¬ 2 ∣ p := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hd
    omega
  have h3 : ¬ 3 ∣ p := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 hd
    omega
  have h24 : p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11 ∨ p % 24 = 13 ∨ p % 24 = 17 ∨ p % 24 = 19 ∨ p % 24 = 23 := by
    omega
  have key : p ^ 2 % 24 = 1 := by
    rw [Nat.pow_mod]
    rcases h24 with h|h|h|h|h|h|h|h <;> simp [h]
  generalize p ^ 2 = q at key ⊢
  omega

theorem six_dvd_seven_pow_sub_one (n : ℕ) : 6 ∣ 7 ^ n - 1 := by
  first
  | (have h := nat_sub_dvd_pow_sub_pow 7 1 n
     simpa using h)
  | (have h1 : 1 ≤ 7 ^ n := Nat.one_le_pow _ _ (by norm_num)
     have h2 : 7 ^ n ≡ 1 ^ n [MOD 6] := Nat.ModEq.pow n (by decide)
     rw [one_pow] at h2
     exact (Nat.modEq_iff_dvd' h1).mp h2.symm)

theorem seven_dvd_eight_pow_sub_one (n : ℕ) : 7 ∣ 8 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 8 ^ k := Nat.one_le_pow _ _ (by norm_num)
    obtain ⟨m, hm⟩ := ih
    have h2 : 8 ^ k = 7 * m + 1 := by omega
    rw [pow_succ, h2]
    omega

theorem nine_dvd_ten_pow_sub_one (n : ℕ) : 9 ∣ 10 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : 10 ^ (k + 1) = 10 * 10 ^ k := by ring
    have h2 : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num)
    omega

theorem five_dvd_two_pow_four_mul_sub_one (n : ℕ) : 5 ∣ 2 ^ (4 * n) - 1 := by
  have h2 : (2:ℕ)^(4*n) = 16^n := by
    rw [pow_mul]
    norm_num
  have key : ∀ m : ℕ, 5 ∣ (16:ℕ)^m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have pos : 1 ≤ (16:ℕ)^k := Nat.one_le_pow _ _ (by norm_num)
      rw [pow_succ]
      generalize (16:ℕ)^k = x at *
      omega
  rw [h2]
  exact key n

theorem four_dvd_five_pow_add_three (n : ℕ) : 4 ∣ 5 ^ n + 3 := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    generalize 5 ^ k = m at *
    omega

theorem dvd_133_eleven_twelve_pow (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have e : 11^(n+1+2) + 12^(2*(n+1)+1) = 11*(11^(n+2)+12^(2*n+1)) + 133*12^(2*n+1) := by
      ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_right _ _)

theorem sixtyfour_dvd_nine_pow_sub_eight_mul_sub_one (n : ℕ) : (64 : ℤ) ∣ 9 ^ n - 8 * (n : ℤ) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨9*k+n, ?_⟩
    have h : (9:ℤ)^n = 64*k + 8*n + 1 := by linarith
    rw [pow_succ, h]
    push_cast
    ring

theorem nine_dvd_four_pow_add_fifteen_mul_sub_one (n : ℕ) : 9 ∣ 4 ^ n + 15 * n - 1 := by
  have h : ∀ n : ℕ, ∃ k, 4^n + 15*n = 9*k+1 := by
    intro n
    induction n with
    | zero => exact ⟨0, by norm_num⟩
    | succ m ih =>
      obtain ⟨k, hk⟩ := ih
      have hp : 0 < 4^m := by positivity
      refine ⟨4*k+2-5*m, ?_⟩
      rw [pow_succ]
      generalize 4^m = x at *
      omega
  obtain ⟨k, hk⟩ := h n
  refine ⟨k, ?_⟩
  generalize 4^n = x at *
  omega

theorem three_dvd_or_three_dvd_sq_sub_one (n : ℤ) : 3 ∣ n ∨ 3 ∣ n ^ 2 - 1 := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h
  · left
    omega
  · right
    obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
    subst hk
    exact ⟨3 * k ^ 2 + 2 * k, by ring⟩
  · right
    obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
    subst hk
    exact ⟨3 * k ^ 2 + 4 * k + 1, by ring⟩

theorem five_dvd_iff_last_digit (n : ℕ) : 5 ∣ n ↔ n % 10 = 0 ∨ n % 10 = 5 := by
  omega

theorem four_dvd_iff_four_dvd_mod_hundred (n : ℕ) : 4 ∣ n ↔ 4 ∣ n % 100 := by
  omega

theorem eight_dvd_iff_eight_dvd_mod_thousand (n : ℕ) : 8 ∣ n ↔ 8 ∣ n % 1000 := by
  omega

theorem gcd_self_succ_eq_one (n : ℕ) : Nat.gcd n (n + 1) = 1 := by
  have h1 : Nat.gcd n (n+1) ∣ n := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd n (n+1) ∣ n + 1 := Nat.gcd_dvd_right _ _
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h1).mp h2)

theorem gcd_self_add_two_dvd_two (n : ℕ) : Nat.gcd n (n + 2) ∣ 2 := by
  have h1 : Nat.gcd n (n + 2) ∣ n := Nat.gcd_dvd_left n (n + 2)
  have h2 : Nat.gcd n (n + 2) ∣ n + 2 := Nat.gcd_dvd_right n (n + 2)
  first
    | exact (Nat.dvd_add_right h1).mp h2
    | simpa using Nat.dvd_sub' h2 h1
    | simpa using Nat.dvd_sub h2 h1
    | omega

theorem gcd_consecutive_odd_eq_one (n : ℕ) : Nat.gcd (2 * n + 1) (2 * n + 3) = 1 := by
  obtain ⟨d, hd⟩ : ∃ d, d = Nat.gcd (2 * n + 1) (2 * n + 3) := ⟨_, rfl⟩
  rw [← hd]
  have h1 : d ∣ 2*n+1 := by rw [hd]; exact Nat.gcd_dvd_left _ _
  have h2 : d ∣ 2*n+3 := by rw [hd]; exact Nat.gcd_dvd_right _ _
  have h2' : d ∣ (2*n+1)+2 := by
    have e : 2*n+3 = (2*n+1)+2 := by omega
    rw [← e]; exact h2
  have h3 : d ∣ 2 := (Nat.dvd_add_right h1).mp h2'
  have h4 : d ≤ 2 := Nat.le_of_dvd (by norm_num) h3
  have h5 : 0 < d := by
    rw [hd]; exact Nat.gcd_pos_of_pos_left _ (by omega)
  interval_cases d
  · rfl
  · omega

theorem gcd_add_self_right_eq (a b : ℕ) : Nat.gcd (a + b) b = Nat.gcd a b := by
  first
    | exact Nat.gcd_add_self_left a b
    | simp
    | (apply Nat.dvd_antisymm
       · apply Nat.dvd_gcd
         · have h1 : Nat.gcd (a + b) b ∣ a + b := Nat.gcd_dvd_left _ _
           have h2 : Nat.gcd (a + b) b ∣ b := Nat.gcd_dvd_right _ _
           exact (Nat.dvd_add_left h2).mp h1
         · exact Nat.gcd_dvd_right _ _
       · apply Nat.dvd_gcd
         · exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
         · exact Nat.gcd_dvd_right _ _)

theorem gcd_add_mul_right_eq (a b k : ℕ) : Nat.gcd (a + k * b) b = Nat.gcd a b := by
  first
  | (rw [Nat.gcd_comm (a + k * b) b, Nat.gcd_add_mul_self b a k, Nat.gcd_comm])
  | simp
  | (apply Nat.dvd_antisymm
     · apply Nat.dvd_gcd
       · have h1 : Nat.gcd (a + k * b) b ∣ a + k * b := Nat.gcd_dvd_left _ _
         have h2 : Nat.gcd (a + k * b) b ∣ k * b := Dvd.dvd.mul_left (Nat.gcd_dvd_right _ _) k
         exact (Nat.dvd_add_left h2).mp h1
       · exact Nat.gcd_dvd_right _ _
     · apply Nat.dvd_gcd
       · exact dvd_add (Nat.gcd_dvd_left _ _) (Dvd.dvd.mul_left (Nat.gcd_dvd_right _ _) k)
       · exact Nat.gcd_dvd_right _ _)

theorem gcd_linear_forms_eq_one (n : ℕ) : Nat.gcd (3 * n + 2) (5 * n + 3) = 1 := by
  have h1 : Nat.gcd (3 * n + 2) (5 * n + 3) ∣ 3 * n + 2 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (3 * n + 2) (5 * n + 3) ∣ 5 * n + 3 := Nat.gcd_dvd_right _ _
  have h3 := Dvd.dvd.mul_left h1 5
  have h4 := Dvd.dvd.mul_left h2 3
  have e : 5 * (3 * n + 2) = 3 * (5 * n + 3) + 1 := by ring
  rw [e] at h3
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h4).mp h3)

theorem gcd_two_mul_add_one_self_eq_one (n : ℕ) : Nat.gcd (2 * n + 1) n = 1 := by
  have h1 : Nat.gcd (2*n+1) n ∣ 2*n+1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (2*n+1) n ∣ n := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (2*n+1) n ∣ 2*n := Dvd.dvd.mul_left h2 2
  have h4 : Nat.gcd (2*n+1) n ∣ 1 := (Nat.dvd_add_right h3).mp h1
  exact Nat.dvd_one.mp h4

theorem gcd_dvd_lcm_nat (a b : ℕ) : Nat.gcd a b ∣ Nat.lcm a b := by
  exact Nat.dvd_trans (Nat.gcd_dvd_left a b) (Nat.dvd_lcm_left a b)

theorem coprime_add_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a + b) (a * b) := by
  have g : Nat.gcd a b = 1 := Nat.Coprime.gcd_eq_one h
  have h1 : Nat.Coprime (a+b) a := by
    have hd1 : Nat.gcd (a+b) a ∣ a+b := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (a+b) a ∣ a := Nat.gcd_dvd_right _ _
    have hd3 : Nat.gcd (a+b) a ∣ b := (Nat.dvd_add_right hd2).mp hd1
    have h4 : Nat.gcd (a+b) a ∣ Nat.gcd a b := Nat.dvd_gcd hd2 hd3
    rw [g] at h4
    exact Nat.dvd_one.mp h4
  have h2 : Nat.Coprime (a+b) b := by
    have hd1 : Nat.gcd (a+b) b ∣ a+b := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (a+b) b ∣ b := Nat.gcd_dvd_right _ _
    have hd3 : Nat.gcd (a+b) b ∣ a := (Nat.dvd_add_left hd2).mp hd1
    have h4 : Nat.gcd (a+b) b ∣ Nat.gcd a b := Nat.dvd_gcd hd3 hd2
    rw [g] at h4
    exact Nat.dvd_one.mp h4
  exact Nat.Coprime.mul_right h1 h2

theorem gcd_sq_sq_eq_one_of_gcd_eq_one (a b : ℕ) (h : Nat.gcd a b = 1) : Nat.gcd (a ^ 2) (b ^ 2) = 1 := by
  exact Nat.Coprime.pow 2 2 h

theorem gcd_dvd_mul_gcd_mul_gcd (a b c : ℕ) : Nat.gcd a (b * c) ∣ Nat.gcd a b * Nat.gcd a c := by
  first
    | exact Nat.gcd_mul_dvd_mul_gcd a b c
    | exact gcd_mul_dvd_mul_gcd a b c

theorem coprime_div_gcd_div_gcd_nat (a b : ℕ) (h : 0 < Nat.gcd a b) : Nat.Coprime (a / Nat.gcd a b) (b / Nat.gcd a b) := by
  exact Nat.coprime_div_gcd_div_gcd h

theorem lcm_self_succ_eq_mul (n : ℕ) : Nat.lcm n (n + 1) = n * (n + 1) := by
  have h1 : Nat.gcd n (n+1) ∣ n := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd n (n+1) ∣ n+1 := Nat.gcd_dvd_right _ _
  have h : Nat.gcd n (n+1) ∣ 1 := by
    first
      | exact (Nat.dvd_add_right h1).mp h2
      | exact (Nat.dvd_add_iff_right h1).mpr h2
      | simpa using Nat.dvd_sub' h2 h1
      | simpa using Nat.dvd_sub h2 h1
  have hc : Nat.Coprime n (n+1) := Nat.dvd_one.mp h
  exact Nat.Coprime.lcm_eq_mul hc

theorem gcd_eq_lcm_iff_eq (a b : ℕ) : Nat.gcd a b = Nat.lcm a b ↔ a = b := by
  constructor
  · intro h
    have h1 : a ∣ Nat.gcd a b := by
      rw [h]; exact Nat.dvd_lcm_left a b
    have h2 : b ∣ Nat.gcd a b := by
      rw [h]; exact Nat.dvd_lcm_right a b
    have e1 : a = Nat.gcd a b := Nat.dvd_antisymm h1 (Nat.gcd_dvd_left a b)
    have e2 : b = Nat.gcd a b := Nat.dvd_antisymm h2 (Nat.gcd_dvd_right a b)
    exact e1.trans e2.symm
  · rintro rfl
    simp

theorem int_bezout_exists (a b : ℤ) : ∃ x y : ℤ, a * x + b * y = (Int.gcd a b : ℤ) := by
  exact ⟨Int.gcdA a b, Int.gcdB a b, (Int.gcd_eq_gcd_ab a b).symm⟩

theorem linear_diophantine_solvable_iff (a b c : ℤ) : (∃ x y : ℤ, a * x + b * y = c) ↔ (Int.gcd a b : ℤ) ∣ c := by
  constructor
  · rintro ⟨x, y, h⟩
    have h1 : (Int.gcd a b : ℤ) ∣ a := Int.gcd_dvd_left ..
    have h2 : (Int.gcd a b : ℤ) ∣ b := Int.gcd_dvd_right ..
    rw [← h]
    exact dvd_add (dvd_mul_of_dvd_left h1 x) (dvd_mul_of_dvd_left h2 y)
  · intro h
    obtain ⟨k, hk⟩ := h
    refine ⟨Int.gcdA a b * k, Int.gcdB a b * k, ?_⟩
    have e := Int.gcd_eq_gcd_ab a b
    rw [hk, e]
    ring

theorem int_gcd_add_sub_dvd_two (a b : ℤ) (h : Int.gcd a b = 1) : (Int.gcd (a + b) (a - b) : ℤ) ∣ 2 := by
  have hl : ((Int.gcd (a + b) (a - b) : ℕ) : ℤ) ∣ a + b := Int.gcd_dvd_left ..
  have hr : ((Int.gcd (a + b) (a - b) : ℕ) : ℤ) ∣ a - b := Int.gcd_dvd_right ..
  have h1 : ((Int.gcd (a + b) (a - b) : ℕ) : ℤ) ∣ 2 * a := by
    have := dvd_add hl hr
    have e : a + b + (a - b) = 2 * a := by ring
    rwa [e] at this
  have h2 : ((Int.gcd (a + b) (a - b) : ℕ) : ℤ) ∣ 2 * b := by
    have := dvd_sub hl hr
    have e : a + b - (a - b) = 2 * b := by ring
    rwa [e] at this
  have h3 : Int.gcd (a + b) (a - b) ∣ Int.gcd (2 * a) (2 * b) :=
    Int.dvd_gcd h1 h2
  have h4 : Int.gcd (2 * a) (2 * b) = 2 := by
    simp [Int.gcd_mul_left, h]
  rw [h4] at h3
  exact_mod_cast h3

theorem isCoprime_add_mul_of_isCoprime (a b : ℤ) (h : IsCoprime a b) : IsCoprime (a + b) (a * b) := by
  obtain ⟨u, v, huv⟩ := h
  have h1 : IsCoprime (a + b) a := ⟨v, u - v, by linear_combination huv⟩
  have h2 : IsCoprime (a + b) b := ⟨u, v - u, by linear_combination huv⟩
  exact h1.mul_right h2

theorem card_divisors_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : (Nat.divisors (a * b)).card = (Nat.divisors a).card * (Nat.divisors b).card := by
  first
    | exact Nat.Coprime.card_divisors_mul h
    | (have := (ArithmeticFunction.isMultiplicative_sigma (k := 0)).map_mul_of_coprime h
       simpa [ArithmeticFunction.sigma_zero_apply] using this)

theorem gcd_dvd_nat_sub (a b : ℕ) : Nat.gcd a b ∣ a - b := by
  have h1 := Nat.gcd_dvd_left a b
  have h2 := Nat.gcd_dvd_right a b
  by_cases h : b ≤ a
  · first
      | exact Nat.dvd_sub' h1 h2
      | exact Nat.dvd_sub h h1 h2
      | exact Nat.dvd_sub h1 h2
  · have : a - b = 0 := by omega
    rw [this]
    exact dvd_zero _

theorem odd_sq_modEq_one_mod_eight (a : ℤ) (h : Odd a) : Int.ModEq 8 (a ^ 2) 1 := by
  obtain ⟨k, hk⟩ := h
  subst hk
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · subst hm
    exact ⟨m * (2 * m + 1), by ring⟩
  · subst hm
    exact ⟨(2 * m + 1) * (m + 1), by ring⟩

theorem int_sq_mod_four (n : ℤ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  rcases Int.emod_two_eq_zero_or_one n with h | h
  · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    subst hk
    left
    have : (2 * k) ^ 2 = 4 * (k * k) := by ring
    rw [this]
    exact Int.mul_emod_right 4 (k * k)
  · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    subst hk
    right
    have : (2 * k + 1) ^ 2 = 1 + 4 * (k * k + k) := by ring
    rw [this]
    have h2 : (4 : ℤ) * (k * k + k) % 4 = 0 := Int.mul_emod_right 4 _
    omega

theorem int_sq_mod_three (n : ℤ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rw [pow_two, Int.mul_emod]
  rcases h with h | h | h <;> rw [h] <;> norm_num

theorem int_sq_mod_five (n : ℤ) : n ^ 2 % 5 = 0 ∨ n ^ 2 % 5 = 1 ∨ n ^ 2 % 5 = 4 := by
  have h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rw [pow_two, Int.mul_emod]
  rcases h with h | h | h | h | h <;> simp [h]

theorem int_sq_mod_eight (n : ℤ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  have h : n ^ 2 % 8 = ((n % 8) * (n % 8)) % 8 := by
    rw [pow_two, Int.mul_emod]
  have h8 : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
  generalize n ^ 2 = m at h ⊢
  rcases h8 with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] at h <;> omega

theorem int_sq_mod_seven_ne_three (x : ℤ) : x ^ 2 % 7 ≠ 3 := by
  have h : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
  rw [pow_two, Int.mul_emod]
  rcases h with h | h | h | h | h | h | h <;> rw [h] <;> norm_num

theorem nat_cube_mod_nine (n : ℕ) : n ^ 3 % 9 = 0 ∨ n ^ 3 % 9 = 1 ∨ n ^ 3 % 9 = 8 := by
  have h : n ^ 3 % 9 = (n % 9) ^ 3 % 9 := Nat.pow_mod n 3 9
  rw [h]
  have hk : n % 9 < 9 := Nat.mod_lt _ (by norm_num)
  generalize n % 9 = k at hk ⊢
  interval_cases k <;> simp

theorem int_fourth_pow_mod_sixteen (x : ℤ) : x ^ 4 % 16 = 0 ∨ x ^ 4 % 16 = 1 := by
  have h : x ^ 4 % 16 = (x % 16) ^ 4 % 16 := ((Int.mod_modEq x 16).symm.pow 4)
  have h0 : 0 ≤ x % 16 := Int.emod_nonneg _ (by norm_num)
  have h1 : x % 16 < 16 := Int.emod_lt_of_pos _ (by norm_num)
  rw [h]
  generalize x % 16 = r at h0 h1 ⊢
  interval_cases r <;> first | (norm_num) | decide | omega

theorem sum_two_squares_mod_four_ne_three (a b : ℤ) : (a ^ 2 + b ^ 2) % 4 ≠ 3 := by
  have key : ∀ x : ℤ, x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
    intro x
    have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases h with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]
  have hx := key a
  have hy := key b
  omega

theorem sum_two_squares_ne_four_mul_add_three (x y k : ℤ) : x ^ 2 + y ^ 2 ≠ 4 * k + 3 := by
  intro h
  have h3 : (x^2 + y^2) % 4 = 3 := by
    rw [h]; omega
  have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  have hy : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
  rcases hx with h1|h1|h1|h1 <;> rcases hy with h2|h2|h2|h2 <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, h1, h2] at h3

theorem sum_two_odd_squares_not_dvd_four (a b : ℤ) (ha : Odd a) (hb : Odd b) : ¬ 4 ∣ a ^ 2 + b ^ 2 := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  rintro ⟨k, hk⟩
  subst hm
  subst hn
  have h : 4*(m^2+m+n^2+n) + 2 = 4*k := by
    rw [← hk]; ring
  generalize m^2+m+n^2+n = c at h
  omega

theorem pythagorean_three_dvd_product (x y z : ℤ) (h : x ^ 2 + y ^ 2 = z ^ 2) : 3 ∣ x * y := by
  have key : ∀ a b c : ZMod 3, a^2 + b^2 = c^2 → a * b = 0 := by decide
  have h2 : ((x : ZMod 3))^2 + ((y : ZMod 3))^2 = ((z : ZMod 3))^2 := by
    exact_mod_cast congrArg (fun t : ℤ => (t : ZMod 3)) h
  have h3 := key _ _ _ h2
  have h4 : ((x * y : ℤ) : ZMod 3) = 0 := by
    push_cast
    exact h3
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x * y) 3).mp h4
  exact_mod_cast this

theorem seven_dvd_sum_squares_imp (x y : ℤ) (h : 7 ∣ x ^ 2 + y ^ 2) : 7 ∣ x ∧ 7 ∣ y := by
  have key : ∀ a b : ZMod 7, a^2 + b^2 = 0 → a = 0 ∧ b = 0 := by decide
  have h1 : (((x ^ 2 + y ^ 2 : ℤ)) : ZMod 7) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast h
  push_cast at h1
  obtain ⟨hx, hy⟩ := key _ _ h1
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx hy
  exact ⟨by exact_mod_cast hx, by exact_mod_cast hy⟩

theorem three_dvd_sum_squares_imp (a b : ℤ) (h : 3 ∣ a ^ 2 + b ^ 2) : 3 ∣ a ∧ 3 ∣ b := by
  have h' : (a ^ 2 + b ^ 2) % 3 = 0 := by omega
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, ha, hb] at h' <;>
    omega

theorem int_cube_modEq_self_mod_six (a : ℤ) : Int.ModEq 6 (a ^ 3) a := by
  unfold Int.ModEq
  have h : a % 6 = 0 ∨ a % 6 = 1 ∨ a % 6 = 2 ∨ a % 6 = 3 ∨ a % 6 = 4 ∨ a % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;> simp [pow_succ, Int.mul_emod, h]

theorem int_fifth_pow_modEq_self_mod_five (x : ℤ) : Int.ModEq 5 (x ^ 5) x := by
  have h1 : x ^ 5 ≡ (x % 5) ^ 5 [ZMOD 5] := ((Int.mod_modEq x 5).symm).pow 5
  have h2 : (x % 5) ^ 5 ≡ x % 5 [ZMOD 5] := by
    have h : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
    rcases h with h | h | h | h | h <;> rw [h] <;> first | decide | (simp [Int.ModEq]) | (norm_num [Int.ModEq])
  exact (h1.trans h2).trans (Int.mod_modEq x 5)

theorem two_pow_mod_seven (n : ℕ) : 2 ^ n % 7 = 1 ∨ 2 ^ n % 7 = 2 ∨ 2 ^ n % 7 = 4 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h | h <;> rw [h] <;> norm_num

theorem ten_pow_modEq_one_mod_nine (n : ℕ) : Nat.ModEq 9 (10 ^ n) 1 := by
  have h : Nat.ModEq 9 10 1 := by decide
  have := h.pow n
  rwa [one_pow] at this

theorem ten_pow_modEq_neg_one_pow_mod_eleven (n : ℕ) : Int.ModEq 11 ((10 : ℤ) ^ n) ((-1) ^ n) := by
  have h : (10 : ℤ) ≡ -1 [ZMOD 11] := by decide
  exact h.pow n

theorem fermat_little_modEq (p : ℕ) (hp : p.Prime) (a : ℕ) : Nat.ModEq p (a ^ p) a := by
  haveI := Fact.mk hp
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  exact ZMod.pow_card _

theorem wilson_factorial_neg_one_zmod (p : ℕ) (hp : p.Prime) : ((Nat.factorial (p - 1) : ℕ) : ZMod p) = -1 := by
  have := Fact.mk hp
  exact ZMod.wilsons_lemma p

theorem add_pow_prime_modEq (p : ℕ) (hp : p.Prime) (a b : ℕ) : Nat.ModEq p ((a + b) ^ p) (a ^ p + b ^ p) := by
  have := Fact.mk hp
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  first
    | exact add_pow_char (ZMod p) (a : ZMod p) (b : ZMod p)
    | exact add_pow_char (a : ZMod p) (b : ZMod p)
    | exact add_pow_char p (a : ZMod p) (b : ZMod p)
    | exact add_pow_char _ _ _
    | exact add_pow_char _ _

theorem chinese_remainder_exists (a b m n : ℕ) (h : Nat.Coprime m n) : ∃ x : ℕ, Nat.ModEq m x a ∧ Nat.ModEq n x b := by
  exact ⟨(Nat.chineseRemainder h a b).1, (Nat.chineseRemainder h a b).2⟩

theorem exists_inverse_mod_of_coprime (a n : ℕ) (h : Nat.Coprime a n) : ∃ b : ℕ, Nat.ModEq n (a * b) 1 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have ha : a = 1 := by simpa using h
    subst ha
    exact ⟨1, by simp [Nat.ModEq]⟩
  · haveI : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
    refine ⟨(((ZMod.unitOfCoprime a h)⁻¹ : (ZMod n)ˣ) : ZMod n).val, ?_⟩
    have h1 : ((ZMod.unitOfCoprime a h : (ZMod n)ˣ) : ZMod n) * (((ZMod.unitOfCoprime a h)⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := Units.mul_inv _
    rw [ZMod.coe_unitOfCoprime] at h1
    first
      | refine (ZMod.natCast_eq_natCast_iff _ _ _).1 ?_
      | refine (ZMod.eq_iff_modEq_nat n).1 ?_
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact h1

theorem linear_congruence_solvable_iff (a b n : ℤ) : (∃ x : ℤ, Int.ModEq n (a * x) b) ↔ (Int.gcd a n : ℤ) ∣ b := by
  constructor
  · rintro ⟨x, hx⟩
    have h := Int.modEq_iff_dvd.mp hx
    have h1 : (Int.gcd a n : ℤ) ∣ n := Int.gcd_dvd_right ..
    have h0 : (Int.gcd a n : ℤ) ∣ a := Int.gcd_dvd_left ..
    have h2 : (Int.gcd a n : ℤ) ∣ (b - a * x) + a * x :=
      dvd_add (h1.trans h) (Dvd.dvd.mul_right h0 x)
    rwa [sub_add_cancel] at h2
  · rintro ⟨k, hk⟩
    refine ⟨Int.gcdA a n * k, ?_⟩
    apply Int.modEq_iff_dvd.mpr
    have hg := Int.gcd_eq_gcd_ab a n
    refine ⟨Int.gcdB a n * k, ?_⟩
    rw [hk, hg]
    ring

theorem cancel_modEq_of_isCoprime (a b c n : ℤ) (hc : IsCoprime c n) (h : Int.ModEq n (c * a) (c * b)) : Int.ModEq n a b := by
  have h1 : n ∣ c * b - c * a := (Int.modEq_iff_dvd.mp h)
  rw [← mul_sub] at h1
  exact Int.modEq_iff_dvd.mpr (IsCoprime.dvd_of_dvd_mul_left hc.symm h1)

theorem sq_modEq_one_prime_cases (p : ℕ) (hp : p.Prime) (a : ℤ) (h : Int.ModEq (p : ℤ) (a ^ 2) 1) : Int.ModEq (p : ℤ) a 1 ∨ Int.ModEq (p : ℤ) a (-1) := by
  have h1 : (p : ℤ) ∣ a ^ 2 - 1 := Int.modEq_iff_dvd.mp h.symm
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h2 : (p : ℤ) ∣ (a - 1) * (a + 1) := by
    have : (a - 1) * (a + 1) = a ^ 2 - 1 := by ring
    rw [this]; exact h1
  rcases hpr.dvd_or_dvd h2 with h3 | h3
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

theorem neg_one_not_square_mod_prime_three_mod_four (p : ℕ) (hp : p.Prime) (h : p % 4 = 3) : ¬ ∃ x : ℤ, Int.ModEq (p : ℤ) (x ^ 2) (-1) := by
  rintro ⟨x, hx⟩
  haveI := Fact.mk hp
  have h1 := (ZMod.intCast_eq_intCast_iff (x ^ 2) (-1) p).2 hx
  push_cast at h1
  have h2 : IsSquare (-1 : ZMod p) := ⟨(x : ZMod p), by linear_combination -h1⟩
  exact (ZMod.exists_sq_eq_neg_one_iff.1 h2) h

theorem modEq_mul_iff_modEq_and_modEq_of_coprime (a b m n : ℕ) (h : Nat.Coprime m n) : Nat.ModEq (m * n) a b ↔ Nat.ModEq m a b ∧ Nat.ModEq n a b := by
  first
  | exact (Nat.modEq_and_modEq_iff_modEq_mul h).symm
  | constructor
    · intro hab
      exact ⟨Nat.ModEq.of_mul_right _ hab, Nat.ModEq.of_mul_left _ hab⟩
    · rintro ⟨h1, h2⟩
      rw [Nat.modEq_iff_dvd] at *
      have hc : IsCoprime (m:ℤ) (n:ℤ) := Nat.isCoprime_iff_coprime.mpr h
      have := hc.mul_dvd h1 h2
      push_cast
      exact this

theorem zmod_seven_cube_values (a : ZMod 7) : a ^ 3 = 0 ∨ a ^ 3 = 1 ∨ a ^ 3 = -1 := by
  first
    | (revert a; decide)
    | (fin_cases a <;> decide)

theorem zmod_five_fourth_pow_values (a : ZMod 5) : a ^ 4 = 0 ∨ a ^ 4 = 1 := by
  revert a
  decide

theorem zmod_eight_unit_sq_eq_one (x : ZMod 8) (h : IsUnit x) : x ^ 2 = 1 := by
  obtain ⟨u, rfl⟩ := h
  have key : ∀ x y : ZMod 8, x * y = 1 → x ^ 2 = 1 := by decide
  exact key _ (↑u⁻¹) (Units.mul_inv u)

theorem zmod_seven_pow_six_eq_one (a : ZMod 7) (h : a ≠ 0) : a ^ 6 = 1 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have := ZMod.pow_card_sub_one_eq_one h
  simpa using this

theorem prime_mod_six_of_five_le (p : ℕ) (hp : p.Prime) (h : 5 ≤ p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : p % 2 ≠ 0 := by
    intro h0
    have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 2 hd with h' | h'
    · omega
    · omega
  have h3 : p % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 3 hd with h' | h'
    · omega
    · omega
  omega

theorem prime_mod_four_of_two_lt (p : ℕ) (hp : p.Prime) (h : 2 < p) : p % 4 = 1 ∨ p % 4 = 3 := by
  have h2 : p % 2 = 1 := by
    by_contra hne
    have h0 : p % 2 = 0 := by omega
    have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 2 hd with h1 | h1
    · omega
    · omega
  omega

theorem prime_dvd_twelve (p : ℕ) (hp : p.Prime) (h : p ∣ 12) : p = 2 ∨ p = 3 := by
  have hle : p ≤ 12 := Nat.le_of_dvd (by norm_num) h
  interval_cases p <;> first | omega | (exfalso; norm_num at hp) | (exfalso; norm_num at h)

theorem prime_dvd_two_pow_eq_two (p n : ℕ) (hp : p.Prime) (h : p ∣ 2 ^ n) : p = 2 := by
  have h2 : p ∣ 2 := hp.dvd_of_dvd_pow h
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2

theorem prime_dvd_pow_imp_pow_dvd_pow (p a n : ℕ) (hp : p.Prime) (h : p ∣ a ^ n) : p ^ n ∣ a ^ n := by
  have h1 : p ∣ a := hp.dvd_of_dvd_pow h
  exact pow_dvd_pow_of_dvd h1 n

theorem prime_not_isSquare (p : ℕ) (hp : p.Prime) : ¬ IsSquare p := by
  rintro ⟨r, hr⟩
  have hd : r ∣ p := Dvd.intro r hr.symm
  have h2 := hp.two_le
  rcases hp.eq_one_or_self_of_dvd r hd with h1 | h1
  · rw [h1] at hr
    omega
  · rw [h1] at hr
    nlinarith

theorem prime_triple_p_add_two_add_four (p : ℕ) (h1 : p.Prime) (h2 : (p + 2).Prime) (h3 : (p + 4).Prime) : p = 3 := by
  have h : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h with h | h | h
  · have hd : 3 ∣ p := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h1).mp hd
    omega
  · have hd : 3 ∣ p + 2 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h2).mp hd
    have hp : p = 1 := by omega
    subst hp
    exact absurd h1 (by norm_num)
  · have hd : 3 ∣ p + 4 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h3).mp hd
    omega

end NumberTheory
