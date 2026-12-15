import Mathlib

namespace NumberTheory

theorem coprime_succ_two_mul (n : ℕ) : Nat.gcd (2 * n + 1) (n + 1) = 1 := by
  have h1 : Nat.gcd (2 * n + 1) (n + 1) ∣ 2 * n + 1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (2 * n + 1) (n + 1) ∣ n + 1 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (2 * n + 1) (n + 1) ∣ 2 * (n + 1) := Dvd.dvd.mul_left h2 2
  have h4 : 2 * (n + 1) = (2 * n + 1) + 1 := by ring
  rw [h4] at h3
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h1).mp h3)

theorem six_dvd_cube_sub_self (n : ℤ) : 6 ∣ n ^ 3 - n := by
  rw [Int.dvd_iff_emod_eq_zero]
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;> simp [h, pow_succ, Int.sub_emod, Int.mul_emod]

theorem sq_mod_four_zero_or_one (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [h, pow_succ, Nat.mul_mod]

theorem odd_pow_two_pow_dvd (n : ℤ) (h : Odd n) (k : ℕ) :
    2 ^ (k + 3) ∣ n ^ 2 ^ (k + 1) - 1 := by
  induction k with
  | zero =>
    obtain ⟨a, rfl⟩ := h
    convert mul_dvd_mul_left 4 (Int.even_mul_succ_self a).two_dvd using 1 <;> ring
  | succ k ih =>
    rw [pow_succ (2:ℕ), pow_mul, sq, mul_self_sub_one, pow_succ' (2:ℤ)]
    exact mul_dvd_mul (even_iff_two_dvd.1 h.pow.add_one) ih

theorem odd_sq_mod_eight (n : ℤ) (h : Odd n) : n ^ 2 % 8 = 1 := by
  have := odd_pow_two_pow_dvd n h 0
  norm_num at this
  omega

theorem prime_sq_dvd_sq_of_dvd_sq (p a : ℕ) (hp : p.Prime) (h : p ∣ a ^ 2) : p ^ 2 ∣ a ^ 2 := by
  have h1 : p ∣ a := hp.dvd_of_dvd_pow h
  exact pow_dvd_pow_of_dvd h1 2

theorem prime_mod_six_one_or_five (p : ℕ) (hp : p.Prime) (h : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := by
    intro hd
    have := (Nat.Prime.eq_one_or_self_of_dvd hp 2 hd)
    omega
  have h3 : ¬ 3 ∣ p := by
    intro hd
    have := (Nat.Prime.eq_one_or_self_of_dvd hp 3 hd)
    omega
  omega

theorem prime_triple_forces_three (p : ℕ) (h2 : p.Prime) (h4 : (p + 2).Prime) (h6 : (p + 4).Prime) : p = 3 := by
  have hp2 := h2.two_le
  have h : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h with h | h | h
  · have hd : 3 ∣ p := by omega
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h2).mp hd
    omega
  · have hd : 3 ∣ p + 2 := by omega
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h4).mp hd
    omega
  · have hd : 3 ∣ p + 4 := by omega
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h6).mp hd
    omega

theorem three_dvd_triple_product (n : ℕ) : 3 ∣ n * (n + 1) * (n + 2) := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h
  · have hd : 3 ∣ n := by omega
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hd _) _
  · have hd : 3 ∣ n + 2 := by omega
    exact Dvd.dvd.mul_left hd _
  · have hd : 3 ∣ n + 1 := by omega
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left hd _) _

theorem int_gcd_add_mul_self (a b k : ℤ) : Int.gcd a (b + k * a) = Int.gcd a b := by
  first
  | exact Int.gcd_add_mul_right_right a b k
  | (apply Nat.dvd_antisymm
     · have h1 : ((Int.gcd a (b + k * a) : ℕ) : ℤ) ∣ a := Int.gcd_dvd_left
       have h2 : ((Int.gcd a (b + k * a) : ℕ) : ℤ) ∣ b + k * a := Int.gcd_dvd_right
       have h3 : ((Int.gcd a (b + k * a) : ℕ) : ℤ) ∣ b := by
         have : ((Int.gcd a (b + k * a) : ℕ) : ℤ) ∣ k * a := Dvd.dvd.mul_left h1 k
         exact (dvd_add_left this).mp h2
       exact Int.natCast_dvd_natCast.mp (Int.dvd_gcd h1 h3)
     · have h1 : ((Int.gcd a b : ℕ) : ℤ) ∣ a := Int.gcd_dvd_left
       have h2 : ((Int.gcd a b : ℕ) : ℤ) ∣ b := Int.gcd_dvd_right
       have h3 : ((Int.gcd a b : ℕ) : ℤ) ∣ b + k * a :=
         dvd_add h2 (Dvd.dvd.mul_left h1 k)
       exact Int.natCast_dvd_natCast.mp (Int.dvd_gcd h1 h3))

theorem coprime_add_mul_of_coprime (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a + b) (a * b) := by
  have hg : Nat.gcd a b = 1 := Nat.Coprime.gcd_eq_one h
  have h1 : Nat.Coprime (a + b) a := by
    show Nat.gcd (a + b) a = 1
    have d1 : Nat.gcd (a + b) a ∣ a := Nat.gcd_dvd_right _ _
    have d2 : Nat.gcd (a + b) a ∣ a + b := Nat.gcd_dvd_left _ _
    have d3 : Nat.gcd (a + b) a ∣ b := (Nat.dvd_add_right d1).mp d2
    have d4 := Nat.dvd_gcd d1 d3
    rw [hg] at d4
    exact Nat.dvd_one.mp d4
  have h2 : Nat.Coprime (a + b) b := by
    show Nat.gcd (a + b) b = 1
    have d1 : Nat.gcd (a + b) b ∣ b := Nat.gcd_dvd_right _ _
    have d2 : Nat.gcd (a + b) b ∣ a + b := Nat.gcd_dvd_left _ _
    have d3 : Nat.gcd (a + b) b ∣ a := (Nat.dvd_add_left d1).mp d2
    have d4 := Nat.dvd_gcd d3 d1
    rw [hg] at d4
    exact Nat.dvd_one.mp d4
  exact Nat.Coprime.mul_right h1 h2

theorem gcd_two_pow_sub_one (m n : ℕ) : Nat.gcd (2 ^ m - 1) (2 ^ n - 1) = 2 ^ (Nat.gcd m n) - 1 := by
  first
  | exact Nat.pow_sub_one_gcd_pow_sub_one 2 m n
  | (induction m, n using Nat.gcd.induction with
     | H0 n => simp
     | H1 m n hm ih =>
       have hmod : 2 ^ m ≡ 1 [MOD 2 ^ m - 1] := by
         have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
         exact ((Nat.modEq_iff_dvd' h1).mpr dvd_rfl).symm
       have h2 : 2 ^ n ≡ 2 ^ (n % m) [MOD 2 ^ m - 1] := by
         conv_lhs => rw [← Nat.mod_add_div n m, pow_add, pow_mul]
         calc 2 ^ (n % m) * (2 ^ m) ^ (n / m) ≡ 2 ^ (n % m) * 1 ^ (n / m) [MOD 2 ^ m - 1] :=
               (hmod.pow _).mul_left _
           _ = 2 ^ (n % m) := by simp
       have h3 : 2 ^ n - 1 ≡ 2 ^ (n % m) - 1 [MOD 2 ^ m - 1] := by
         have a1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
         have a2 : 1 ≤ 2 ^ (n % m) := Nat.one_le_two_pow
         have e1 : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel a1
         have e2 : 2 ^ (n % m) - 1 + 1 = 2 ^ (n % m) := Nat.sub_add_cancel a2
         apply Nat.ModEq.add_right_cancel' 1
         rw [e1, e2]
         exact h2
       rw [Nat.gcd_rec m n, ← ih]
       rw [Nat.gcd_comm (2 ^ m - 1) (2 ^ n - 1)]
       exact h3.gcd_eq)

theorem chinese_remainder_exists (m n a b : ℕ) (h : Nat.Coprime m n) : ∃ x : ℕ, Nat.ModEq m x a ∧ Nat.ModEq n x b := by
  exact ⟨(Nat.chineseRemainder h a b).1, (Nat.chineseRemainder h a b).2⟩

theorem coprime_iff_bezout (a b : ℕ) : Nat.Coprime a b ↔ ∃ x y : ℤ, (a : ℤ) * x + (b : ℤ) * y = 1 := by
  constructor
  · intro h
    have h' : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr h
    obtain ⟨u, v, huv⟩ := h'
    exact ⟨u, v, by linarith⟩
  · rintro ⟨x, y, h⟩
    exact Nat.isCoprime_iff_coprime.mp ⟨x, y, by linarith⟩

theorem linear_congruence_solvable (a b : ℤ) (n : ℕ) (h : IsCoprime a (n : ℤ)) : ∃ x : ℤ, Int.ModEq n (a * x) b := by
  obtain ⟨u, v, huv⟩ := h
  refine ⟨u * b, ?_⟩
  rw [Int.modEq_iff_dvd]
  exact ⟨b * v, by linear_combination (-b) * huv⟩

theorem dvd_mul_pow_add_mul_pow (d A B p q : ℕ) (h : d ∣ A + B) (hpq : p ≡ q [MOD d]) (n : ℕ) :
    d ∣ A * p ^ n + B * q ^ n := by
  have e : A * p ^ n + B * q ^ n ≡ (A + B) * q ^ n [MOD d] := by
    rw [add_mul]; exact ((hpq.pow n).mul_left A).add_right _
  rw [← Nat.modEq_zero_iff_dvd] at h ⊢
  exact e.trans (by simpa using h.mul_right (q ^ n))

theorem seven_dvd_pow_expression (n : ℕ) : 7 ∣ 3 ^ (2 * n + 1) + 2 ^ (n + 2) := by
  convert dvd_mul_pow_add_mul_pow 7 3 (2 ^ 2) (3 ^ 2) 2 (by norm_num) (by norm_num [Nat.ModEq]) n using 1
  simp only [pow_add, pow_mul]
  ring

theorem one_thirty_three_dvd_pow_expression (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  convert dvd_mul_pow_add_mul_pow 133 (11 ^ 2) 12 11 (12 ^ 2) (by norm_num) (by norm_num [Nat.ModEq]) n using 1
  simp only [pow_add, pow_mul]
  ring

theorem prime_iff_two_divisors (n : ℕ) : n.Prime ↔ (Nat.divisors n).card = 2 := by
  first
  | exact Nat.prime_iff_card_divisors
  | exact?
  | (constructor
     · intro hp
       rw [Nat.Prime.divisors hp]
       exact Finset.card_pair hp.one_lt.ne
     · intro h
       obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp h
       have hn0 : n ≠ 0 := by
         rintro rfl
         simp at h
       have hn1 : n ≠ 1 := by
         rintro rfl
         simp at h
       rw [Nat.prime_def]
       refine ⟨by omega, ?_⟩
       intro m hm
       have h1 : 1 ∈ Nat.divisors n := Nat.mem_divisors.mpr ⟨one_dvd _, hn0⟩
       have h2 : n ∈ Nat.divisors n := Nat.mem_divisors.mpr ⟨dvd_rfl, hn0⟩
       have h3 : m ∈ Nat.divisors n := Nat.mem_divisors.mpr ⟨hm, hn0⟩
       rw [hs] at h1 h2 h3
       simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
       omega)

theorem sum_divisors_prime_pow (p k : ℕ) (hp : p.Prime) : ∑ d ∈ Nat.divisors (p ^ k), d = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  rw [Nat.divisors_prime_pow hp k, Finset.sum_map]
  rfl

theorem twenty_eight_is_perfect : ∑ d ∈ Nat.properDivisors 28, d = 28 := by
  decide

theorem totient_two_mul_of_odd (n : ℕ) (h : Odd n) : Nat.totient (2 * n) = Nat.totient n := by
  have hc : Nat.Coprime 2 n := by
    first
    | exact (Nat.coprime_two_left_iff_odd).mpr h
    | exact Nat.coprime_two_left.mpr h
    | exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
        have := Nat.odd_iff.mp h
        omega)
  rw [Nat.totient_mul hc, Nat.totient_two, one_mul]

theorem mul_dvd_of_coprime_of_dvd_of_dvd (a b c : ℕ) (h : Nat.Coprime a b) (ha : a ∣ c) (hb : b ∣ c) : a * b ∣ c := by
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd h ha hb

theorem gcd_eq_of_modeq (a b n : ℕ) (h : Nat.ModEq n a b) : Nat.gcd a n = Nat.gcd b n := by
  first
  | exact Nat.ModEq.gcd_eq h
  | exact (Nat.ModEq.gcd_eq h)
  | (have h' : a % n = b % n := h
     rw [Nat.gcd_comm a n, Nat.gcd_comm b n, Nat.gcd_rec n a, Nat.gcd_rec n b, h'])

theorem sum_two_squares_mod_four_ne_three (x y : ℤ) : (x ^ 2 + y ^ 2) % 4 ≠ 3 := by
  have key : ∀ x : ℤ, x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
    intro x
    have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases h with h | h | h | h <;> simp [h, pow_two, Int.mul_emod]
  have hx := key x
  have hy := key y
  omega

theorem no_solution_sq_sub_three_sq_eq_two (x y : ℤ) : x ^ 2 - 3 * y ^ 2 ≠ 2 := by
  have key : ∀ x : ℤ, x ^ 2 % 3 = 0 ∨ x ^ 2 % 3 = 1 := by
    intro x
    have h : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases h with h | h | h <;> simp [h, pow_two, Int.mul_emod]
  intro h
  have hx := key x
  clear key
  generalize x ^ 2 = a at *
  generalize y ^ 2 = b at *
  omega

theorem three_dvd_sum_squares_imp (a b : ℤ) (h : 3 ∣ a ^ 2 + b ^ 2) : 3 ∣ a ∧ 3 ∣ b := by
  have key : ∀ x : ℤ, (x % 3 = 0 ∧ x ^ 2 % 3 = 0) ∨ (x % 3 ≠ 0 ∧ x ^ 2 % 3 = 1) := by
    intro x
    have h : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases h with h | h | h <;> simp [h, pow_two, Int.mul_emod]
  have hx := key a
  have hy := key b
  clear key
  generalize a ^ 2 = A at *
  generalize b ^ 2 = B at *
  omega

theorem lcm_succ_eq_mul (n : ℕ) : Nat.lcm n (n + 1) = n * (n + 1) := by
  have hc : Nat.Coprime n (n + 1) := by
    show Nat.gcd n (n + 1) = 1
    have d1 : Nat.gcd n (n + 1) ∣ n := Nat.gcd_dvd_left _ _
    have d2 : Nat.gcd n (n + 1) ∣ n + 1 := Nat.gcd_dvd_right _ _
    exact Nat.dvd_one.mp ((Nat.dvd_add_right d1).mp d2)
  exact Nat.Coprime.lcm_eq_mul hc

theorem prime_exponent_of_prime_two_pow_sub_one (n : ℕ) (h : Nat.Prime (2 ^ n - 1)) : Nat.Prime n := by
  have hn1 : n ≠ 1 := by
    rintro rfl
    norm_num at h
  first
  | exact (Nat.prime_of_pow_sub_one_prime hn1 h).2
  | (have hn : 2 ≤ n := by
       by_contra hlt
       have : n = 0 ∨ n = 1 := by omega
       rcases this with rfl | rfl <;> norm_num at h
     rw [Nat.prime_def]
     refine ⟨hn, fun m hm => ?_⟩
     have hd : 2 ^ m - 1 ∣ 2 ^ n - 1 := by
       have := gcd_two_pow_sub_one m n
       rw [Nat.gcd_eq_left hm] at this
       rw [← this]
       exact Nat.gcd_dvd_right _ _
     have a1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
     have a2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
     rcases (Nat.dvd_prime h).mp hd with h1 | h1
     · left
       have h2 : 2 ^ m = 2 ^ 1 := by omega
       exact Nat.pow_right_injective (le_refl 2) h2
     · right
       have h2 : 2 ^ m = 2 ^ n := by omega
       exact Nat.pow_right_injective (le_refl 2) h2)

theorem odd_pow_four_mod_sixteen (n : ℤ) (h : Odd n) : n ^ 4 % 16 = 1 := by
  have := odd_pow_two_pow_dvd n h 1
  norm_num at this
  omega

theorem two_pow_prime_modeq_two (p : ℕ) (hp : p.Prime) : Nat.ModEq p (2 ^ p) 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h : ((2 ^ p : ℕ) : ZMod p) = ((2 : ℕ) : ZMod p) := by
    push_cast
    exact ZMod.pow_card 2
  first
  | exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h
  | exact (ZMod.eq_iff_modEq_nat p).mp h

end NumberTheory
