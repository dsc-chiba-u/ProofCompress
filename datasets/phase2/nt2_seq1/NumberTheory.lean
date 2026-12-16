import Mathlib

namespace NumberTheory

theorem six_dvd_mul_succ_two_mul_add_one (n : ℕ) : 6 ∣ n * (n + 1) * (2 * n + 1) := by
  apply Nat.dvd_of_mod_eq_zero
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]

theorem prime_of_sum_properDivisors_eq_one (n : ℕ) (h : ∑ d ∈ Nat.properDivisors n, d = 1) : Nat.Prime n := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp at h
  have hn1 : n ≠ 1 := by
    rintro rfl
    simp at h
  have h1 : 1 ∈ n.properDivisors := Nat.mem_properDivisors.2 ⟨one_dvd _, by omega⟩
  have hs : 1 + ∑ x ∈ n.properDivisors.erase 1, x = ∑ x ∈ n.properDivisors, x :=
    Finset.add_sum_erase n.properDivisors (fun d => d) h1
  have h0 : ∑ d ∈ n.properDivisors.erase 1, d = 0 := by omega
  rw [Finset.sum_eq_zero_iff] at h0
  rw [← Nat.properDivisors_eq_singleton_one_iff_prime]
  ext d
  simp only [Finset.mem_singleton]
  constructor
  · intro hd
    by_contra hne
    have h2 := h0 d (Finset.mem_erase.2 ⟨hne, hd⟩)
    have h3 := Nat.pos_of_mem_properDivisors hd
    omega
  · rintro rfl
    exact h1

theorem euler_one_sum_multiples_three_five : ∑ k ∈ (Finset.range 1000).filter (fun k => 3 ∣ k ∨ 5 ∣ k), k = 233168 := by
  decide +kernel

theorem prime_one_thousand_nine : Nat.Prime 1009 := by
  norm_num

theorem zmod_pow_eq_pow_mod_pred (p : ℕ) [Fact (Nat.Prime p)] (x : ZMod p) (hx : x ≠ 0) (n : ℕ) : x ^ n = x ^ (n % (p - 1)) := by
  have h : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx
  have e : x ^ n = (x ^ (p - 1)) ^ (n / (p - 1)) * x ^ (n % (p - 1)) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [e, h, one_pow, one_mul]

theorem prime_of_two_pow_sub_one_prime (n : ℕ) (h : Nat.Prime (2 ^ n - 1)) : Nat.Prime n := by
  have hn1 : n ≠ 1 := by
    rintro rfl
    norm_num at h
  exact (Nat.prime_of_pow_sub_one_prime hn1 h).2

theorem not_prime_euler_polynomial_forty : ¬ Nat.Prime (40 ^ 2 + 40 + 41) := by
  norm_num

theorem coprime_mul_add_one_left_nat (a b : ℕ) : Nat.Coprime (a * b + 1) a := by
  have h1 : Nat.gcd (a*b+1) a ∣ a*b+1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (a*b+1) a ∣ a*b := Dvd.dvd.mul_right (Nat.gcd_dvd_right _ _) b
  have h3 : Nat.gcd (a*b+1) a ∣ 1 := (Nat.dvd_add_right h2).mp h1
  exact Nat.dvd_one.mp h3

theorem factorial_ten_mod_eleven : Nat.factorial 10 % 11 = 10 := by
  decide +kernel

theorem exists_nat_prime_sum_two_squares (p : ℕ) (hp : Nat.Prime p) (h : p % 4 = 1) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  exact Nat.Prime.sq_add_sq (by omega)

theorem card_divisors_prime_pow_eq (p k : ℕ) (hp : Nat.Prime p) : (Nat.divisors (p ^ k)).card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

theorem exists_nat_four_seven_sum (n : ℕ) (h : 18 ≤ n) : ∃ a b : ℕ, 4 * a + 7 * b = n := by
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h
  · exact ⟨n / 4, 0, by omega⟩
  · exact ⟨(n - 21) / 4, 3, by omega⟩
  · exact ⟨(n - 14) / 4, 2, by omega⟩
  · exact ⟨(n - 7) / 4, 1, by omega⟩

theorem int_twentyfour_dvd_sq_sub_one_of_coprime_six (n : ℤ) (h2 : ¬ (2 : ℤ) ∣ n) (h3 : ¬ (3 : ℤ) ∣ n) : (24 : ℤ) ∣ n ^ 2 - 1 := by
  apply Int.dvd_of_emod_eq_zero
  have h : n % 24 = 0 ∨ n % 24 = 1 ∨ n % 24 = 2 ∨ n % 24 = 3 ∨ n % 24 = 4 ∨ n % 24 = 5 ∨ n % 24 = 6 ∨ n % 24 = 7 ∨ n % 24 = 8 ∨ n % 24 = 9 ∨ n % 24 = 10 ∨ n % 24 = 11 ∨ n % 24 = 12 ∨ n % 24 = 13 ∨ n % 24 = 14 ∨ n % 24 = 15 ∨ n % 24 = 16 ∨ n % 24 = 17 ∨ n % 24 = 18 ∨ n % 24 = 19 ∨ n % 24 = 20 ∨ n % 24 = 21 ∨ n % 24 = 22 ∨ n % 24 = 23 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    first
    | (exfalso; omega)
    | simp [pow_two, Int.sub_emod, Int.mul_emod, h]

theorem two_dvd_mul_mul_add_int (a b : ℤ) : (2 : ℤ) ∣ a * b * (a + b) := by
  rcases Int.even_or_odd' a with ⟨x, hx | hx⟩
  · exact ⟨x * b * (a + b), by subst hx; ring⟩
  · rcases Int.even_or_odd' b with ⟨y, hy | hy⟩
    · exact ⟨a * y * (a + b), by subst hy; ring⟩
    · exact ⟨a * b * (x + y + 1), by subst hx; subst hy; ring⟩

theorem no_rat_sq_eq_prime (p : ℕ) (hp : Nat.Prime p) : ¬ ∃ q : ℚ, q ^ 2 = (p : ℚ) := by
  rintro ⟨q, hq⟩
  have hirr := hp.irrational_sqrt
  have h : ((q:ℝ))^2 = (p:ℝ) := by exact_mod_cast hq
  exact hirr ⟨|q|, by rw [Rat.cast_abs, ← h, Real.sqrt_sq_eq_abs]⟩

theorem prime_triple_eq_three (p : ℕ) (h1 : Nat.Prime p) (h2 : Nat.Prime (p + 2)) (h3 : Nat.Prime (p + 4)) : p = 3 := by
  have h : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h with h | h | h
  · have hd : 3 ∣ p := by omega
    rcases h1.eq_one_or_self_of_dvd 3 hd with h' | h' <;> omega
  · have hd : 3 ∣ p + 2 := by omega
    have := h1.one_lt
    rcases h2.eq_one_or_self_of_dvd 3 hd with h' | h' <;> omega
  · have hd : 3 ∣ p + 4 := by omega
    have := h1.one_lt
    rcases h3.eq_one_or_self_of_dvd 3 hd with h' | h' <;> omega

theorem euler_theorem_modEq_nat (a n : ℕ) (h : Nat.Coprime a n) : a ^ Nat.totient n ≡ 1 [MOD n] := by
  exact Nat.ModEq.pow_totient h

theorem prime_dvd_two_pow_sub_two (p : ℕ) (hp : Nat.Prime p) : (p : ℤ) ∣ 2 ^ p - 2 := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have h : (((2 : ℤ) ^ p - 2 : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [ZMod.pow_card]
    exact sub_self _
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h

theorem primeFactors_threeSixty : Nat.primeFactors 360 = {2, 3, 5} := by
  have h2 : Nat.primeFactors (2^3) = {2} := Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two
  have h3 : Nat.primeFactors (3^2) = {3} := Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three
  have h5 : Nat.primeFactors 5 = {5} := Nat.Prime.primeFactors (by norm_num)
  have e1 : Nat.primeFactors (2^3*3^2*5) = Nat.primeFactors (2^3*3^2) ∪ Nat.primeFactors 5 :=
    Nat.primeFactors_mul (by norm_num) (by norm_num)
  have e2 : Nat.primeFactors (2^3*3^2) = Nat.primeFactors (2^3) ∪ Nat.primeFactors (3^2) :=
    Nat.primeFactors_mul (by norm_num) (by norm_num)
  have h : (360:ℕ) = 2^3*3^2*5 := by norm_num
  rw [h, e1, e2, h2, h3, h5]
  decide

theorem prime_dvd_choose_self_of_pos_lt (p k : ℕ) (hp : Nat.Prime p) (h0 : 0 < k) (hk : k < p) : p ∣ Nat.choose p k := by
  exact hp.dvd_choose_self h0.ne' hk

theorem dvd_133_eleven_twelve (n : ℕ) : 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    have e1 : 11 ^ (n + 1 + 2) = 11 * 11 ^ (n + 2) := by ring
    have e2 : 12 ^ (2 * (n + 1) + 1) = 144 * 12 ^ (2 * n + 1) := by ring
    refine ⟨11 * k + 12 ^ (2 * n + 1), ?_⟩
    rw [e1, e2]
    omega

theorem exists_prime_gt_modEq_one_nat (n k : ℕ) (hk : k ≠ 0) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≡ 1 [MOD k] := by
  first
  | exact Nat.exists_prime_gt_modEq_one n hk
  | exact Nat.exists_prime_gt_modEq_one k hk n

theorem prime_triple_ten_fourteen (p : ℕ) (h1 : Nat.Prime p) (h2 : Nat.Prime (p + 10)) (h3 : Nat.Prime (p + 14)) : p = 3 := by
  have h : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  have := h1.one_lt
  rcases h with h | h | h
  · have hd : 3 ∣ p := by omega
    rcases h1.eq_one_or_self_of_dvd 3 hd with h' | h' <;> omega
  · have hd : 3 ∣ p + 14 := by omega
    rcases h3.eq_one_or_self_of_dvd 3 hd with h' | h' <;> omega
  · have hd : 3 ∣ p + 10 := by omega
    rcases h2.eq_one_or_self_of_dvd 3 hd with h' | h' <;> omega

theorem gcd_three_mul_add_two_five_mul_add_three (n : ℕ) : Nat.gcd (3 * n + 2) (5 * n + 3) = 1 := by
  have h1 : Nat.gcd (3 * n + 2) (5 * n + 3) ∣ 3 * n + 2 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (3 * n + 2) (5 * n + 3) ∣ 5 * n + 3 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (3 * n + 2) (5 * n + 3) ∣ 5 * (3 * n + 2) := Dvd.dvd.mul_left h1 5
  have h4 : Nat.gcd (3 * n + 2) (5 * n + 3) ∣ 3 * (5 * n + 3) := Dvd.dvd.mul_left h2 3
  have e : 5 * (3 * n + 2) = 3 * (5 * n + 3) + 1 := by ring
  rw [e] at h3
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h4).mp h3)

theorem not_prime_cube_add_one (n : ℕ) (h : 2 ≤ n) : ¬ Nat.Prime (n ^ 3 + 1) := by
  intro hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hd : (m + 3) ∣ (m + 2) ^ 3 + 1 := ⟨m ^ 2 + 3 * m + 3, by ring⟩
  rcases hp.eq_one_or_self_of_dvd (m + 3) hd with h' | h'
  · omega
  · nlinarith [sq_nonneg m, Nat.zero_le (m ^ 3)]

theorem perfect_six : Nat.Perfect 6 := by
  unfold Nat.Perfect
  refine ⟨?_, by norm_num⟩
  first
  | decide
  | rfl
  | (have : Nat.properDivisors 6 = {1, 2, 3} := by decide
     rw [this]; rfl)
  | simp [Nat.properDivisors]

theorem prime_dvd_mul_prime_cases (p q r : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r) (h : p ∣ q * r) : p = q ∨ p = r := by
  rcases (Nat.Prime.dvd_mul hp).1 h with h' | h'
  · left
    exact (Nat.prime_dvd_prime_iff_eq hp hq).1 h'
  · right
    exact (Nat.prime_dvd_prime_iff_eq hp hr).1 h'

theorem prime_sq_mod_eight (p : ℕ) (hp : Nat.Prime p) (h : p ≠ 2) : p ^ 2 % 8 = 1 := by
  have h2 : ¬ 2 ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd 2 hd with h' | h'
    · omega
    · exact h h'.symm
  have ho : p % 2 = 1 := by omega
  have h8 : p % 8 = 0 ∨ p % 8 = 1 ∨ p % 8 = 2 ∨ p % 8 = 3 ∨ p % 8 = 4 ∨ p % 8 = 5 ∨ p % 8 = 6 ∨ p % 8 = 7 := by omega
  rcases h8 with h | h | h | h | h | h | h | h <;>
    first
    | (exfalso; omega)
    | simp [Nat.pow_mod, h]

theorem not_prime_two_pow_twentythree_sub_one : ¬ Nat.Prime (2 ^ 23 - 1) := by
  intro hp
  have hd : 47 ∣ 2 ^ 23 - 1 := ⟨178481, by norm_num⟩
  rcases hp.eq_one_or_self_of_dvd 47 hd with h | h <;> norm_num at h

theorem gcd_self_add_dvd_right_nat (n k : ℕ) : Nat.gcd n (n + k) ∣ k := by
  have h1 : Nat.gcd n (n + k) ∣ n := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd n (n + k) ∣ n + k := Nat.gcd_dvd_right _ _
  exact (Nat.dvd_add_right h1).mp h2

theorem zmod_exists_sq_neg_one_iff (p : ℕ) [Fact (Nat.Prime p)] : (∃ x : ZMod p, x ^ 2 = -1) ↔ p % 4 ≠ 3 := by
  refine Iff.trans ?_ ZMod.exists_sq_eq_neg_one_iff
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, by rw [← hx]; ring⟩
  · rintro ⟨r, hr⟩
    exact ⟨r, by rw [hr]; ring⟩

end NumberTheory
