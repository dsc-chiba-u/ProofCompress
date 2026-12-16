import Mathlib

namespace FiniteSums

theorem geom_sum_scaled_mul_one_sub {R : Type*} [CommRing R] (a r : R) (n : ℕ) :
    (∑ i ∈ Finset.range n, a * r ^ i) * (1 - r) = a * (1 - r ^ n) := by
  rw [← Finset.mul_sum, mul_assoc, geom_sum_mul_neg]

theorem geom_sum_mul_one_sub (a r : ℝ) (n : ℕ) : (∑ i ∈ Finset.range n, a * r ^ i) * (1 - r) = a * (1 - r ^ n) := geom_sum_scaled_mul_one_sub a r n

theorem recurrence_factorial (a : ℕ → ℕ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = (n + 1) * a n) (n : ℕ) : a n = Nat.factorial n := by
  induction n <;> simp [*, Nat.factorial_succ]

theorem sum_sqrt_telescoping (n : ℕ) : ∑ i ∈ Finset.range n, (Real.sqrt ((i : ℝ) + 1) - Real.sqrt (i : ℝ)) = Real.sqrt (n : ℝ) := by simpa using Finset.sum_range_sub (fun i : ℕ => Real.sqrt i) n

theorem geom_sum_four_nat (n : ℕ) : 3 * ∑ i ∈ Finset.range n, 4 ^ i + 1 = 4 ^ n := by
  induction n <;> simp [Finset.sum_range_succ, pow_succ] <;> linarith

theorem geom_sum_even_powers_mul (x : ℝ) (n : ℕ) : (∑ i ∈ Finset.range n, x ^ (2 * i)) * (1 - x ^ 2) = 1 - x ^ (2 * n) := by simpa only [pow_mul] using geom_sum_mul_neg (x ^ 2) n

theorem alternating_sum_odd_length (n : ℕ) : ∑ i ∈ Finset.range (2 * n + 1), ((-1 : ℤ) ^ i) = 1 := by simp [neg_one_geom_sum, Nat.even_add_one]

theorem tendsto_geom_sum_half : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i) Filter.atTop (nhds 2) := hasSum_geometric_two.tendsto_sum_nat

theorem nine_dvd_four_pow_add_fifteen_mul_sub_one (n : ℕ) : (9 : ℤ) ∣ 4 ^ n + 15 * (n : ℤ) - 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    push_cast
    omega

theorem sum_choose_add_diagonal (m n : ℕ) : ∑ i ∈ Finset.range (n + 1), Nat.choose (m + i) i = Nat.choose (m + n + 1) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, ← add_assoc, Nat.choose_succ_succ (m+n+1) n]

theorem fib_sq_add_mul (n : ℕ) : Nat.fib (n + 2) ^ 2 = Nat.fib (n + 1) ^ 2 + Nat.fib n * Nat.fib (n + 3) := by
  simp [Nat.fib_add_two]
  ring

theorem recurrence_r_pow_sub_one_general (a : ℕ → ℝ) (p r : ℝ) (h0 : a 0 = 0) (h1 : a 1 = r - 1) (h : ∀ n, a (n + 2) = p * a (n + 1) - r * a n) (hp : p = r + 1) (n : ℕ) : a n = r ^ n - 1 ∧ a (n+1) = r ^ (n+1) - 1 := by
  induction n with
  | zero => simp [*]
  | succ k ih => exact ⟨ih.2, by rw [h k, ih.1, ih.2, hp]; ring⟩

theorem recurrence_two_pow_sub_one (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h : ∀ n, a (n + 2) = 3 * a (n + 1) - 2 * a n) (n : ℕ) : a n = 2 ^ n - 1 := (recurrence_r_pow_sub_one_general a 3 2 h0 (by norm_num [h1]) h (by norm_num) n).1

theorem recurrence_inv_two_sub (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = 1 / (2 - a n)) (n : ℕ) : a n = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have hn : (n:ℝ) + 1 ≠ 0 := by positivity
    rw [h, ih, show (2:ℝ) - n/(n+1) = (n+2)/(n+1) by field_simp; ring, one_div_div]
    push_cast
    ring

theorem fib_add_four_add_fib (n : ℕ) : Nat.fib (n + 4) + Nat.fib n = 3 * Nat.fib (n + 2) := by
  have : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
  have : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  omega

theorem sum_Icc_cubes_closed_form (n : ℕ) : 4 * ∑ i ∈ Finset.Icc 1 n, i ^ 3 = n ^ 2 * (n + 1) ^ 2 := by
  induction n <;> simp_all [Finset.sum_Icc_succ_top, mul_add] <;> ring

theorem recurrence_second_order_three_pow_sub_one (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 2) (h : ∀ n, a (n + 2) = 4 * a (n + 1) - 3 * a n) (n : ℕ) : a n = 3 ^ n - 1 := (recurrence_r_pow_sub_one_general a 4 3 h0 (by norm_num [h1]) h (by norm_num) n).1

theorem sixty_four_dvd_nine_pow_sub_linear (n : ℕ) : (64 : ℤ) ∣ 9 ^ n - 8 * (n : ℤ) - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨9*m + k, by push_cast; linear_combination 9 * hm⟩

theorem six_dvd_triple_consecutive_product (n : ℤ) : (6 : ℤ) ∣ n * (n + 1) * (n + 2) := by
  apply Int.dvd_of_emod_eq_zero
  rcases (by omega : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5) with h | h | h | h | h | h <;> simp [Int.mul_emod, Int.add_emod, h]

theorem sum_mod_two_range (n : ℕ) : ∑ i ∈ Finset.range n, i % 2 = n / 2 := by
  induction n <;> simp_all [Finset.sum_range_succ] <;> omega

theorem sum_arith_nat_two_mul (a d n : ℕ) : 2 * ∑ i ∈ Finset.range n, (a + d * i) + d * n = n * (2 * a + d * n) := by
  induction n <;> simp [Finset.sum_range_succ] <;> nlinarith

theorem recurrence_double_root_general (a : ℕ → ℝ) (p : ℝ) (h : ∀ n, a (n + 2) = 2 * p * a (n + 1) - p ^ 2 * a n) (n : ℕ) : p * a n = p ^ n * (p * a 0 + (n : ℝ) * (a 1 - p * a 0)) := by
  have key : ∀ n : ℕ, p * a n = p ^ n * (p * a 0 + (n : ℝ) * (a 1 - p * a 0)) ∧
      p * a (n + 1) = p ^ (n + 1) * (p * a 0 + ((n + 1 : ℕ) : ℝ) * (a 1 - p * a 0)) := by
    intro n
    induction n with
    | zero => constructor <;> simp <;> ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      push_cast at *
      linear_combination p * (h k : a (k + 1 + 1) = _) + 2 * p * ih.2 - p ^ 2 * ih.1
  exact (key n).1

theorem recurrence_ratio_inv_succ (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = ((n : ℝ) + 1) / ((n : ℝ) + 2) * a n) (n : ℕ) : a n = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih]
    push_cast
    field_simp
    ring

theorem hasSum_geometric_recurrence (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ n, a (n + 1) = r * a n) : HasSum a (a 0 / (1 - r)) := by
  convert (hasSum_geometric_of_abs_lt_one hr).mul_left (a 0) using 1
  exacts [funext fun n => by induction n with | zero => simp | succ n ih => rw [h, ih]; ring, div_eq_mul_inv _ _]

theorem tsum_geometric_sequence (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ n, a (n + 1) = r * a n) : ∑' n : ℕ, a n = a 0 / (1 - r) := (hasSum_geometric_recurrence a r hr h).tsum_eq

theorem telescope_general {M : Type*} [AddCommGroup M] (f : ℕ → M) (n : ℕ) :
    ∑ i ∈ Finset.range n, (f (i + 1) - f i) = f n - f 0 := Finset.sum_range_sub f n

theorem tendsto_telescoping_inv_sub_inv : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2))) Filter.atTop (nhds 1) := by
  have h2 := (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at h2
  refine h2.congr fun n => ?_
  convert (telescope_general (fun k : ℕ => -(1 / ((k : ℝ) + 1))) n).symm using 1
  · push_cast; ring
  · exact Finset.sum_congr rfl fun i _ => by push_cast; ring

theorem recurrence_harmonic_sum (a : ℕ → ℝ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + 1 / ((n : ℝ) + 1)) (n : ℕ) : a n = ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) := by
  induction n <;> simp_all [Finset.sum_range_succ]

theorem sum_range_reflect_sub_nat (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), (n - i) = n * (n + 1) := by
  have h := Finset.sum_range_reflect (fun i => i) (n+1)
  simp only [Nat.add_sub_cancel] at h
  rw [h, mul_comm, Finset.sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]

theorem alternating_sum_succ_range_two_mul (n : ℕ) : ∑ i ∈ Finset.range (2 * n), ((-1 : ℤ) ^ i * ((i : ℤ) + 1)) = -(n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, pow_succ, pow_mul]
    push_cast
    ring

theorem summable_geometric_recurrence (a : ℕ → ℝ) (r : ℝ) (hr : |r| < 1) (h : ∀ n, a (n + 1) = r * a n) : Summable a := (hasSum_geometric_recurrence a r hr h).summable

theorem arithmetic_sequence_injective (a : ℕ → ℝ) (d : ℝ) (hd : d ≠ 0) (h : ∀ n, a (n + 1) = a n + d) : Function.Injective a := by
  have hf : ∀ n : ℕ, a n = a 0 + n * d := fun n => by
    induction n <;> simp [h, *] <;> ring
  intro m n hmn
  rw [hf m, hf n] at hmn
  simpa [hd] using hmn

theorem recurrence_add_succ_cube (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = a n + (n + 1) ^ 3) (n : ℕ) : 4 * a n = n ^ 2 * (n + 1) ^ 2 := by
  induction n with
  | zero => simp [h0]
  | succ k ih => rw [h k]; nlinarith

theorem recurrence_div_succ_factorial (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = a n / ((n : ℝ) + 1)) (n : ℕ) : a n * (Nat.factorial n : ℝ) = a 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h, Nat.factorial_succ, Nat.cast_mul, ← ih]
    push_cast
    field_simp

theorem tsum_succ_mul_geometric_half : ∑' n : ℕ, ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n = 4 := by
  have := (hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs, abs_lt]; norm_num : ‖(1/2:ℝ)‖ < 1)).add (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  convert this.tsum_eq using 3 <;> ring

end FiniteSums
