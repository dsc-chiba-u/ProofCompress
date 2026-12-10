import Mathlib

namespace Tiny

/-- 7^n - 1 is divisible by 6. -/
theorem six_dvd_seven_pow_sub_one (n : ℕ) : 6 ∣ 7 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    have h1 : 1 ≤ 7 ^ k := Nat.one_le_pow _ _ (by norm_num)
    refine ⟨7 * c + 1, ?_⟩
    rw [pow_succ]
    omega

/-- 5^n - 1 is divisible by 4. -/
theorem four_dvd_five_pow_sub_one (n : ℕ) : 4 ∣ 5 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    have h1 : 1 ≤ 5 ^ k := Nat.one_le_pow _ _ (by norm_num)
    refine ⟨5 * c + 1, ?_⟩
    rw [pow_succ]
    omega

/-- 11^n - 1 is divisible by 10. -/
theorem ten_dvd_eleven_pow_sub_one (n : ℕ) : 10 ∣ 11 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    have h1 : 1 ≤ 11 ^ k := Nat.one_le_pow _ _ (by norm_num)
    refine ⟨11 * c + 1, ?_⟩
    rw [pow_succ]
    omega

/-- A consequence of the base-7 case: 49^n - 1 is divisible by 6. -/
theorem six_dvd_fortynine_pow_sub_one (n : ℕ) : 6 ∣ 49 ^ n - 1 := by
  have h := six_dvd_seven_pow_sub_one (2 * n)
  rwa [pow_mul] at h

/-- An unrelated statement: the sum of the first n odd numbers is n^2. -/
theorem sum_odd_eq_sq (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

end Tiny
