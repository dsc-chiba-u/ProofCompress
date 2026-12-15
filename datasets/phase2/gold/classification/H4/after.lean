import Mathlib

namespace GoldH4

theorem nt_cases (i n : ℕ) :
    (i = 0 → 3 ∣ 4 ^ n + 2) ∧ (i = 1 → n < 2 ^ n) ∧ (i = 2 → 2 ∣ n * (n + 1)) := by
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
  · induction n with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      omega
  · exact Nat.lt_two_pow_self
  · rw [← even_iff_two_dvd, Nat.even_mul, Nat.even_iff, Nat.even_iff]
    omega

theorem three_dvd_four_pow_add_two (n : ℕ) : 3 ∣ 4 ^ n + 2 := by
  exact (nt_cases 0 n).1 rfl

theorem lt_two_pow_self (n : ℕ) : n < 2 ^ n := by
  exact (nt_cases 1 n).2.1 rfl

theorem two_dvd_mul_succ (n : ℕ) : 2 ∣ n * (n + 1) := by
  exact (nt_cases 2 n).2.2 rfl

end GoldH4
