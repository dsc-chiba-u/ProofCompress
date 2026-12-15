import Mathlib

namespace GoldG2

theorem sq_sum_identity {R : Type*} [CommSemiring R] (a b : R) :
    (a + 2 * b) ^ 2 + (2 * a + b) ^ 2 = 5 * (a ^ 2 + b ^ 2) + 8 * a * b := by
  ring

theorem sq_sum_nat (a b : ℕ) : (a + 2 * b) ^ 2 + (2 * a + b) ^ 2 = 5 * (a ^ 2 + b ^ 2) + 8 * a * b := by
  exact sq_sum_identity a b

theorem sq_sum_int (a b : ℤ) : (a + 2 * b) ^ 2 + (2 * a + b) ^ 2 = 5 * (a ^ 2 + b ^ 2) + 8 * a * b := by
  exact sq_sum_identity a b

theorem sq_sum_rat (a b : ℚ) : (a + 2 * b) ^ 2 + (2 * a + b) ^ 2 = 5 * (a ^ 2 + b ^ 2) + 8 * a * b := by
  exact sq_sum_identity a b

end GoldG2
