import Mathlib

open scoped BigOperators

namespace A228947

theorem local_sum_mod_eight (p : ZMod 8) (hp : p ^ 2 = 1) (a : ℕ) :
    (∑ j ∈ Finset.range (2 * a + 1), p ^ j) = 1 + (a : ZMod 8) * (1 + p) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have heven : p ^ (2 * a) = 1 := by rw [pow_mul, hp, one_pow]
    have hodd : p ^ (2 * a + 1) = p := by simp [pow_succ, heven]
    have hnext : p ^ (2 * a + 2) = 1 := by rw [pow_add, heven, hp, one_mul]
    rw [show 2 * (a + 1) + 1 = (2 * a + 1) + 1 + 1 by omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, hodd, hnext]
    push_cast
    ring

end A228947
