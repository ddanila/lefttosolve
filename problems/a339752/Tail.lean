import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

namespace A339752

def threshold : ℕ → ℕ
  | 0 => 0
  | k + 1 => 10 * (threshold k + 1)

def loss : ℕ → ℕ
  | 0 => 0
  | k + 1 => 10 * loss k + 19 * (k + 1)

/-- Iterating the contribution of the complete ten-number blocks gives
a linear lower bound. The lost incomplete blocks are covered by `loss`. -/
theorem digit_count_bound (C : ℕ → ℕ)
    (hC : ∀ n, 10 ≤ n → 10 * C (n / 10 - 1) + (n / 10 - 1) ≤ C n)
    (k n : ℕ) (hn : threshold k ≤ n) :
    k * n ≤ 10 * C n + loss k := by
  induction k generalizing n with
  | zero => simp [loss]
  | succ k ih =>
    let q := n / 10 - 1
    have hthreshold : 10 * (threshold k + 1) ≤ n := hn
    have hq : threshold k ≤ q := by dsimp [q]; omega
    have h10 : 10 ≤ n := by omega
    have hnq : n ≤ 10 * q + 19 := by dsimp [q]; omega
    have hl := ih q hq
    have hcn : 10 * C q + q ≤ C n := hC n h10
    calc
      (k + 1) * n ≤ (k + 1) * (10 * q + 19) := Nat.mul_le_mul_left _ hnq
      _ = 10 * (k * q + q) + 19 * (k + 1) := by ring
      _ ≤ 10 * C n + loss (k + 1) := by rw [loss]; omega

theorem digit_count_tail (C : ℕ → ℕ)
    (hC : ∀ n, 10 ≤ n → 10 * C (n / 10 - 1) + (n / 10 - 1) ≤ C n)
    (n : ℕ) (hn : 20000000000000 ≤ n) : n + 1 ≤ C n := by
  have ht : threshold 13 ≤ n :=
    (show threshold 13 ≤ 20000000000000 by decide).trans hn
  have hl := digit_count_bound C hC 13 n ht
  change 13 * n ≤ 10 * C n + 23456790123427 at hl
  omega

end A339752
