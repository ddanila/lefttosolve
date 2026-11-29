import Statement
import Mathlib.Tactic

namespace A324274

open OMA.S_oeis_a324274

private def triangular (n : ℕ) : ℕ := n * (n + 1) / 2

private theorem triangular_succ (n : ℕ) :
    triangular (n + 1) = triangular n + (n + 1) := by
  unfold triangular
  have he : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
  rw [he]
  omega

private theorem triangular_mono : Monotone triangular :=
  monotone_nat_of_le_succ fun n => by rw [triangular_succ]; omega

private theorem triangular_four (n : ℕ) :
    triangular (n + 4) = triangular n + 4 * n + 10 := by
  rw [show n + 4 = n + 1 + 1 + 1 + 1 by omega]
  simp only [triangular_succ]
  omega

theorem triangular_parity (n : ℕ) :
    triangular n % 2 = if n % 4 = 1 ∨ n % 4 = 2 then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 4
    · interval_cases n <;> decide
    · have hsub := ih (n - 4) (by omega)
      have he : triangular n = triangular (n - 4) + 4 * (n - 4) + 10 := by
        conv_lhs => rw [show n = n - 4 + 4 by omega, triangular_four]
      rw [he]
      have hmod : (n - 4) % 4 = n % 4 := by omega
      rw [hmod] at hsub
      omega

theorem label_parity (x y : ℕ) :
    label (x, y) % 2 =
      ((if (x + y) % 4 = 1 ∨ (x + y) % 4 = 2 then 1 else 0) + y + 1) % 2 := by
  change (triangular (x + y) + y + 1) % 2 = _
  rw [← triangular_parity]
  omega

theorem label_lt_of_diagonal_lt (p q : Square) (h : p.1 + p.2 < q.1 + q.2) :
    label p < label q := by
  change triangular (p.1 + p.2) + p.2 + 1 < triangular (q.1 + q.2) + q.2 + 1
  have hmono := triangular_mono (show p.1 + p.2 + 1 ≤ q.1 + q.2 by omega)
  rw [triangular_succ] at hmono
  omega

theorem label_lt_of_row_lt (p q : Square)
    (hdiag : p.1 + p.2 = q.1 + q.2) (hrow : p.2 < q.2) :
    label p < label q := by
  change triangular (p.1 + p.2) + p.2 + 1 < triangular (q.1 + q.2) + q.2 + 1
  rw [hdiag]
  omega

theorem parity_right (x y : ℕ) :
    label (x + 1, y) % 2 = (label (x, y) + x + y + 1) % 2 := by
  change (triangular (x + 1 + y) + y + 1) % 2 = _
  rw [show x + 1 + y = x + y + 1 by omega, triangular_succ]
  change _ = (triangular (x + y) + y + 1 + x + y + 1) % 2
  omega

theorem parity_down (x y : ℕ) :
    label (x, y + 1) % 2 = (label (x, y) + x + y) % 2 := by
  change (triangular (x + (y + 1)) + (y + 1) + 1) % 2 = _
  rw [show x + (y + 1) = x + y + 1 by omega, triangular_succ]
  change _ = (triangular (x + y) + y + 1 + x + y) % 2
  omega

theorem parity_right_two (x y : ℕ) :
    label (x + 2, y) % 2 ≠ label (x, y) % 2 := by
  rw [show x + 2 = x + 1 + 1 by omega, parity_right]
  have h := parity_right x y
  omega

theorem parity_down_two (x y : ℕ) :
    label (x, y + 2) % 2 ≠ label (x, y) % 2 := by
  rw [show y + 2 = y + 1 + 1 by omega, parity_down]
  have h := parity_down x y
  omega

end A324274
