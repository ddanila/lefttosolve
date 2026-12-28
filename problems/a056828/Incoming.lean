import Mathlib

/-!
# An unrestricted successor in the second local check for A056828

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d477edf20517bfef4c9d45dabbaa07a3d5370890/reductions/oeis-a056828.R1.H1.R1.lean#L1665-L1673
-- Credit: @Cameron-Lyons for the reduction, the matrices and the line enumeration.

This checks the failure of one implication in the informal appendix.
It does not refute H2. The proof of the first local check already
discards the direction at the move prime.
-/

namespace A056828.Incoming
open Matrix

abbrev V := Fin 3 → ℤ
def L : ℤ := 14875492302093720
def q (x : V) := x 0 ^ 2 + x 1 ^ 2 + 5 * x 2 ^ 2
def dual (v x : V) := v 0 * x 0 + v 1 * x 1 + 5 * v 2 * x 2
def entry (m : ℤ) (x : V) : Prop :=
  (∀ i, x i % L = x i) ∧ q x % L = m % L ∧
  (∀ d : ℤ, 1 < d → d ∣ L → ¬ (∀ i, d ∣ x i)) ∧ ¬ 5 ∣ x 2

def M : Matrix (Fin 3) (Fin 3) ℤ := !![-4, -5, 20; 10, -4, 5; 1, 4, 6]
def src : V := ![15, 1, 17]
def exactImage : V := ![25, 21, 11]
def dst : V := ![1352317482008545, 21, 11]
def outLine : V := ![1, 4, 10]
def inLine : V := ![1, 3, 8]

theorem similarity (v : V) : q (M *ᵥ v) = 11^2 * q v := by
  simp [q, M, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem board :
    (0 ≤ (1671 : ℤ) ∧ 1671 < 15 * L ∧ (1671 : ℤ) % 8 = 7 ∧
      ¬ (5 : ℤ) ∣ 1671 ∧ (3 : ℤ) ∣ 1671 ∧ ¬ (9 : ℤ) ∣ 1671) ∧
    ((11 : ℤ) ∣ L ∧ ¬ (11 : ℤ)^2 ∣ L) ∧
    (∀ x ∈ ({src, dst} : Set V), entry 1671 x) := by
  refine ⟨by decide, by decide, ?_⟩
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · refine ⟨by decide, by decide, ?_, by decide⟩
    intro d hd _ h
    exact (not_le_of_gt hd) (Int.le_of_dvd (by decide : (0 : ℤ) < 1)
      (show d ∣ 1 from h 1))
  · refine ⟨by decide, by decide, ?_, by decide⟩
    intro d hd _ h
    have a : d ∣ (11 : ℤ) := h 2
    have b : d ∣ (21 : ℤ) := h 1
    have c : d ∣ 11 + 11 - 21 := dvd_sub (dvd_add a a) b
    exact (not_le_of_gt hd) (Int.le_of_dvd (by decide : (0 : ℤ) < 1)
      (show d ∣ 1 from c))

theorem move :
    (q outLine % 11 = 0 ∧ q inLine % 11 = 0) ∧
    (11 ∣ dual outLine src) ∧
    (∀ i j, M i j % 11 = (inLine i * M 0 j) % 11) ∧ M 0 0 % 11 ≠ 0 ∧
    (∀ i, (M *ᵥ src) i = 11 * exactImage i) ∧
    (∀ i, (M *ᵥ src) i % L = (11 * dst i) % L) ∧
    (11 ∣ dual inLine exactImage) ∧ dual inLine dst % 11 = 5 := by
  decide

/-- If the modulus contained a second copy of the move prime,
every admissible successor would agree with the exact image there. -/
theorem square_repairs {p n a b : ℤ} (hp : 0 < p) (h : p^2 ∣ n)
    (eq : (p * a) % n = (p * b) % n) : p ∣ b - a := by
  have div : p^2 ∣ p * (b - a) := by
    rw [mul_sub]
    exact h.trans (Int.modEq_iff_dvd.mp eq)
  rw [sq] at div
  exact (mul_dvd_mul_iff_left (show p ≠ 0 by omega)).mp div

#print axioms similarity
#print axioms board
#print axioms move
#print axioms square_repairs
end A056828.Incoming
