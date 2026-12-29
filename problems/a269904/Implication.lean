import Mathlib

/-!
Comparison for A269904, the progression step. This file takes Green and Tao,
Annals of Mathematics 167 (2008), Theorem 1.1, as an explicit input.
The proof of nondegeneracy and the integer interpretation are on page 524.
Source: https://annals.math.princeton.edu/wp-content/uploads/annals-v167-n2-p03.pdf
-/

namespace A269904Check

/-- An arithmetic progression of positive primes in the integers, in either order. -/
def Progressions : Prop :=
  ∀ L : ℕ, 1 ≤ L → ∃ a r : ℤ, r ≠ 0 ∧
    ∀ j : ℕ, j < L → ∃ p : ℕ, p.Prime ∧ (p : ℤ) = a + j * r

/-- The step in the reduction by @josephabickel. -/
def H2 : Prop :=
  ∀ L : ℕ, 6 < L → ∃ p d : ℕ, 0 < d ∧ ∀ k < L, (p + k * d).Prime

/-- Orient the progression, retaining even its first and last terms. -/
theorem fromProgressions (greenTao : Progressions) : H2 := by
  intro L hL
  obtain ⟨a, r, hr, h⟩ := greenTao L (by omega)
  rcases lt_or_gt_of_ne hr with hneg | hpos
  · obtain ⟨p, _, hp⟩ := h (L - 1) (by omega)
    refine ⟨p, (-r).toNat, by omega, ?_⟩
    intro k hk
    obtain ⟨q, hq, eq⟩ := h (L - 1 - k) (by omega)
    have hcast : ((L - 1 - k : ℕ) : ℤ) = (↑(L - 1 : ℕ) : ℤ) - k := by omega
    rw [hcast, sub_mul, ← add_sub_assoc, ← hp] at eq
    have key : p + k * (-r).toNat = q := by
      zify
      rw [Int.toNat_of_nonneg (by omega), eq]
      ring
    exact key.symm ▸ hq
  · obtain ⟨p, _, hp⟩ := h 0 (by omega)
    simp only [Nat.cast_zero, zero_mul, add_zero] at hp
    refine ⟨p, r.toNat, by omega, ?_⟩
    intro k hk
    obtain ⟨q, hq, eq⟩ := h k hk
    have key : p + k * r.toNat = q := by
      zify
      rw [Int.toNat_of_nonneg hpos.le, hp, eq]
    exact key.symm ▸ hq

/-- Seven is the first length on this side of the split. -/
theorem seven : ∀ k : ℕ, k < 7 → (7 + k * 150).Prime := by
  intro k hk
  interval_cases k <;> norm_num

end A269904Check
#print axioms A269904Check.fromProgressions
#print axioms A269904Check.seven
