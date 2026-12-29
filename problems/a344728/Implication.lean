import OfficialTarget
import OMAReductions.R_oeis_a344728_R1
import OMAReductions.R_oeis_a344728_R2

/-!
Comparison with Robert Leshner's all-orientations theorem of 29 November 2026.
The author's OfficialTarget uses the type of the original project statement.
Source: https://github.com/lefttosolve2/open-math-agents/pull/98445
The present R1 is by @albertpotter2300 via @science-prince.
Source: https://github.com/lefttosolve2/open-math-agents/pull/360682
R2 and the natural-number form of the all-true count are by @kkvirani.
Source: https://github.com/lefttosolve2/open-math-agents/pull/397835
-/

namespace A344728Check

open TypeDTilting.Cross

/-- Two orientations at the same rank give the same rational formula. -/
theorem orientation : OMA.R_oeis_a344728_R2.H1 := by
  intro f hf o o'
  apply Nat.cast_injective (R := ℚ)
  exact (OMA.solution f hf o).trans (OMA.solution f hf o').symm

/-- Clear the denominators without any restrictions on the fork or the tail. -/
theorem polynomial (f : ℕ) (hf : 0 < f) (o : ℕ → Bool) :
    2 * (2 * f + 1) * (f + 2) * (f + 3) * Nat.card (LinearIntervals (f := f) o) =
      Nat.centralBinom (f + 1) * (f * (9 * f ^ 3 + 42 * f ^ 2 + 62 * f + 31)) := by
  have hc := OMA.solution f hf o
  dsimp only at hc
  rw [show f + 2 - 1 = f + 1 by omega] at hc
  apply Nat.cast_injective (R := ℚ)
  push_cast at hc ⊢
  rw [hc]
  have h : (0 : ℚ) < f := by exact_mod_cast hf
  rw [show (16 : ℚ) * (f + 2) - 24 = 8 * (2 * (f : ℚ) + 1) by ring]
  field_simp
  ring

theorem allTrue : OMA.R_oeis_a344728_R2.H2 :=
  fun f hf => polynomial f hf (fun _ => true)

/-- The live R1 distinguishes aligned and opposed forks. -/
theorem aligned : OMA.R_oeis_a344728_R1.H1 :=
  fun f hf o _ _ => polynomial f hf o

theorem opposed : OMA.R_oeis_a344728_R1.H2 :=
  fun f hf o _ _ => polynomial f hf o

theorem roundTripR1 : type_of% @OMA.S_oeis_a344728.main :=
  OMA.R_oeis_a344728_R1.main aligned opposed

/-- Verify the direction back to the original project statement as well. -/
theorem roundTrip : type_of% @OMA.S_oeis_a344728.main :=
  OMA.R_oeis_a344728_R2.main orientation allTrue

#print axioms orientation
#print axioms polynomial
#print axioms aligned
#print axioms opposed
#print axioms roundTripR1
#print axioms allTrue
#print axioms roundTrip

end A344728Check
