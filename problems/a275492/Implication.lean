import OMAStatements.S_oeis_a275492
import Mathlib

/-!
OEIS A275492. The assumption in transfer is
the infinitude result in Damian Reda's Erdos470Paper1Answer.lean,
theorem erdos_470_ii at c598ee1d0e4e0f5975c49db808e818d5ccb89d43.
-/

namespace WeirdDecimalInterval

open OMA.S_oeis_a275492

theorem sameWeird (n : ℕ) : IsWeird n ↔ Nat.Weird n := by
  constructor
  · rintro ⟨ha, hn⟩
    refine ⟨ha, ?_⟩
    rintro ⟨_, s, hs, he⟩
    exact hn ⟨s, hs, he⟩
  · rintro ⟨ha, hn⟩
    exact ⟨ha, fun hs => hn ⟨ha.pos, hs⟩⟩

theorem transfer
    (h : {n : ℕ | n.Weird ∧ ∀ d ∈ n.properDivisors, ¬ d.Weird}.Infinite) :
    type_of% @OMA.S_oeis_a275492.main := by
  simpa only [IsPrimitiveWeird, sameWeird] using h

#print axioms sameWeird
#print axioms transfer

end WeirdDecimalInterval
