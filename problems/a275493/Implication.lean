import OMAStatements.S_oeis_a275493
import Mathlib

/-!
OEIS A275493 (statement by @scipher888). The assumption in transfer is
the infinitude result in Damian Reda's Erdos470Paper1Answer.lean,
theorem erdos_470_ii at c598ee1d0e4e0f5975c49db808e818d5ccb89d43.
-/

namespace WeirdBelowTwo

open OMA.S_oeis_a275493

theorem sameWeird (n : ℕ) : IsWeird n ↔ Nat.Weird n := by
  constructor
  · rintro ⟨ha, hn⟩
    refine ⟨ha, ?_⟩
    rintro ⟨_, s, hs, he⟩
    exact hn s (Finset.mem_powerset.mpr hs) he
  · rintro ⟨ha, hn⟩
    exact ⟨ha, fun s hs he => hn ⟨ha.pos, s, Finset.mem_powerset.mp hs, he⟩⟩

theorem transfer
    (h : {n : ℕ | n.Weird ∧ ∀ d ∈ n.properDivisors, ¬ d.Weird}.Infinite) :
    type_of% @OMA.S_oeis_a275493.main := by
  simpa only [IsPrimitiveWeird, sameWeird] using h

#print axioms sameWeird
#print axioms transfer

end WeirdBelowTwo
