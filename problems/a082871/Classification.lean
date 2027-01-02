import Edge
import Interior

-- Statement: @niclorusso, statements/oeis-a082871.lean
-- Final case split adapted from @physbuzz, reductions/oeis-a082871.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/tree/e8269de42aba850311f22961b68808c37f59456a
open FactorialSquares

namespace OMA.S_oeis_a082871

theorem main :
    {xy : ℕ × ℕ | xy.1 ≤ xy.2 ∧ IsSquare (xy.1.factorial + xy.2.factorial)} =
      {(0, 4), (0, 5), (0, 7), (1, 4), (1, 5), (1, 7), (2, 2), (4, 5)} := by
  ext ⟨x,y⟩
  change (x ≤ y ∧ IsSquare (x.factorial+y.factorial)) ↔ _
  constructor
  · rintro ⟨le,sq⟩
    by_cases hx : x ≤ 1
    · interval_cases x <;> simp only [Nat.factorial_zero,Nat.factorial_one] at sq <;>
        rcases edge y sq with rfl|rfl|rfl <;> decide
    rcases (interior x y (by omega) le).mp sq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq]
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide +kernel

end OMA.S_oeis_a082871

#print axioms FactorialSquares.large_prime
#print axioms FactorialSquares.long_gap
#print axioms FactorialSquares.weighted
#print axioms FactorialSquares.interior
#print axioms FactorialSquares.edge
#print axioms OMA.S_oeis_a082871.main
