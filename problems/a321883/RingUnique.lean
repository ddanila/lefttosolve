import Mathlib.Algebra.Ring.Ext

/-!
The source and the site port use different witnesses for a commutative
ring transported along the same bijection. Its two laws determine it.
-/

namespace FiniteObstructionAudit

/-- Transferring addition and multiplication along an injection fixes
the entire commutative ring structure, including the casts. -/
theorem ring_unique {R S : Type*} [CommRing S] (f : R → S)
    (hf : Function.Injective f) (A B : CommRing R)
    (a₁ : letI := A
          ∀ x y, f (x + y) = f x + f y)
    (m₁ : letI := A
          ∀ x y, f (x * y) = f x * f y)
    (a₂ : letI := B
          ∀ x y, f (x + y) = f x + f y)
    (m₂ : letI := B
          ∀ x y, f (x * y) = f x * f y) :
    A = B := by
  apply CommRing.ext
  · exact funext fun x => funext fun y => hf ((a₁ x y).trans (a₂ x y).symm)
  · exact funext fun x => funext fun y => hf ((m₁ x y).trans (m₂ x y).symm)

#print axioms ring_unique

end FiniteObstructionAudit
