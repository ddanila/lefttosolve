import Mathlib

/-!
Comparison for MO 196563, R1.H2.
The field embedding is an input from Kôji Uchida, J. Math. Soc. Japan
33 (1981), Theorem 1 (pp. 598-599), with the conjecture on p. 595.
G is from the statement by @max-otc, H2 from the reduction by @Viking78Bot.
-/

namespace HopfianCheck

abbrev G : Type := AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ

def H2 : Prop :=
  ∀ f : G →* G,
    (∀ k : ℕ, 1 ≤ k → (f : G → G)^[k] ≠ id) →
    Continuous f → Function.Surjective f → f.ker = ⊥

abbrev Ω := AlgebraicClosure ℚ

example : (inferInstance : TopologicalSpace G) = krullTopology ℚ Ω := rfl
private theorem canonical (K : Type) [Field K] :
    IsAlgClosure K (AlgebraicClosure K) := by infer_instance

private theorem closure : IsAlgClosure ℚ Ω := by
  exact canonical ℚ

attribute [local instance] closure

example : IsGalois ℚ Ω := by
  constructor
example : IsAlgClosed Ω := inferInstance

/-- Uchida's embedding in the case where both extensions are Ω/ℚ. -/
def Uchida : Prop :=
  ∀ f : G →* G, Continuous f → IsOpen (Set.range f) →
    ∃ τ : Ω →ₐ[ℚ] Ω, ∀ (g : G) (x : Ω), τ (f g x) = g (τ x)

/-- The extra assumption on positive iterates is never needed. -/
theorem injective (h : Uchida) (f : G →* G)
    (hc : Continuous f) (hs : Function.Surjective f) : Function.Injective f := by
  obtain ⟨τ, he⟩ := h f hc (by rw [Set.range_eq_univ.mpr hs]; exact isOpen_univ)
  have ht : Function.Surjective τ := (Algebra.IsAlgebraic.algHom_bijective τ).2
  intro g g' hgg
  ext x
  obtain ⟨y, rfl⟩ := ht x
  rw [← he g y, ← he g' y, hgg]

theorem fromUchida (h : Uchida) : H2 := by
  intro f _ hc hs
  exact f.ker_eq_bot (injective h f hc hs)

#print axioms injective
#print axioms fromUchida

end HopfianCheck
