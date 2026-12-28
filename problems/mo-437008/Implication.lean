import Mathlib

/-!
# Automorphic Banach spaces

Source: https://mathoverflow.net/questions/437008/automorphic-banach-spaces
Credit: @ihor-sokoliuk

The question is attributed to Anatolij Plichko in the Lviv Scottish Book,
volume 3, page 39. As the author clarifies in the comments, an automorphism
of a subspace has that same subspace as both its domain and its range.
Infinite codimension means the quotient is infinite dimensional. On the
discrete space of natural numbers, vanishing at infinity means tending to
zero, so the continuous functions vanishing at infinity give the usual c₀.
The scalar field parameter includes both the real and complex readings.
-/

open scoped ZeroAtInfty

namespace OMA.S_mo_437008

/-- Every automorphism of a closed subspace of infinite codimension
extends to an automorphism of the ambient space. -/
def ExtendsSubspaceAutomorphisms (𝕜 : Type*) [RCLike 𝕜]
    (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∀ Y : Submodule 𝕜 X, IsClosed (Y : Set X) → ¬ FiniteDimensional 𝕜 (X ⧸ Y) →
    ∀ e : Y ≃L[𝕜] Y, ∃ E : X ≃L[𝕜] X, ∀ y : Y, E (y : X) = (e y : X)

end OMA.S_mo_437008

-- Samir Hamad, Hexagon 2612.08146v1, Theorem 1.1 over the reals.
namespace HamadCheck
open OMA.S_mo_437008

/-- Hamad extends specified isomorphisms of arbitrary closed subspaces. -/
def ExtendsAll (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ Y Z : Submodule ℝ X, IsClosed (Y : Set X) → IsClosed (Z : Set X) →
    ∀ e : Y ≃L[ℝ] Z, ∃ E : X ≃L[ℝ] X, ∀ y : Y, E (y : X) = (e y : X)

theorem sameSubspace (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : ExtendsAll X) : ExtendsSubspaceAutomorphisms ℝ X :=
  fun Y hY _ e => h Y Y hY hY e

/-- The upstream proposition with both universe parameters retained. -/
def Claim : Prop := ∀ (𝕜 : Type*) [RCLike 𝕜] (X : Type*) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X],
    ¬ FiniteDimensional 𝕜 X → ExtendsSubspaceAutomorphisms 𝕜 X →
      Nonempty (X ≃L[𝕜] C₀(ℕ, 𝕜)) ∨ Nonempty (X ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2)

/-- Only the real case is needed to negate the universally quantified claim. -/
theorem fromStatement (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hi : ¬ FiniteDimensional ℝ X) (h : ExtendsAll X)
    (hc : ¬ Nonempty (X ≃L[ℝ] C₀(ℕ, ℝ)))
    (hl : ¬ Nonempty (X ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)) : ¬ Claim.{0,0} := by
  unfold Claim
  intro claimed
  exact (claimed ℝ X hi (sameSubspace X h)).elim hc hl

end HamadCheck
#print axioms HamadCheck.fromStatement
