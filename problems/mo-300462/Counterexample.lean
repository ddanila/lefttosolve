import BimoduleFiveNonboundary
import BimoduleResolution
import InjectiveDimensionWitness
import GlobalDimension
import ExtQuiver
import DimensionSum

namespace MO300462

open CategoryTheory OMA.S_mo_300462

universe u

variable (K : Type u) [Field K]

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1000000 in
theorem regular_injective_dimension_ge_five :
    (5 : WithBot ℕ∞) ≤ injectiveDimension (regularBimodule K (CounterexampleAlgebra K)) := by
  let R := bimoduleResolution K
  let Y := regularBimodule K (CounterexampleAlgebra K)
  let f : R.complex.X 5 ⟶ Y := ConcreteCategory.ofHom
    (C := ModuleCat (Enveloping K)) (X := R.complex.X 5) (Y := Y) (fiveCocycle K)
  have hc : R.complex.d 6 5 ≫ f = 0 := by
    change (bimoduleResolution K).complex.d (5 + 1) 5 ≫ f = 0
    rw [bimoduleResolution_differential K 5]
    apply ModuleCat.hom_injective
    exact fiveCocycle_closed K
  refine injectiveDimension_ge_of_cocycle R 4 f hc ?_
  intro g h
  change (bimoduleResolution K).complex.d (4 + 1) 4 ≫ g = f at h
  rw [bimoduleResolution_differential K 4] at h
  have hh := congrArg ModuleCat.Hom.hom h
  exact fiveCocycle_not_boundary K g.hom hh

open scoped ModuleCat in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
theorem registered_disproof : ¬ (type_of% @OMA.S_mo_300462.main.{u}) := by
  intro h
  let K := AlgebraicClosure (ULift.{u} ℚ)
  let A := CounterexampleAlgebra K
  have h₁ := h K A ⟨4, left_global_dimension_le_four K⟩ (counterexample_acyclic_ext_quiver K)
  have h₂ := (regular_injective_dimension_ge_five K).trans
    (h₁.trans (indecomposable_dimension_sup_le_four K))
  exact (by decide : ¬ ((5 : WithBot ℕ∞) ≤ 4)) h₂

end MO300462

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300462.main.{u}) :=
  MO300462.registered_disproof
