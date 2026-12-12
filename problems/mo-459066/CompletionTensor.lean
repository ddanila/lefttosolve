import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open NumberField IsDedekindDomain
open scoped TensorProduct Valued

namespace MO459066

/-- A completion of full local degree realizes the entire scalar extension.
Only compatible algebra structures on the two completions are needed. -/
theorem tensor_isField_of_full_local_degree
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    [Algebra (v.adicCompletion K) (w.adicCompletion L)]
    [ContinuousSMul (v.adicCompletion K) (w.adicCompletion L)]
    [IsScalarTower K (v.adicCompletion K) (w.adicCompletion L)]
    (hdeg : Module.finrank (v.adicCompletion K) (w.adicCompletion L) =
      Module.finrank K L) :
    IsField (L ⊗[K] v.adicCompletion K) := by
  let Kv := v.adicCompletion K
  let Lw := w.adicCompletion L
  let φ : Kv ⊗[K] L →ₐ[Kv] Lw :=
    Algebra.TensorProduct.lift (Algebra.algHom Kv Kv Lw) (Algebra.algHom K L Lw)
      (fun _ _ => mul_comm _ _)
  -- The dense image and finite-dimensional range are also used in Mathlib
  -- to construct the Module.Finite instance on the completed extension.
  have hdense : DenseRange φ.toLinearMap := by
    apply (w.denseRange_algebraMap L).mono
    rintro _ ⟨l, rfl⟩
    exact ⟨1 ⊗ₜ l, by simp [φ, Algebra.algHom, Lw]⟩
  have hsurj : Function.Surjective φ.toLinearMap := by
    rw [← Set.range_eq_univ, ← φ.toLinearMap.coe_range,
      ← φ.toLinearMap.range.closed_of_finiteDimensional.closure_eq]
    exact hdense.closure_range
  have hdim : Module.finrank Kv (Kv ⊗[K] L) = Module.finrank Kv Lw :=
    Module.finrank_baseChange.trans hdeg.symm
  have hinj : Function.Injective φ.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj
  let e : (Kv ⊗[K] L) ≃ₐ[Kv] Lw := AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩
  let iso := (Algebra.TensorProduct.comm K L Kv).toRingEquiv.trans e.toRingEquiv
  exact iso.toMulEquiv.isField (Field.toIsField Lw)

end MO459066
