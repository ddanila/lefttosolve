import EisensteinUniformizer
import Mathlib

open NumberField IsDedekindDomain Polynomial
open scoped TensorProduct

namespace MO459066

/-- An integral parameter can be made a uniformizer at every place in a
finite set and at an auxiliary place. -/
theorem exists_simultaneous_uniformizer (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ (v₀ : HeightOneSpectrum (𝓞 K)) (a : 𝓞 K),
      ∀ v, (v = v₀ ∨ v ∈ S) → v.intValuation a = WithZero.exp (-1 : ℤ) := by
  classical
  obtain ⟨I, hI⟩ := Ideal.exists_maximal (α := 𝓞 K)
  let v₀ : HeightOneSpectrum (𝓞 K) :=
    ⟨I, hI.isPrime,
      Ring.ne_bot_of_isMaximal_of_not_isField hI (RingOfIntegers.not_isField K)⟩
  refine ⟨v₀, ?_⟩
  let T := insert v₀ S
  choose π hπ using fun v : T => v.val.intValuation_exists_uniformizer
  let J (v : T) : Ideal (𝓞 K) := v.val.asIdeal ^ 2
  have hJ : Pairwise (fun v w => IsCoprime (J v) (J w)) := by
    intro v w hvw
    exact v.val.isCoprime_pow_of_ne w.val (fun he => hvw (Subtype.ext he)) 2 2
  obtain ⟨a, ha⟩ := Ideal.exists_forall_sub_mem_ideal hJ π
  have hval (v : T) : v.val.intValuation a = WithZero.exp (-1 : ℤ) := by
    rw [← hπ v]
    apply Valuation.map_eq_of_sub_lt
    rw [hπ v]
    apply lt_of_le_of_lt ((v.val.intValuation_le_pow_iff_mem (a - π v) 2).mpr (ha v))
    rw [WithZero.exp_lt_exp]
    norm_num
  exact ⟨a, fun v hv => hval ⟨v, Finset.mem_insert.mpr hv⟩⟩

-- The tensor calculation is adapted from @bigdegenenergy's parent reduction.
private theorem tensor_isField_of_irreducible {K F : Type*} [Field K] [Field F]
    [Algebra K F] (p : K[X]) (hp : Irreducible (p.map (algebraMap K F))) :
    IsField (F ⊗[K] AdjoinRoot p) := by
  let e := Algebra.TensorProduct.rid K F F
  let q := p.map (Algebra.TensorProduct.includeRight : K →ₐ[K] F ⊗[K] K).toRingHom
  have hcomp : e.toRingEquiv.toRingHom.comp
      (Algebra.TensorProduct.includeRight : K →ₐ[K] F ⊗[K] K).toRingHom =
      algebraMap K F := by
    ext x
    change e (1 ⊗ₜ[K] x) = algebraMap K F x
    simp [e, Algebra.smul_def]
  have heq : q.map e.toRingEquiv.toRingHom = p.map (algebraMap K F) := by
    simp only [q, Polynomial.map_map, hcomp]
  let iso := (AdjoinRoot.tensorAlgEquiv p q rfl).trans
    (AdjoinRoot.mapAlgEquiv e q (p.map (algebraMap K F)) (by
      change Associated (q.map e.toRingEquiv.toRingHom) (p.map (algebraMap K F))
      rw [heq]))
  let : Fact (Irreducible (p.map (algebraMap K F))) := ⟨hp⟩
  exact iso.toRingEquiv.toMulEquiv.isField (Field.toIsField (AdjoinRoot (p.map (algebraMap K F))))

/-- The higher-degree assertion holds when the base field contains
a primitive root of unity of the specified degree. -/
theorem normal_extension_of_primitive_root (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) {n : ℕ} (hn : 0 < n)
    (hζ : (primitiveRoots n K).Nonempty) :
    ∃ L : IntermediateField K (AlgebraicClosure K),
      Module.finrank K L = n ∧ Normal K L ∧
        ∀ v ∈ S, IsField (L ⊗[K] v.adicCompletion K) := by
  obtain ⟨v₀, a, ha⟩ := exists_simultaneous_uniformizer K S
  let c := algebraMap (𝓞 K) K a
  let p : K[X] := X ^ n - C c
  have hp : Irreducible p := irreducible_binomial_of_uniformizer (v₀.valuation K)
    (by rw [v₀.valuation_of_algebraMap]; exact ha _ (Or.inl rfl)) hn
  let : Fact (Irreducible p) := ⟨hp⟩
  let : Module.Finite K (AdjoinRoot p) :=
    (monic_X_pow_sub_C c hn.ne').finite_adjoinRoot
  let : IsSplittingField K (AdjoinRoot p) p :=
    isSplittingField_AdjoinRoot_X_pow_sub_C hζ hp
  let : IsGalois K (AdjoinRoot p) := isGalois_of_isSplittingField_X_pow_sub_C hζ hp _
  let f : AdjoinRoot p →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let L := f.fieldRange
  let e : AdjoinRoot p ≃ₐ[K] L := f.equivFieldRange
  refine ⟨L, ?_, Normal.of_algEquiv e, ?_⟩
  · rw [← e.toLinearEquiv.finrank_eq]
    exact finrank_quotient_span_eq_natDegree.trans natDegree_X_pow_sub_C
  · intro v hv
    let F := v.adicCompletion K
    have hc : (Valued.v : Valuation F (WithZero (Multiplicative ℤ)))
        (algebraMap K F c) = WithZero.exp (-1 : ℤ) := by
      change Valued.v (c : F) = _
      rw [IsDedekindDomain.HeightOneSpectrum.adicCompletion.valued_coe,
        v.valuation_of_algebraMap]
      exact ha v (Or.inr hv)
    have hirr : Irreducible (p.map (algebraMap K F)) := by
      simpa [p] using irreducible_binomial_of_uniformizer Valued.v hc hn
    let iso := (Algebra.TensorProduct.congr e.symm (AlgEquiv.refl : F ≃ₐ[K] F)).trans
      (Algebra.TensorProduct.comm K (AdjoinRoot p) F)
    exact iso.toRingEquiv.toMulEquiv.isField (tensor_isField_of_irreducible p hirr)

end MO459066
