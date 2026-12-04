import SimpleSyzygy
import ResolutionStart

namespace MO300462

open CategoryTheory CategoryTheory.Limits

universe u

variable (K : Type u) [Field K]

set_option maxHeartbeats 800000 in
theorem simple_resolution_start
    (X : ModuleCat.{u} (OppositeAlgebra K)) [Simple X]
    (i : Vertex)
    (hi : ∀ x : X, MulOpposite.op (vertexUnit K i) • x = x ∧
      MulOpposite.op (arrowSum K) • x = 0) :
    Projective X ∨
      ∃ (j : Vertex) (_ : j.val = i.val + 1)
        (P : ProjectiveResolution X),
        P.complex.X 1 = ModuleCat.of (OppositeAlgebra K) (VertexProjective K j) := by
  let R := OppositeAlgebra K
  let : Module K X := Module.compHom X (algebraMap K R)
  let : IsScalarTower K R X := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hn : ¬ Subsingleton X := fun h =>
    Simple.not_isZero X (ModuleCat.isZero_iff_subsingleton.mpr h)
  let : Nontrivial X := not_subsingleton_iff_nontrivial.mp hn
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  let e := vertexEvaluation K i v
  obtain ⟨hs, he | ⟨j, hj, f, hf⟩⟩ := simple_evaluation_syzygy K X i hi v hv
  · have hinj := LinearMap.ker_eq_bot.mp he
    exact Or.inl (Projective.of_iso (LinearEquiv.ofBijective e ⟨hinj, hs⟩).toModuleIso
      (vertexProjective_projective K i))
  · let d := e.ker.subtype.comp f
    have hr : d.range = e.ker := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        exact (f x).property
      · intro x hx
        obtain ⟨y, hy⟩ := hf ⟨x, hx⟩
        exact ⟨y, congrArg Subtype.val hy⟩
    let a := ModuleCat.ofHom e
    let b := ModuleCat.ofHom d
    have w : b ≫ a = 0 := by
      ext x
      exact LinearMap.mem_ker.mp (f x).property
    let : Epi a := (ModuleCat.epi_iff_surjective a).mpr hs
    have h : (ShortComplex.mk b a w).Exact :=
      (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr hr
    exact Or.inr ⟨j, hj, extendResolution b a w h, extendResolution_X_one b a w h⟩

end MO300462
