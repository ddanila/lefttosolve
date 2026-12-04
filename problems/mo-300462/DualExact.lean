import DualInjective

namespace MO300462

open CategoryTheory

universe u

variable (K : Type u) [Field K]
variable {P X : Type u} [AddCommGroup P] [AddCommGroup X]
variable [Module K P] [Module K X]
variable [Module (OppositeAlgebra K) P] [Module (OppositeAlgebra K) X]
variable [IsScalarTower K (OppositeAlgebra K) P] [IsScalarTower K (OppositeAlgebra K) X]

def dualKernelComplex (f : P →ₗ[OppositeAlgebra K] X) :
    ShortComplex (ModuleCat (OppositeAlgebra K)) :=
  ShortComplex.mk
    (ModuleCat.ofHom (reflectedDualMap K f))
    (ModuleCat.ofHom (reflectedDualMap K f.ker.subtype))
    (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro g
      ext x
      change g (f x.val) = 0
      rw [LinearMap.mem_ker.mp x.property, map_zero])

theorem dualKernelComplex_shortExact (f : P →ₗ[OppositeAlgebra K] X)
    (hf : Function.Surjective f) : (dualKernelComplex K f).ShortExact := by
  let S := dualKernelComplex K f
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply (ShortComplex.moduleCat_exact_iff_range_eq_ker S).mpr
    ext g
    let a : P →ₗ[K] X := f.restrictScalars K
    let b : f.ker →ₗ[K] P := f.ker.subtype.restrictScalars K
    change g ∈ LinearMap.range a.dualMap ↔ g ∈ LinearMap.ker b.dualMap
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,
      LinearMap.ker_dualMap_eq_dualAnnihilator_range]
    have eq : a.ker = b.range := by
      ext x
      constructor
      · intro hx
        exact ⟨⟨x, hx⟩, rfl⟩
      · rintro ⟨y, rfl⟩
        exact y.property
    rw [eq]
  · exact (ModuleCat.mono_iff_injective S.f).mpr (reflectedDualMap_injective K f hf)
  · exact (ModuleCat.epi_iff_surjective S.g).mpr
      (reflectedDualMap_surjective K f.ker.subtype f.ker.injective_subtype)

end MO300462
