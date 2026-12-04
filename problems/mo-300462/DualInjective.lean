import ReflectedDual

namespace MO300462

open CategoryTheory

universe u

variable (K : Type u) [Field K]

theorem reflectScalar_smul (c : K) (r : OppositeAlgebra K) :
    reflectScalar K (c • r) = c • reflectScalar K r := by
  change reflectionHom K (c • r.unop) = _
  rw [map_smul]

section

variable {M : Type u} [AddCommGroup M] [Module K M]
variable [Module (OppositeAlgebra K) M] [IsScalarTower K (OppositeAlgebra K) M]

def regularDualFromFunctional (l : Module.Dual K M) :
    M →ₗ[OppositeAlgebra K] Module.Dual K (OppositeAlgebra K) where
  toFun x :=
    { toFun := fun r => l (reflectScalar K r • x)
      map_add' r s := by
        change l (reflectionHom K (r.unop+s.unop) • x) = _
        rw [map_add, add_smul, map_add]
      map_smul' c r := by
        rw [reflectScalar_smul, smul_assoc, map_smul]
        rfl }
  map_add' x y := by
    ext r
    change l (reflectScalar K r • (x+y)) =
      l (reflectScalar K r • x) + l (reflectScalar K r • y)
    rw [smul_add, map_add]
  map_smul' a x := by
    ext r
    change l (reflectScalar K r • (a • x)) =
      l (reflectScalar K (reflectScalar K a * r) • x)
    rw [reflectScalar_mul, reflectScalar_twice, mul_smul]

theorem regularDualFromFunctional_apply (l : Module.Dual K M) (x : M) (r : OppositeAlgebra K) :
    regularDualFromFunctional K l x r = l (reflectScalar K r • x) := rfl

end

theorem regularDual_injective :
    Module.Injective (OppositeAlgebra K) (Module.Dual K (OppositeAlgebra K)) := by
  let R := OppositeAlgebra K
  constructor
  intro X Y _ _ _ _ f hf g
  let _ : Module K X := Module.compHom X (algebraMap K R)
  let _ : Module K Y := Module.compHom Y (algebraMap K R)
  let _ : IsScalarTower K R X := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let _ : IsScalarTower K R Y := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let gx : Module.Dual K X :=
    (Module.Dual.eval K R 1).comp (g.restrictScalars K)
  obtain ⟨l, hl⟩ :=
    LinearMap.dualMap_surjective_of_injective (f := f.restrictScalars K) hf gx
  refine ⟨regularDualFromFunctional K l, ?_⟩
  intro x
  ext r
  rw [regularDualFromFunctional_apply, ← f.map_smul]
  have h := LinearMap.congr_fun hl (reflectScalar K r • x)
  change l (f (reflectScalar K r • x)) = g (reflectScalar K r • x) 1 at h
  rw [h, g.map_smul, reflectedDual_smul_apply, reflectScalar_twice, smul_eq_mul, mul_one]

theorem vertexProjectiveDual_injective (i : Vertex) :
    Injective (ModuleCat.of (OppositeAlgebra K) (Module.Dual K (VertexProjective K i))) := by
  let R := OppositeAlgebra K
  let S := VertexProjective K i
  let toRegular : S →ₗ[R] R := (VertexProjective K i).subtype
  let fromRegular : R →ₗ[R] S := (regularVertexProjection K i).rangeRestrict
  have split (a : S) : fromRegular (toRegular a) = a := by
    apply Subtype.ext
    exact (mem_vertexProjective_iff K i a.val).mp a.property
  let _ : Module.Injective R (Module.Dual K R) := regularDual_injective K
  let _ : Injective (ModuleCat.of R (Module.Dual K R)) :=
    Module.injective_object_of_injective_module R (Module.Dual K R)
  let retraction : Retract (ModuleCat.of R (Module.Dual K S)) (ModuleCat.of R (Module.Dual K R)) :=
    { i := ModuleCat.ofHom (reflectedDualMap K fromRegular)
      r := ModuleCat.ofHom (reflectedDualMap K toRegular)
      retract := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro g
        ext a
        change g (fromRegular (toRegular a)) = g a
        rw [split] }
  exact retraction.injective

end MO300462
