import Reflection

namespace MO300462

variable (K : Type*) [Field K]

abbrev reflectScalar (r : OppositeAlgebra K) : OppositeAlgebra K :=
  reflectionHom K r.unop

theorem reflectScalar_mul (r s : OppositeAlgebra K) :
    reflectScalar K (r * s) = reflectScalar K s * reflectScalar K r := by
  change reflectionHom K (s.unop * r.unop) = _
  rw [map_mul]

theorem reflectScalar_twice (r : OppositeAlgebra K) :
    reflectScalar K (reflectScalar K r) = r := by
  apply MulOpposite.unop_injective
  exact reflection_twice K r.unop

theorem reflectScalar_algebraMap (c : K) :
    reflectScalar K (algebraMap K (OppositeAlgebra K) c) =
      algebraMap K (OppositeAlgebra K) c := by
  change reflectionHom K (algebraMap K (CounterexampleAlgebra K) c) = _
  exact (reflectionHom K).commutes c

section

variable {M : Type*} [AddCommGroup M] [Module K M]
variable [Module (OppositeAlgebra K) M] [IsScalarTower K (OppositeAlgebra K) M]

scoped instance reflectedDualModule : Module (OppositeAlgebra K) (Module.Dual K M) where
  smul r f := f.comp (DistribSMul.toLinearMap K M (reflectScalar K r))
  one_smul f := by
    ext x
    change f (reflectionHom K 1 • x) = f x
    rw [map_one, one_smul]
  mul_smul r s f := by
    ext x
    change f (reflectScalar K (r*s) • x) = f (reflectScalar K s • (reflectScalar K r • x))
    rw [reflectScalar_mul, mul_smul]
  smul_zero _ := by ext; rfl
  smul_add _ _ _ := by ext; rfl
  zero_smul f := by
    ext x
    change f (reflectionHom K 0 • x) = 0
    rw [map_zero, zero_smul, map_zero]
  add_smul r s f := by
    ext x
    change f (reflectionHom K (r.unop+s.unop) • x) =
      f (reflectScalar K r • x) + f (reflectScalar K s • x)
    rw [map_add, add_smul, map_add]

theorem reflectedDual_smul_apply (r : OppositeAlgebra K) (f : Module.Dual K M) (x : M) :
    (r • f) x = f (reflectScalar K r • x) := rfl

scoped instance reflectedDualScalarTower : IsScalarTower K (OppositeAlgebra K) (Module.Dual K M) := by
  apply IsScalarTower.of_algebraMap_smul
  intro c f
  ext x
  rw [reflectedDual_smul_apply, reflectScalar_algebraMap, algebraMap_smul, map_smul]
  rfl

theorem reflectedDual_vertex (i : Vertex) (f : Module.Dual K M) (x : M) :
    vertexEnd K i f x = f (vertexEnd K i.rev x) := by
  change f (reflectionHom K (vertexUnit K i) • x) = _
  rw [reflection_vertex]
  rfl

theorem reflectedDual_arrow (f : Module.Dual K M) (x : M) :
    arrowEnd K f x = f (arrowEnd K x) := by
  change f (reflectionHom K (arrowSum K) • x) = _
  rw [reflection_arrow]
  rfl

theorem reflectedDual_arrow_pow (n : ℕ) (f : Module.Dual K M) (x : M) :
    ((arrowEnd K ^ n : Module.End K (Module.Dual K M)) f) x =
      f ((arrowEnd K ^ n : Module.End K M) x) := by
  rw [arrowEnd_pow, arrowEnd_pow, reflectedDual_smul_apply]
  change f (reflectionHom K (arrowSum K ^ n) • x) = _
  rw [map_pow, reflection_arrow, MulOpposite.op_pow]

variable {N : Type*} [AddCommGroup N] [Module K N]
variable [Module (OppositeAlgebra K) N] [IsScalarTower K (OppositeAlgebra K) N]

def reflectedDualMap (f : M →ₗ[OppositeAlgebra K] N) :
    Module.Dual K N →ₗ[OppositeAlgebra K] Module.Dual K M where
  toFun g := g.comp (f.restrictScalars K)
  map_add' _ _ := by ext; rfl
  map_smul' a g := by
    ext x
    change g (reflectScalar K a • f x) = g (f (reflectScalar K a • x))
    exact congrArg g (f.map_smul (reflectScalar K a) x).symm

theorem reflectedDualMap_apply (f : M →ₗ[OppositeAlgebra K] N)
    (g : Module.Dual K N) (x : M) : reflectedDualMap K f g x = g (f x) := rfl

theorem reflectedDualMap_injective (f : M →ₗ[OppositeAlgebra K] N)
    (hf : Function.Surjective f) : Function.Injective (reflectedDualMap K f) :=
  LinearMap.dualMap_injective_of_surjective (f := f.restrictScalars K) hf

theorem reflectedDualMap_surjective (f : M →ₗ[OppositeAlgebra K] N)
    (hf : Function.Injective f) : Function.Surjective (reflectedDualMap K f) :=
  LinearMap.dualMap_surjective_of_injective (f := f.restrictScalars K) hf

def reflectedDualEval :
    M →ₗ[OppositeAlgebra K] Module.Dual K (Module.Dual K M) where
  toFun x := Module.Dual.eval K M x
  map_add' x y := (Module.Dual.eval K M).map_add x y
  map_smul' a x := by
    ext f
    change f (a • x) = f (reflectScalar K (reflectScalar K a) • x)
    rw [reflectScalar_twice]

noncomputable def reflectedDualEvalEquiv [Module.Finite K M] :
    M ≃ₗ[OppositeAlgebra K] Module.Dual K (Module.Dual K M) :=
  LinearEquiv.ofBijective (reflectedDualEval K)
    (Module.evalEquiv K M).bijective

end

end MO300462
