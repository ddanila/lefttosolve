import BimoduleEndpointCoordinates
import EndpointLinearContraction

namespace MO300462

universe u

variable (K : Type u) [Field K]

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 800000 in
noncomputable def endpointCoordinateLinear (n : ℕ) (a b : Vertex) (p : ResolutionGrid) :
    resolutionTerm K n →ₗ[K] K :=
  if hp : p.1.val + p.2.val = n then
    if h : hasEndpointPaths a b p then
      (Finsupp.lapply ⟨⟨p, hp⟩, ⟨(a, b), h⟩⟩).comp (totalPathBasis K n).repr.toLinearMap
    else 0
  else 0

set_option maxHeartbeats 800000 in
theorem endpointCoordinateLinear_apply (n : ℕ) (a b : Vertex) (p : ResolutionGrid)
    (x : resolutionTerm K n) :
    endpointCoordinateLinear K n a b p x = endpointCoordinates K n x a b p := by
  unfold endpointCoordinateLinear endpointCoordinates
  split_ifs <;> rfl

set_option maxHeartbeats 800000 in
noncomputable def gridDifferentialLinear (a b : Vertex) :
    (ResolutionGrid → K) →ₗ[K] (ResolutionGrid → K) :=
  { gridDifferentialHom a b with
    map_smul' c x := by
      funext p
      change gridDifferential a b (fun q => c * x q) p = c * gridDifferential a b x p
      unfold gridDifferential gridMask
      split_ifs <;> simp only [mul_add, mul_zero, mul_neg] }

set_option maxHeartbeats 800000 in
noncomputable def totalDifferentialLinear (n : ℕ) :
    resolutionTerm K (n + 1) →ₗ[K] resolutionTerm K n :=
  (totalDifferential K n).restrictScalars K

private theorem negateByScalar_eq_field {k R M : Type*} [Field k] [Ring R]
    [Algebra k R] [AddCommMonoid M] [Module R M] [Module k M] [IsScalarTower k R M]
    (x : M) : (negateByScalar (R := R) : M →ₗ[R] M) x = (-1 : k) • x := by
  change (-1 : R) • x = (-1 : k) • x
  rw [← algebraMap_smul R (-1 : k) x, map_neg, map_one]

set_option maxHeartbeats 800000 in
theorem endpointCoordinates_negate (n : ℕ) (x : resolutionTerm K n)
    (a b : Vertex) (p : ResolutionGrid) :
    endpointCoordinates K n
      ((negateByScalar (R := Enveloping K) : resolutionTerm K n →ₗ[Enveloping K] _) x) a b p =
      -endpointCoordinates K n x a b p := by
  let l := endpointCoordinateLinear K n a b p
  rw [← endpointCoordinateLinear_apply, ← endpointCoordinateLinear_apply]
  have h := l.map_smul (-1 : K) x
  change l _ = -l x
  rw [← neg_one_mul]
  change l _ = (-1 : K) • l x
  exact (congrArg l (negateByScalar_eq_field (k := K) (R := Enveloping K) x)).trans h

end MO300462
