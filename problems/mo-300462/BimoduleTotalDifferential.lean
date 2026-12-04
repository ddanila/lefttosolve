import BimodulePathDifferential
import ResolutionEndpointSupport

namespace MO300462

open TensorProduct DirectSum

universe u

variable (K : Type u) [Field K]

abbrev Bidegree (n : ℕ) := {p : ResolutionIndex × ResolutionIndex // p.1.val + p.2.val = n}

abbrev resolutionCorner (n : ℕ) (p : Bidegree n) : Type u :=
  ↥(BimoduleProjective K (leftResolutionVertex p.val.2) (rightResolutionVertex p.val.1))

abbrev resolutionTerm (n : ℕ) := Π₀ p : Bidegree n, resolutionCorner K n p

instance resolutionTerm_projective (n : ℕ) : Module.Projective (Enveloping K) (resolutionTerm K n) :=
  Module.Projective.directSum

def previousIndex (p : ResolutionIndex) (hp : 0 < p.val) : ResolutionIndex :=
  ⟨p.val - 1, by omega⟩

theorem rightResolutionVertex_mono : Monotone rightResolutionVertex := by decide
theorem leftResolutionVertex_anti : Antitone leftResolutionVertex := by decide

def rightTarget (n : ℕ) (p : Bidegree (n + 1)) (h : 0 < p.val.1.val) : Bidegree n :=
  ⟨(previousIndex p.val.1 h, p.val.2), by
    have := p.property
    change p.val.1.val - 1 + p.val.2.val = n
    omega⟩

def leftTarget (n : ℕ) (p : Bidegree (n + 1)) (h : 0 < p.val.2.val) : Bidegree n :=
  ⟨(p.val.1, previousIndex p.val.2 h), by
    have := p.property
    change p.val.1.val + (p.val.2.val - 1) = n
    omega⟩

set_option synthInstance.maxHeartbeats 150000

def rightCornerMap (n : ℕ) (p : Bidegree (n + 1)) (h : 0 < p.val.1.val) :
    resolutionCorner K (n + 1) p →ₗ[Enveloping K] resolutionCorner K n (rightTarget n p h) :=
  bimoduleEvaluation K _ _ (bimodulePath K _ _ _ _ le_rfl
    (rightResolutionVertex_mono (Nat.sub_le _ _)))

def leftCornerMap (n : ℕ) (p : Bidegree (n + 1)) (h : 0 < p.val.2.val) :
    resolutionCorner K (n + 1) p →ₗ[Enveloping K] resolutionCorner K n (leftTarget n p h) :=
  bimoduleEvaluation K _ _ (bimodulePath K _ _ _ _
    (leftResolutionVertex_anti (Nat.sub_le _ _)) le_rfl)

set_option maxHeartbeats 800000 in
noncomputable def rightBranch (n : ℕ) (p : Bidegree (n + 1)) :
    resolutionCorner K (n + 1) p →ₗ[Enveloping K] resolutionTerm K n :=
  if h : 0 < p.val.1.val then
    (DirectSum.lof (Enveloping K) (Bidegree n) (resolutionCorner K n) (rightTarget n p h)).comp
      (rightCornerMap K n p h)
  else 0

set_option maxHeartbeats 800000 in
noncomputable def leftBranch (n : ℕ) (p : Bidegree (n + 1)) :
    resolutionCorner K (n + 1) p →ₗ[Enveloping K] resolutionTerm K n :=
  if h : 0 < p.val.2.val then
    (DirectSum.lof (Enveloping K) (Bidegree n) (resolutionCorner K n) (leftTarget n p h)).comp
      (leftCornerMap K n p h)
  else 0

section

variable {R M : Type*} [Ring R] [AddCommMonoid M] [Module R M]

def negateByScalar : M →ₗ[R] M where
  toFun x := (-1 : R) • x
  map_add' x y := smul_add _ x y
  map_smul' r x := by
    change (-1 : R) • (r • x) = r • ((-1 : R) • x)
    rw [← mul_smul, ← mul_smul, neg_one_mul, mul_neg_one]

end

set_option maxHeartbeats 800000 in
noncomputable def cornerDifferential (n : ℕ) (p : Bidegree (n + 1)) :
    resolutionCorner K (n + 1) p →ₗ[Enveloping K] resolutionTerm K n :=
  rightBranch K n p + if Even p.val.1.val then leftBranch K n p else
    (leftBranch K n p).comp negateByScalar

/-- The total differential decreases the right degree with sign + and the left degree with
the Koszul sign determined by the right degree. -/
noncomputable def totalDifferential (n : ℕ) : resolutionTerm K (n + 1) →ₗ[Enveloping K] resolutionTerm K n :=
  DirectSum.toModule (Enveloping K) (Bidegree (n + 1)) _ (cornerDifferential K n)

theorem totalDifferential_apply_lof (n : ℕ) (p : Bidegree (n + 1))
    (x : resolutionCorner K (n + 1) p) :
    totalDifferential K n (DirectSum.lof (Enveloping K) _ _ p x) =
      cornerDifferential K n p x :=
  DirectSum.toModule_lof (Enveloping K) p x

end MO300462
