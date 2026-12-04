import BimoduleTotalBasis

namespace MO300462

open TensorProduct DirectSum

universe u

variable (K : Type u) [Field K]

set_option synthInstance.maxHeartbeats 150000

abbrev cornerPathIndex (n : ℕ) (p : Bidegree n) :=
  BimodulePathIndex (leftResolutionVertex p.val.2) (rightResolutionVertex p.val.1)

/-- The corner vector at a specified pair of endpoints, zero when either path is forbidden. -/
noncomputable def cornerAt (n : ℕ) (p : Bidegree n) (a b : Vertex) : resolutionTerm K n :=
  if h : Allowed a (leftResolutionVertex p.val.2) ∧ Allowed (rightResolutionVertex p.val.1) b then
    totalPathBasis K n ⟨p, ⟨(a, b), h⟩⟩
  else 0

set_option maxHeartbeats 800000 in
private theorem included_path (n : ℕ) (p : Bidegree n) (a b : Vertex)
    (ha : a ≤ leftResolutionVertex p.val.2) (hb : rightResolutionVertex p.val.1 ≤ b) :
    DirectSum.lof (Enveloping K) _ (resolutionCorner K n) p
      (bimodulePath K _ _ a b ha hb) = cornerAt K n p a b := by
  unfold cornerAt
  split
  · exact (totalPathBasis_apply K n p ⟨(a, b), ‹_›⟩).symm
  · have hz := bimodulePath_eq_zero_of_forbidden K _ _ a b ha hb (not_and_or.mp ‹¬ _›)
    exact (congrArg (DirectSum.lof (Enveloping K) _ (resolutionCorner K n) p) hz).trans (map_zero _)

set_option maxHeartbeats 800000 in
private theorem rightBranch_on_path (n : ℕ) (p : Bidegree (n + 1))
    (z : cornerPathIndex (n + 1) p) (h : 0 < p.val.1.val) :
    rightBranch K n p (bimodulePathVector K _ _ z) =
      cornerAt K n (rightTarget n p h) z.val.1 z.val.2 := by
  let q := rightTarget n p h
  let ι := DirectSum.lof (Enveloping K) _ (resolutionCorner K n) q
  have ht : rightResolutionVertex q.val.1 ≤ rightResolutionVertex p.val.1 :=
    rightResolutionVertex_mono (Nat.sub_le _ _)
  rw [rightBranch, dif_pos h]
  change ι (rightCornerMap K n p h (bimodulePathVector K _ _ z)) = _
  have he := bimoduleEvaluation_pathPair K (leftResolutionVertex q.val.2)
    (rightResolutionVertex q.val.1) (leftResolutionVertex p.val.2)
    (rightResolutionVertex p.val.1) z.val.1 z.val.2 le_rfl ht z.property.1.1 z.property.2.1
  exact (congrArg ι he).trans (included_path K n q _ _ _ _)

set_option maxHeartbeats 800000 in
private theorem leftBranch_on_path (n : ℕ) (p : Bidegree (n + 1))
    (z : cornerPathIndex (n + 1) p) (h : 0 < p.val.2.val) :
    leftBranch K n p (bimodulePathVector K _ _ z) =
      cornerAt K n (leftTarget n p h) z.val.1 z.val.2 := by
  let q := leftTarget n p h
  let ι := DirectSum.lof (Enveloping K) _ (resolutionCorner K n) q
  have hs : leftResolutionVertex p.val.2 ≤ leftResolutionVertex q.val.2 :=
    leftResolutionVertex_anti (Nat.sub_le _ _)
  rw [leftBranch, dif_pos h]
  change ι (leftCornerMap K n p h (bimodulePathVector K _ _ z)) = _
  have he := bimoduleEvaluation_pathPair K (leftResolutionVertex q.val.2)
    (rightResolutionVertex q.val.1) (leftResolutionVertex p.val.2)
    (rightResolutionVertex p.val.1) z.val.1 z.val.2 hs le_rfl z.property.1.1 z.property.2.1
  exact (congrArg ι he).trans (included_path K n q _ _ _ _)

private theorem map_negateByScalar {R M N : Type*} [Ring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (f : M →ₗ[R] N) (x : M) : f (negateByScalar (R := R) x) = negateByScalar (R := R) (f x) :=
  f.map_smul (-1 : R) x

set_option maxHeartbeats 800000 in
theorem totalDifferential_on_path (n : ℕ) (p : Bidegree (n + 1))
    (z : cornerPathIndex (n + 1) p) :
    totalDifferential K n (totalPathBasis K (n + 1) ⟨p, z⟩) =
      (if h : 0 < p.val.1.val then cornerAt K n (rightTarget n p h) z.val.1 z.val.2 else 0) +
      (if Even p.val.1.val then id else (negateByScalar (R := Enveloping K) :
        resolutionTerm K n →ₗ[Enveloping K] resolutionTerm K n).toFun)
        (if h : 0 < p.val.2.val then cornerAt K n (leftTarget n p h) z.val.1 z.val.2 else 0) := by
  rw [totalPathBasis_apply, totalDifferential_apply_lof, cornerDifferential, LinearMap.add_apply]
  congr 1
  · split
    · exact rightBranch_on_path K n p z ‹_›
    · rw [rightBranch, dif_neg ‹_›, LinearMap.zero_apply]
  · have hl : leftBranch K n p (bimodulePathVector K _ _ z) =
        if h : 0 < p.val.2.val then cornerAt K n (leftTarget n p h) z.val.1 z.val.2 else 0 := by
      split
      · exact leftBranch_on_path K n p z ‹_›
      · rw [leftBranch, dif_neg ‹_›, LinearMap.zero_apply]
    by_cases h : Even p.val.1.val
    · simpa only [if_pos h, id_eq] using hl
    · simp only [if_neg h]
      change leftBranch K n p (negateByScalar (bimodulePathVector K _ _ z)) = _
      exact (map_negateByScalar (leftBranch K n p) (bimodulePathVector K _ _ z)).trans
        (congrArg (negateByScalar (R := Enveloping K) : resolutionTerm K n →ₗ[_] _) hl)

end MO300462
