import BimoduleTotalDifferential

namespace MO300462

universe u

variable (K : Type u) [Field K]

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 800000 in
theorem rightCornerMap_generator (n : ℕ) (p : Bidegree (n + 1)) (h : 0 < p.val.1.val) :
    rightCornerMap K n p h (bimoduleGenerator K _ _) =
      bimodulePath K (leftResolutionVertex (rightTarget n p h).val.2)
        (rightResolutionVertex (rightTarget n p h).val.1)
        (leftResolutionVertex p.val.2) (rightResolutionVertex p.val.1)
        le_rfl (rightResolutionVertex_mono (Nat.sub_le _ _)) := by
  exact bimoduleEvaluation_generator K _ _ _ (bimodulePath_source K _ _ _ _ _ _)

set_option maxHeartbeats 800000 in
theorem leftCornerMap_generator (n : ℕ) (p : Bidegree (n + 1)) (h : 0 < p.val.2.val) :
    leftCornerMap K n p h (bimoduleGenerator K _ _) =
      bimodulePath K (leftResolutionVertex (leftTarget n p h).val.2)
        (rightResolutionVertex (leftTarget n p h).val.1)
        (leftResolutionVertex p.val.2) (rightResolutionVertex p.val.1)
        (leftResolutionVertex_anti (Nat.sub_le _ _)) le_rfl := by
  exact bimoduleEvaluation_generator K _ _ _ (bimodulePath_source K _ _ _ _ _ _)

set_option maxHeartbeats 800000 in
theorem rightBranch_generator (n : ℕ) (p : Bidegree (n + 1)) (h : 0 < p.val.1.val) :
    rightBranch K n p (bimoduleGenerator K _ _) =
      DirectSum.lof (Enveloping K) _ (resolutionCorner K n) (rightTarget n p h)
        (bimodulePath K _ _ (leftResolutionVertex p.val.2) (rightResolutionVertex p.val.1)
          le_rfl (rightResolutionVertex_mono (Nat.sub_le _ _))) := by
  rw [rightBranch, dif_pos h]
  exact congrArg (DirectSum.lof (Enveloping K) _ (resolutionCorner K n) (rightTarget n p h))
    (rightCornerMap_generator K n p h)

set_option maxHeartbeats 800000 in
theorem leftBranch_generator (n : ℕ) (p : Bidegree (n + 1)) (h : 0 < p.val.2.val) :
    leftBranch K n p (bimoduleGenerator K _ _) =
      DirectSum.lof (Enveloping K) _ (resolutionCorner K n) (leftTarget n p h)
        (bimodulePath K _ _ (leftResolutionVertex p.val.2) (rightResolutionVertex p.val.1)
          (leftResolutionVertex_anti (Nat.sub_le _ _)) le_rfl) := by
  rw [leftBranch, dif_pos h]
  exact congrArg (DirectSum.lof (Enveloping K) _ (resolutionCorner K n) (leftTarget n p h))
    (leftCornerMap_generator K n p h)

end MO300462
