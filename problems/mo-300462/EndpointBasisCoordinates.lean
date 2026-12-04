import BimoduleCoordinateLinearity
import EndpointGridShift

namespace MO300462

universe u

variable (K : Type u) [Field K]

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 800000 in
theorem endpointCoordinates_basis (n : ℕ) (p : Bidegree n) (z : cornerPathIndex n p)
    (a b : Vertex) (q : ResolutionGrid) :
    endpointCoordinates K n (totalPathBasis K n ⟨p, z⟩) a b q =
      if q = p.val ∧ a = z.val.1 ∧ b = z.val.2 then 1 else 0 := by
  have hz : Allowed z.val.1 (leftResolutionVertex p.val.2) ∧
      Allowed (rightResolutionVertex p.val.1) z.val.2 := z.property
  have hb : cornerAt K n p z.val.1 z.val.2 = totalPathBasis K n ⟨p, z⟩ := by
    rw [cornerAt, dif_pos hz]
  rw [← hb, endpointCoordinates_corner]
  exact if_congr (and_iff_right (show hasEndpointPaths z.val.1 z.val.2 p.val from hz)) rfl rfl

theorem gridMask_endpointCoordinates (n : ℕ) (x : resolutionTerm K n)
    (a b : Vertex) (p : ResolutionGrid) :
    gridMask a b p (endpointCoordinates K n x a b p) = endpointCoordinates K n x a b p := by
  by_cases h : hasEndpointPaths a b p
  · rw [gridMask, if_pos h]
  · have hs : endpointCoordinates K n x a b p = 0 := by
      unfold endpointCoordinates
      split <;> rfl
    rw [hs, gridMask, if_neg h]

theorem gridDifferential_coordinate_formula (n : ℕ) (x : resolutionTerm K (n + 1))
    (a b : Vertex) (p : ResolutionGrid) :
    gridDifferential a b (endpointCoordinates K (n + 1) x a b) p =
      gridMask a b p
        ((if p.1.val < 4 then endpointCoordinates K (n + 1) x a b (gridRightNext p) else 0) +
          (if p.2.val < 4 then
            if p.1.val % 2 = 0 then endpointCoordinates K (n + 1) x a b (gridLeftNext p)
            else -endpointCoordinates K (n + 1) x a b (gridLeftNext p)
          else 0)) := by
  simp only [gridDifferential, gridMask_endpointCoordinates]

end MO300462
