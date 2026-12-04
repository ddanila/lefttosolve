import EndpointContraction

namespace MO300462

universe u

variable {G : Type u} [AddCommGroup G]

def gridSingle (q : ResolutionGrid) (c : G) : ResolutionGrid → G :=
  fun p => if p = q then c else 0

def gridMaskHom (a b : Vertex) : (ResolutionGrid → G) →+ (ResolutionGrid → G) where
  toFun x p := gridMask a b p (x p)
  map_zero' := by ext p; unfold gridMask; split <;> rfl
  map_add' x y := by
    ext p
    by_cases h : hasEndpointPaths a b p <;> simp [gridMask, h]

def gridDifferentialHom (a b : Vertex) : (ResolutionGrid → G) →+ (ResolutionGrid → G) where
  toFun x := gridDifferential a b x
  map_zero' := by
    ext p
    simp only [gridDifferential, gridMask, Pi.zero_apply, ite_self, neg_zero, add_zero]
  map_add' x y := by
    ext p
    simp only [gridDifferential, gridMask, Pi.add_apply]
    split_ifs <;> abel

def gridContractionHom (a b : Vertex) : (ResolutionGrid → G) →+ (ResolutionGrid → G) where
  toFun x := gridContraction a b x
  map_zero' := by
    ext p
    simp only [gridContraction, gridMask, Pi.zero_apply, ite_self]
  map_add' x y := by
    ext p
    simp only [gridContraction, gridMask, Pi.add_apply]
    split_ifs <;> simp

private def sendOne (c : G) : ℤ →+ G where
  toFun n := n • c
  map_zero' := zero_zsmul c
  map_add' m n := add_zsmul c m n

private theorem sendOne_gridUnit (q : ResolutionGrid) (c : G) :
    sendOne c ∘ gridUnit q = gridSingle q c := by
  funext p
  simp only [sendOne, gridUnit, gridSingle, Function.comp_apply, AddMonoidHom.coe_mk]
  split <;> simp

theorem gridDifferential_sq_single (a b : Vertex) (q : ResolutionGrid) (c : G) :
    gridDifferential a b (gridDifferential a b (gridSingle q c)) = 0 := by
  have hd : gridDifferential a b (gridSingle q c) = sendOne c ∘ gridDifferential a b (gridUnit q) := by
    funext r
    rw [← sendOne_gridUnit]
    exact (gridDifferential_map (sendOne c) a b (gridUnit q) r).symm
  funext p
  change gridDifferential a b (gridDifferential a b (gridSingle q c)) p = 0
  rw [hd, ← gridDifferential_map, gridDifferential_sq, map_zero]

theorem gridContraction_identity_single (a b : Vertex) (q : ResolutionGrid) (c : G) :
    gridDifferential a b (gridContraction a b (gridSingle q c)) +
      gridContraction a b (gridDifferential a b (gridSingle q c)) =
    if a.val = 6 ∧ b.val = 0 then 0 else gridMaskHom a b (gridSingle q c) := by
  funext p
  have hd : gridDifferential a b (gridSingle q c) = sendOne c ∘ gridDifferential a b (gridUnit q) := by
    funext r
    rw [← sendOne_gridUnit]
    exact (gridDifferential_map (sendOne c) a b (gridUnit q) r).symm
  have hh : gridContraction a b (gridSingle q c) = sendOne c ∘ gridContraction a b (gridUnit q) := by
    funext r
    rw [← sendOne_gridUnit]
    exact (gridContraction_map (sendOne c) a b (gridUnit q) r).symm
  change gridDifferential a b (gridContraction a b (gridSingle q c)) p +
    gridContraction a b (gridDifferential a b (gridSingle q c)) p = _
  rw [hd, hh, ← gridDifferential_map, ← gridContraction_map, ← map_add, gridContraction_identity]
  split
  · exact map_zero _
  · rw [← sendOne_gridUnit]
    simp only [gridMask, apply_ite, map_zero]
    rfl

private theorem grid_sum_single (x : ResolutionGrid → G) :
    ∑ q : ResolutionGrid, gridSingle q (x q) = x := by
  funext p
  simp [gridSingle, Finset.sum_apply]

theorem gridDifferential_sq_all (a b : Vertex) (x : ResolutionGrid → G) :
    gridDifferential a b (gridDifferential a b x) = 0 := by
  let d : (ResolutionGrid → G) →+ (ResolutionGrid → G) := gridDifferentialHom a b
  change d (d x) = 0
  rw [← grid_sum_single x, ← AddMonoidHom.comp_apply, map_sum]
  exact Finset.sum_eq_zero fun q _ => gridDifferential_sq_single a b q (x q)

theorem gridContraction_identity_all (a b : Vertex) (x : ResolutionGrid → G) :
    gridDifferential a b (gridContraction a b x) +
      gridContraction a b (gridDifferential a b x) =
    if a.val = 6 ∧ b.val = 0 then 0 else gridMaskHom a b x := by
  let d : (ResolutionGrid → G) →+ (ResolutionGrid → G) := gridDifferentialHom a b
  let h : (ResolutionGrid → G) →+ (ResolutionGrid → G) := gridContractionHom a b
  let L := d.comp h + h.comp d
  change L x = _
  rw [← grid_sum_single x, map_sum]
  by_cases hab : a.val = 6 ∧ b.val = 0
  · rw [if_pos hab]
    exact Finset.sum_eq_zero fun q _ => by
      exact (gridContraction_identity_single a b q (x q)).trans (if_pos hab)
  · rw [if_neg hab, map_sum]
    exact Finset.sum_congr rfl fun q _ => by
      exact (gridContraction_identity_single a b q (x q)).trans (if_neg hab)

end MO300462
