import ResolutionEndpointSupport

namespace MO300462

abbrev ResolutionGrid := ResolutionIndex × ResolutionIndex

def hasEndpointPaths (a b : Vertex) (p : ResolutionGrid) : Prop :=
  Allowed a (leftResolutionVertex p.2) ∧ Allowed (rightResolutionVertex p.1) b

instance hasEndpointPaths_decidable (a b : Vertex) (p : ResolutionGrid) :
    Decidable (hasEndpointPaths a b p) := by
  unfold hasEndpointPaths
  infer_instance

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

def gridMask (a b : Vertex) (p : ResolutionGrid) (c : G) : G :=
  if hasEndpointPaths a b p then c else 0

def gridRightNext (p : ResolutionGrid) : ResolutionGrid := (p.1 + 1, p.2)
def gridLeftNext (p : ResolutionGrid) : ResolutionGrid := (p.1, p.2 + 1)
def gridRightPrevious (p : ResolutionGrid) : ResolutionGrid := (p.1 - 1, p.2)
def gridLeftPrevious (p : ResolutionGrid) : ResolutionGrid := (p.1, p.2 - 1)

/-- The coordinate differential of the endpoint block, in the full grid of bidegrees. -/
def gridDifferential (a b : Vertex) (x : ResolutionGrid → G) (p : ResolutionGrid) : G :=
  gridMask a b p
    ((if p.1.val < 4 then gridMask a b (gridRightNext p) (x (gridRightNext p)) else 0) +
      (if p.2.val < 4 then
        let c := gridMask a b (gridLeftNext p) (x (gridLeftNext p))
        if p.1.val % 2 = 0 then c else -c
      else 0))

/-- Contract along the right factor if it is an identity pair, otherwise along the left. -/
def gridContraction (a b : Vertex) (x : ResolutionGrid → G) (p : ResolutionGrid) : G :=
  gridMask a b p
    (if b.val ≠ 0 then
      if p.1.val = rightEndpointDegree b + 1 then
        gridMask a b (gridRightPrevious p) (x (gridRightPrevious p))
      else 0
    else if a.val ≠ 6 ∧ p.2.val = leftEndpointDegree a + 1 then
      gridMask a b (gridLeftPrevious p) (x (gridLeftPrevious p))
    else 0)

theorem gridDifferential_map (f : G →+ H) (a b : Vertex) (x : ResolutionGrid → G)
    (p : ResolutionGrid) :
    f (gridDifferential a b x p) = gridDifferential a b (f ∘ x) p := by
  unfold gridDifferential gridMask
  split_ifs <;> simp only [map_zero, map_add, map_neg, Function.comp_apply]

theorem gridContraction_map (f : G →+ H) (a b : Vertex) (x : ResolutionGrid → G)
    (p : ResolutionGrid) :
    f (gridContraction a b x p) = gridContraction a b (f ∘ x) p := by
  unfold gridContraction gridMask
  split_ifs <;> simp only [map_zero, Function.comp_apply]

def gridUnit (q p : ResolutionGrid) : ℤ := if p = q then 1 else 0

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem gridDifferential_sq (a b : Vertex) (p q : ResolutionGrid) :
    gridDifferential a b (gridDifferential a b (gridUnit q)) p = 0 := by
  fin_cases a <;> fin_cases b <;> revert p q <;> decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem gridContraction_identity (a b : Vertex) (p q : ResolutionGrid) :
    gridDifferential a b (gridContraction a b (gridUnit q)) p +
      gridContraction a b (gridDifferential a b (gridUnit q)) p =
    if a.val = 6 ∧ b.val = 0 then 0 else gridMask a b p (gridUnit q p) := by
  fin_cases a <;> fin_cases b <;> revert p q <;> decide

end MO300462
