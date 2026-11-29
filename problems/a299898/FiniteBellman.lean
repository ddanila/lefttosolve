import BaseTable

namespace A299898

open OMA.S_oeis_a299898

def smallCoordinates : List (Fin 3 → ℤ) :=
  (List.range 4).flatMap fun (x : ℕ) => (List.range 4).flatMap fun (y : ℕ) =>
    (List.range 4).map fun (z : ℕ) => ![(x : ℤ), (y : ℤ), (z : ℤ)]

theorem smallCoordinates_complete (x : Fin 3 → ℤ)
    (bound : ∀ k, 0 ≤ x k ∧ x k ≤ 3) : x ∈ smallCoordinates := by
  have coord (k : Fin 3) : ((x k).toNat : ℤ) = x k :=
    Int.toNat_of_nonneg (bound k).1
  have lt (k : Fin 3) : (x k).toNat < 4 := by
    have h := (bound k).2
    have eq := coord k
    omega
  simp only [smallCoordinates, List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨(x 0).toNat, lt 0, (x 1).toNat, lt 1, (x 2).toNat, lt 2, ?_⟩
  funext k
  fin_cases k <;> simp [coord]

def atCell (u : ℕ) (z : Vec) : Vertex := (u, z.x, z.y, z.z)

@[simp] theorem cell_atCell (u : ℕ) (z : Vec) : cell (atCell u z) = z := by
  cases z
  rfl

@[simp] theorem atCell_cell (v : Vertex) : atCell v.1 (cell v) = v := by
  rcases v with ⟨u, x, y, z⟩
  rfl

def checkBaseCell (z : Vec) : Bool :=
  (List.range 72).all fun k =>
    checkBellmanAt (executableDistance baseDistance) (atCell (k+1) z)

def checkSmallCone (c : Cone) : Bool :=
  smallCoordinates.all fun coordinates => checkBaseCell (c.point coordinates)

theorem finite_bellman_of_checked (pairs : PairsChecked)
    (checked : ∀ c ∈ cones, checkSmallCone c = true) :
    ∀ v, ArchivedVertex v → ConeSmall v → BellmanAt (candidateDistance baseDistance) v := by
  intro v valid small
  obtain ⟨c, member, coordinates, p, bounds⟩ := small
  have checkCell : checkBaseCell (c.point coordinates) = true :=
    List.all_eq_true.mp (checked c member) coordinates (smallCoordinates_complete coordinates bounds)
  have vertexRange : v.1-1 ∈ List.range 72 := by
    have upper := valid.2
    simp only [List.mem_range]
    omega
  have checkVertex :=
    List.all_eq_true.mp checkCell (v.1-1) vertexRange
  have index : v.1 - 1 + 1 = v.1 := by have h := valid.1; omega
  change checkBellmanAt _ (atCell (v.1-1+1) (c.point coordinates)) = true at checkVertex
  rw [index, p, atCell_cell] at checkVertex
  have sound := checkBellmanAt_sound _ _ checkVertex
  have same : executableDistance baseDistance = candidateDistance baseDistance :=
    funext (executableDistance_eq baseDistance pairs)
  rwa [same] at sound

set_option maxHeartbeats 0 in
theorem origin_cell_checked : checkBaseCell ⟨0, 0, 0⟩ = true := by
  decide +kernel

#print axioms origin_cell_checked
#print axioms finite_bellman_of_checked

end A299898
