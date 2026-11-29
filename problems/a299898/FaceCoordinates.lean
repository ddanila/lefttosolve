import BaseTable
import OpenFaces

namespace A299898

theorem dot_point (axis : Vec) (c : Cone) (x : Fin 3 → ℤ) :
    axis.dot (c.point x) = ∑ i, axis.dot (c.ray i).vector * x i := by
  simp [Vec.dot, Cone.point, Vec.add, Vec.scale, Fin.sum_univ_three, Cone.ray]
  ring

theorem coordinates_of_face (pairs : PairsChecked) (c : Cone) (hc : c ∈ cones)
    (mask : Fin 3 → ℤ) (z : Vec) (face : faceAt z = coneFace c mask) :
    let coordinates := fun i => (c.dual i).dot z
    (∀ i, 0 ≤ coordinates i) ∧ positiveIndices coordinates = positiveIndices mask := by
  obtain ⟨b, hb, y, point, hy⟩ := cone_coverage z
  have rays : coneFace b y = coneFace c mask :=
    (faceAt_of_cone pairs z b hb y point hy).symm.trans face
  have nonneg : ∀ i, 0 ≤ (c.dual i).dot z := by
    intro i
    rw [← point, dot_point]
    apply Finset.sum_nonneg
    intro k _
    rcases eq_or_lt_of_le (hy k) with zero | pos
    · rw [← zero, mul_zero]
    · have inFace : b.ray k ∈ coneFace b y :=
        Finset.mem_image.mpr ⟨k, (mem_positiveIndices y k).mpr pos, rfl⟩
      rw [rays] at inFace
      obtain ⟨j, _, equal⟩ := Finset.mem_image.mp inFace
      rw [← equal, dual_dot_ray c (cone_det hc)]
      split <;> simp [hy k]
  have cPoint := point_of_dual c (cone_det hc) z
  have cFace := (faceAt_of_cone pairs z c hc _ cPoint nonneg).symm.trans face
  refine ⟨nonneg, ?_⟩
  apply Finset.Subset.antisymm
  · intro i hi
    have h : c.ray i ∈ coneFace c (fun k => (c.dual k).dot z) :=
      Finset.mem_image.mpr ⟨i, hi, rfl⟩
    rw [cFace] at h
    obtain ⟨j, hj, eq⟩ := Finset.mem_image.mp h
    have e : j = i := ray_vector_injective c (cone_det hc) (congrArg Ray.vector eq)
    simpa [e] using hj
  · intro i hi
    have h : c.ray i ∈ coneFace c mask := Finset.mem_image.mpr ⟨i, hi, rfl⟩
    rw [← cFace] at h
    obtain ⟨j, hj, eq⟩ := Finset.mem_image.mp h
    have e : j = i := ray_vector_injective c (cone_det hc) (congrArg Ray.vector eq)
    simpa [e] using hj

abbrev SupportedCoordinates (mask : Fin 3 → ℤ) :=
  {x : Fin 3 → ℤ // (∀ i, 0 ≤ x i) ∧ positiveIndices x = positiveIndices mask}

abbrev FacePoints (f : Finset Ray) := {z : Vec // faceAt z = f}

noncomputable def faceEquiv (pairs : PairsChecked) (c : Cone) (hc : c ∈ cones)
    (mask : Fin 3 → ℤ) : SupportedCoordinates mask ≃ FacePoints (coneFace c mask) where
  toFun x := ⟨c.point x.1, by
    rw [faceAt_of_cone pairs _ c hc x.1 rfl x.2.1, coneFace, coneFace, x.2.2]⟩
  invFun z := ⟨fun i => (c.dual i).dot z.1, coordinates_of_face pairs c hc mask z.1 z.2⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    exact point_coord c (cone_det hc) x.1 i
  right_inv z := by
    apply Subtype.ext
    exact point_of_dual c (cone_det hc) z.1

theorem representative_of_support (c : Cone) (x mask : Fin 3 → ℤ)
    (same : positiveIndices x = positiveIndices mask) :
    c.point (supportCoordinate x) = c.point (supportCoordinate mask) := by
  congr 1
  funext i
  have positive : (0 < x i) ↔ (0 < mask i) := by
    rw [← mem_positiveIndices, ← mem_positiveIndices, same]
  simp only [supportCoordinate, positive]

theorem height_at_face (pairs : PairsChecked) (u : ℕ) (c : Cone) (hc : c ∈ cones)
    (mask : Fin 3 → ℤ) (x : SupportedCoordinates mask) :
    candidateDistance baseDistance (u, (c.point x.1).x, (c.point x.1).y, (c.point x.1).z) =
      baseDistance u (c.point (supportCoordinate mask)) +
        ∑ k, (c.ray k).length * (x.1 k - supportCoordinate x.1 k).toNat := by
  let z := c.point x.1
  let v : OMA.S_oeis_a299898.Vertex := (u, z.x, z.y, z.z)
  have coord : cell v = z := vec_eq_of_fields rfl rfl rfl
  change candidateDistance baseDistance v = _
  rw [candidateDistance_of_cone baseDistance pairs v c hc x.1 coord.symm x.2.1]
  unfold distanceInCone
  rw [representative_of_support c x.1 mask x.2.2]

abbrev FaceMultiplicity (mask : Fin 3 → ℤ) := ↥(positiveIndices mask) → ℕ

def putMultiplicity (mask : Fin 3 → ℤ) (counts : FaceMultiplicity mask) (i : Fin 3) : ℤ :=
  if h : i ∈ positiveIndices mask then (counts ⟨i, h⟩ : ℤ) + 1 else 0

theorem putMultiplicity_supported (mask : Fin 3 → ℤ) (counts : FaceMultiplicity mask) :
    (∀ i, 0 ≤ putMultiplicity mask counts i) ∧
      positiveIndices (putMultiplicity mask counts) = positiveIndices mask := by
  constructor
  · intro i
    unfold putMultiplicity
    split <;> omega
  · ext i
    by_cases h : i ∈ positiveIndices mask
    · rw [mem_positiveIndices]
      simp only [putMultiplicity, dif_pos h]
      exact iff_of_true (by omega) h
    · rw [mem_positiveIndices]
      simp [putMultiplicity, h]

def excessEquiv (mask : Fin 3 → ℤ) :
    SupportedCoordinates mask ≃ FaceMultiplicity mask where
  toFun x i := (x.1 i - 1).toNat
  invFun counts := ⟨putMultiplicity mask counts, putMultiplicity_supported mask counts⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    by_cases h : i ∈ positiveIndices mask
    · have pos : 0 < x.1 i := (mem_positiveIndices x.1 i).mp (by rw [x.2.2]; exact h)
      simp only [putMultiplicity, dif_pos h]
      have conv : ((x.1 i - 1).toNat : ℤ) = x.1 i - 1 :=
        Int.toNat_of_nonneg (by omega)
      omega
    · have neg : ¬ 0 < x.1 i := by rw [← mem_positiveIndices, x.2.2]; exact h
      have nonneg := x.2.1 i
      simp only [putMultiplicity, dif_neg h]
      omega
  right_inv counts := by
    funext i
    simp [putMultiplicity, i.property]

def multiplicityWeight (c : Cone) (mask : Fin 3 → ℤ) (counts : FaceMultiplicity mask) : ℕ :=
  ∑ k : ↥(positiveIndices mask), (c.ray k).length * counts k

theorem excess_weight (c : Cone) (mask : Fin 3 → ℤ) (x : SupportedCoordinates mask) :
    (∑ k, (c.ray k).length * (x.1 k - supportCoordinate x.1 k).toNat) =
      multiplicityWeight c mask (excessEquiv mask x) := by
  have same (k : Fin 3) : k ∈ positiveIndices mask ↔ 0 < x.1 k := by
    exact (Iff.of_eq (congrArg (fun s : Finset (Fin 3) => k ∈ s) x.2.2.symm)).trans
      (mem_positiveIndices x.1 k)
  have sumEq :
      (∑ k, (c.ray k).length * (x.1 k - supportCoordinate x.1 k).toNat) =
        ∑ k ∈ positiveIndices mask, (c.ray k).length * (x.1 k - 1).toNat := by
    simp only [positiveIndices, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases yes : 0 < mask k
    · have pos := (same k).mp ((mem_positiveIndices mask k).mpr yes)
      simp [yes, supportCoordinate, pos]
    · have notPos : ¬ 0 < x.1 k := fun h => yes ((mem_positiveIndices mask k).mp ((same k).mpr h))
      have zero : x.1 k = 0 := by have := x.2.1 k; omega
      simp [yes, supportCoordinate, zero]
  rw [sumEq, multiplicityWeight, Finset.univ_eq_attach]
  exact (Finset.sum_attach _ (fun k => (c.ray k).length * (x.1 k - 1).toNat)).symm

theorem height_from_multiplicities (pairs : PairsChecked) (u : ℕ) (c : Cone) (hc : c ∈ cones)
    (mask : Fin 3 → ℤ) (counts : FaceMultiplicity mask) :
    let z := c.point (putMultiplicity mask counts)
    candidateDistance baseDistance (u, z.x, z.y, z.z) =
      baseDistance u (c.point (supportCoordinate mask)) + multiplicityWeight c mask counts := by
  let x := (excessEquiv mask).symm counts
  change candidateDistance baseDistance
    (u, (c.point x.1).x, (c.point x.1).y, (c.point x.1).z) = _
  rw [height_at_face pairs u c hc mask x, excess_weight c mask x]
  simp [x]

noncomputable def faceShellEquiv (pairs : PairsChecked) (u n : ℕ)
    (c : Cone) (hc : c ∈ cones) (mask : Fin 3 → ℤ) :
    { counts : FaceMultiplicity mask //
      baseDistance u (c.point (supportCoordinate mask)) + multiplicityWeight c mask counts = n } ≃
    { z : FacePoints (coneFace c mask) //
      candidateDistance baseDistance (u, z.1.x, z.1.y, z.1.z) = n } :=
  Equiv.subtypeEquiv ((excessEquiv mask).symm.trans (faceEquiv pairs c hc mask)) (by
    intro counts
    change _ ↔ candidateDistance baseDistance
      (u, (c.point (putMultiplicity mask counts)).x, (c.point (putMultiplicity mask counts)).y,
        (c.point (putMultiplicity mask counts)).z) = n
    rw [height_from_multiplicities pairs u c hc mask counts])

#print axioms faceShellEquiv
#print axioms height_from_multiplicities
#print axioms excessEquiv
#print axioms faceEquiv
#print axioms height_at_face

end A299898
