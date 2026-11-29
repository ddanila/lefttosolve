import DistanceFormula

namespace A299898

theorem point_scale (c : Cone) (x : Fin 3 → ℤ) (k : ℤ) :
    c.point (fun i => k * x i) = (c.point x).scale k := by
  apply vec_eq_of_fields <;> simp [Cone.point, Vec.add, Vec.scale] <;> ring

theorem positive_coordinate_shared
    (a b : Cone) (checked : checkGroupedPair a b = true)
    (det : b.determinant = 1 ∨ b.determinant = -1) (x y : Fin 3 → ℤ)
    (same : a.point x = b.point y) (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k)
    (i : Fin 3) (positive : 0 < x i) :
    ∃ j, a.shared b i = some j ∧ 0 < y j := by
  have zeroMem : (⟨0, 0, 0⟩ : Vec) ∈ shifts := by simp [shifts]
  have neighbor : b.point (fun k => 4 * y k) =
      (a.point (fun k => 4 * x k)).add ⟨0, 0, 0⟩ := by
    rw [point_scale, point_scale, same]
    apply vec_eq_of_fields <;> simp [Vec.add]
  obtain ⟨j, shared, enough, _⟩ := cutoff_translates_neighbor a b checked det _ zeroMem
    (fun k => 4 * x k) (fun k => 4 * y k) neighbor
    (fun k => by have := hx k; omega) (fun k => by have := hy k; omega)
    i (by omega)
  exact ⟨j, shared, by omega⟩

theorem ray_vector_injective (c : Cone) (det : c.determinant = 1 ∨ c.determinant = -1)
    {i j : Fin 3} (same : (c.ray i).vector = (c.ray j).vector) : i = j := by
  have equal := congrArg (c.dual j).dot same
  rw [dual_dot_ray c det, dual_dot_ray c det] at equal
  by_contra ne
  simp [ne] at equal

def subtractCoordinate (x : Fin 3 → ℤ) (i : Fin 3) (k : ℤ) : Fin 3 → ℤ :=
  fun j => x j - if j = i then k else 0

theorem point_subtract (c : Cone) (x : Fin 3 → ℤ) (i : Fin 3) (k : ℤ) :
    c.point (subtractCoordinate x i k) =
      (c.point x).add ((c.ray i).vector.scale (-k)) := by
  apply vec_eq_of_fields <;> fin_cases i <;>
    simp [Cone.point, Cone.ray, Ray.vector, Vec.add, Vec.scale, subtractCoordinate] <;> ring

theorem shared_coordinate_le
    (a b : Cone) (checked : checkGroupedPair a b = true)
    (det : b.determinant = 1 ∨ b.determinant = -1) (x y : Fin 3 → ℤ)
    (same : a.point x = b.point y) (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k)
    (i j : Fin 3) (rayEq : (a.ray i).vector = (b.ray j).vector) :
    x i ≤ y j := by
  by_contra h
  have sameReduced : a.point (subtractCoordinate x i (y j)) =
      b.point (subtractCoordinate y j (y j)) := by rw [point_subtract, point_subtract, same, rayEq]
  have hxReduced : ∀ k, 0 ≤ subtractCoordinate x i (y j) k := by
    intro k
    by_cases eq : k = i
    · subst k
      simp [subtractCoordinate]
      omega
    · simpa [subtractCoordinate, eq] using hx k
  have hyReduced : ∀ k, 0 ≤ subtractCoordinate y j (y j) k := by
    intro k
    by_cases eq : k = j
    · subst k
      simp [subtractCoordinate]
    · simpa [subtractCoordinate, eq] using hy k
  have positive : 0 < subtractCoordinate x i (y j) i := by
    simp [subtractCoordinate]
    omega
  obtain ⟨k, shared, hk⟩ := positive_coordinate_shared a b checked det _ _
    sameReduced hxReduced hyReduced i positive
  have equal : k = j := ray_vector_injective b det ((shared_vector shared).symm.trans rayEq)
  subst k
  simp [subtractCoordinate] at hk

theorem shared_coordinate_eq
    (a b : Cone) (forward : checkGroupedPair a b = true)
    (backward : checkGroupedPair b a = true)
    (detA : a.determinant = 1 ∨ a.determinant = -1)
    (detB : b.determinant = 1 ∨ b.determinant = -1) (x y : Fin 3 → ℤ)
    (same : a.point x = b.point y) (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k)
    (i j : Fin 3) (rayEq : (a.ray i).vector = (b.ray j).vector) :
    x i = y j :=
  le_antisymm (shared_coordinate_le a b forward detB x y same hx hy i j rayEq)
    (shared_coordinate_le b a backward detA y x same.symm hy hx j i rayEq.symm)

def positiveIndices (x : Fin 3 → ℤ) : Finset (Fin 3) :=
  Finset.univ.filter fun i => 0 < x i

@[simp] theorem mem_positiveIndices (x : Fin 3 → ℤ) (i : Fin 3) :
    i ∈ positiveIndices x ↔ 0 < x i := by simp [positiveIndices]

theorem overlap_sum {R : Type*} [AddCommMonoid R]
    (a b : Cone) (forward : checkGroupedPair a b = true)
    (backward : checkGroupedPair b a = true)
    (detA : a.determinant = 1 ∨ a.determinant = -1)
    (detB : b.determinant = 1 ∨ b.determinant = -1) (x y : Fin 3 → ℤ)
    (same : a.point x = b.point y) (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k)
    (f g : Fin 3 → R)
    (terms : ∀ i j, a.shared b i = some j → x i = y j → f i = g j) :
    ∑ i ∈ positiveIndices x, f i = ∑ j ∈ positiveIndices y, g j := by
  classical
  let matchIndex (i : Fin 3) (hi : i ∈ positiveIndices x) :=
    Classical.choose (positive_coordinate_shared a b forward detB x y same hx hy i
      ((mem_positiveIndices x i).mp hi))
  have spec (i) (hi : i ∈ positiveIndices x) :
      a.shared b i = some (matchIndex i hi) ∧ 0 < y (matchIndex i hi) :=
    Classical.choose_spec (positive_coordinate_shared a b forward detB x y same hx hy i
      ((mem_positiveIndices x i).mp hi))
  apply Finset.sum_bij matchIndex
  · intro i hi
    exact (mem_positiveIndices y _).mpr (spec i hi).2
  · intro i hi k hk eq
    apply ray_vector_injective a detA
    rw [shared_vector (spec i hi).1, shared_vector (spec k hk).1, eq]
  · intro j hj
    obtain ⟨i, h, positive⟩ := positive_coordinate_shared b a backward detA y x same.symm
      hy hx j ((mem_positiveIndices y j).mp hj)
    have hi := (mem_positiveIndices x i).mpr positive
    refine ⟨i, hi, ray_vector_injective b detB ?_⟩
    exact (shared_vector (spec i hi).1).symm.trans (shared_vector h).symm
  · intro i hi
    have hs := (spec i hi).1
    apply terms i _ hs
    exact shared_coordinate_eq a b forward backward detA detB x y same hx hy i _
      (shared_vector hs)

theorem support_point_field (a : Cone) (x : Fin 3 → ℤ) (axis : Vec → ℤ)
    (axisAdd : ∀ v w, axis (v.add w) = axis v + axis w)
    (axisScale : ∀ t v, axis (v.scale t) = t * axis v) :
    axis (a.point (supportCoordinate x)) =
      ∑ i ∈ positiveIndices x, axis (a.ray i).vector := by
  simp [Cone.point, axisAdd, axisScale, supportCoordinate, positiveIndices,
    Finset.sum_filter, Fin.sum_univ_three, Cone.ray, ite_mul]

theorem distance_overlap (base : ℕ → Vec → ℕ) (u : ℕ)
    (a b : Cone) (ha : a ∈ cones) (hb : b ∈ cones)
    (forward : checkGroupedPair a b = true) (backward : checkGroupedPair b a = true)
    (detA : a.determinant = 1 ∨ a.determinant = -1)
    (detB : b.determinant = 1 ∨ b.determinant = -1)
    (x y : Fin 3 → ℤ) (same : a.point x = b.point y)
    (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k) :
    distanceInCone base u a x = distanceInCone base u b y := by
  have field (axis : Vec → ℤ) (axisAdd : ∀ v w, axis (v.add w) = axis v + axis w)
      (axisScale : ∀ t v, axis (v.scale t) = t * axis v) :
      axis (a.point (supportCoordinate x)) = axis (b.point (supportCoordinate y)) := by
    rw [support_point_field a x axis axisAdd axisScale,
      support_point_field b y axis axisAdd axisScale]
    exact overlap_sum a b forward backward detA detB x y same hx hy _ _ (fun _ _ hs _ => congrArg axis (shared_vector hs))
  have representative : a.point (supportCoordinate x) = b.point (supportCoordinate y) :=
    vec_eq_of_fields (field Vec.x (fun _ _ => rfl) (fun _ _ => rfl))
      (field Vec.y (fun _ _ => rfl) (fun _ _ => rfl))
      (field Vec.z (fun _ _ => rfl) (fun _ _ => rfl))
  have excess (c : Cone) (z : Fin 3 → ℤ) (hz : ∀ k, 0 ≤ z k) :
      (∑ k, (c.ray k).length * (z k - supportCoordinate z k).toNat) =
        ∑ k ∈ positiveIndices z, (c.ray k).length * (z k - 1).toNat := by
    rw [positiveIndices, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases positive : 0 < z k
    · simp [supportCoordinate, positive]
    · have zk : z k = 0 := by have := hz k; omega
      simp [supportCoordinate, zk]
  rw [distanceInCone, distanceInCone, representative, excess a x hx, excess b y hy]
  congr 1
  exact overlap_sum a b forward backward detA detB x y same hx hy _ _ (fun i j hs sameCoord => by rw [ray_length_eq a b ha hb i j hs, sameCoord])

#print axioms distance_overlap
#print axioms positive_coordinate_shared
#print axioms shared_coordinate_eq

end A299898
