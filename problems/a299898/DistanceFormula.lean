import ConeCoordinates
import GroupedCutoff

namespace A299898

def supportCoordinate (x : Fin 3 → ℤ) (k : Fin 3) : ℤ :=
  if 0 < x k then 1 else 0

def distanceInCone (base : ℕ → Vec → ℕ) (u : ℕ) (c : Cone) (x : Fin 3 → ℤ) : ℕ :=
  base u (c.point (supportCoordinate x)) +
    ∑ k, (c.ray k).length * (x k - supportCoordinate x k).toNat

theorem distanceInCone_remove (base : ℕ → Vec → ℕ) (u : ℕ) (c : Cone)
    (x : Fin 3 → ℤ) (i : Fin 3)
    (nonneg : ∀ k, 0 ≤ x k) (large : 2 ≤ x i) :
    distanceInCone base u c x =
      distanceInCone base u c (removeCoordinate x i) + (c.ray i).length := by
  have supportEq : supportCoordinate (removeCoordinate x i) = supportCoordinate x := by
    funext k
    simp only [supportCoordinate, (coordinates_remove x i nonneg large).2 k]
  have localEq : (x i - supportCoordinate x i).toNat =
      (removeCoordinate x i i - supportCoordinate x i).toNat + 1 := by
    simp [removeCoordinate, supportCoordinate, show 0 < x i by omega]
    omega
  simp only [distanceInCone, supportEq]
  let original := fun k => (c.ray k).length * (x k - supportCoordinate x k).toNat
  let reduced := fun k => (c.ray k).length *
    (removeCoordinate x i k - supportCoordinate x k).toNat
  change base u (c.point (supportCoordinate x)) + (∑ k, original k) =
    base u (c.point (supportCoordinate x)) + (∑ k, reduced k) + (c.ray i).length
  rw [← Finset.sum_erase_add _ original (Finset.mem_univ i),
    ← Finset.sum_erase_add _ reduced (Finset.mem_univ i)]
  have rest : ∑ k ∈ Finset.univ.erase i, original k = ∑ k ∈ Finset.univ.erase i, reduced k := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [original, reduced, removeCoordinate, (Finset.mem_erase.mp hk).1]
  have term : original i = reduced i + (c.ray i).length := by
    simp [original, reduced, localEq, Nat.mul_add]
  rw [rest, term]
  omega

theorem cutoff_translates_neighbor (a b : Cone) (checked : checkGroupedPair a b = true)
    (det : b.determinant = 1 ∨ b.determinant = -1)
    (shift : Vec) (shiftMem : shift ∈ shifts) (x y : Fin 3 → ℤ)
    (neighbor : b.point y = (a.point x).add shift)
    (nonnegX : ∀ k, 0 ≤ x k) (nonnegY : ∀ k, 0 ≤ y k)
    (i : Fin 3) (large : 4 ≤ x i) :
    ∃ j, a.shared b i = some j ∧ 2 ≤ y j ∧
      b.point (removeCoordinate y j) =
        (b.point y).add ((a.ray i).vector.scale (-1)) := by
  have eval : ∀ k, (targetRows a b shift k).value x = y k := by
    intro k
    rw [targetRows_value, ← neighbor, point_coord b det]
  obtain ⟨j, shared, enough⟩ := grouped_pair_large_coordinate a b checked shift shiftMem i
    x nonnegX (fun k => by rw [eval]; exact nonnegY k) large
  rw [eval] at enough
  exact ⟨j, shared, enough, by rw [point_remove, shared_vector shared]⟩

/-- Cycle length as a function of the primitive translation. -/
def rayLength : ℤ → ℤ → ℤ → ℕ
  | -3, 2, -1 => 21
  | -2, 1, -1 => 16
  | -2, 1, 0 => 16
  | -2, 2, -1 => 16
  | -1, -2, 1 => 21
  | -1, -1, 0 => 16
  | -1, -1, 1 => 16
  | -1, 0, -1 => 12
  | -1, 0, 0 => 9
  | -1, 0, 1 => 12
  | -1, 1, -2 => 16
  | -1, 1, -1 => 9
  | -1, 1, 0 => 9
  | -1, 1, 1 => 16
  | -1, 2, -3 => 21
  | -1, 2, -2 => 16
  | -1, 2, -1 => 12
  | -1, 2, 0 => 16
  | -1, 2, 1 => 21
  | 0, -2, 1 => 16
  | 0, -1, -1 => 16
  | 0, -1, 0 => 9
  | 0, -1, 1 => 9
  | 0, -1, 2 => 16
  | 0, 0, -1 => 9
  | 0, 0, 1 => 9
  | 0, 1, -2 => 16
  | 0, 1, -1 => 9
  | 0, 1, 0 => 9
  | 0, 1, 1 => 16
  | 0, 2, -1 => 16
  | 1, -2, -1 => 21
  | 1, -2, 0 => 16
  | 1, -2, 1 => 12
  | 1, -2, 2 => 16
  | 1, -2, 3 => 21
  | 1, -1, -1 => 16
  | 1, -1, 0 => 9
  | 1, -1, 1 => 9
  | 1, -1, 2 => 16
  | 1, 0, -1 => 12
  | 1, 0, 0 => 9
  | 1, 0, 1 => 12
  | 1, 1, -1 => 16
  | 1, 1, 0 => 16
  | 1, 2, -1 => 21
  | 2, -3, 4 => 30
  | 2, -2, 1 => 16
  | 2, -1, 0 => 16
  | 2, -1, 1 => 16
  | 3, -2, 1 => 21
  | _, _, _ => 0

set_option maxHeartbeats 0 in
theorem ray_lengths_checked :
    cones.all (fun c => (List.finRange 3).all fun k =>
      let r := c.ray k
      r.length == rayLength r.x r.y r.z) = true := by
  decide +kernel

theorem ray_length_eq (a b : Cone) (ha : a ∈ cones) (hb : b ∈ cones)
    (i j : Fin 3) (shared : a.shared b i = some j) :
    (a.ray i).length = (b.ray j).length := by
  have lengthSpec (c : Cone) (member : c ∈ cones) (k : Fin 3) :
      (c.ray k).length = rayLength (c.ray k).x (c.ray k).y (c.ray k).z := by
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp ray_lengths_checked c member)
      k (List.mem_finRange k))
  rw [lengthSpec a ha i, lengthSpec b hb j]
  exact congrArg (fun v : Vec => rayLength v.x v.y v.z) (shared_vector shared)

theorem remove_preserves_edge_difference (base : ℕ → Vec → ℕ)
    (u v : ℕ) (a b : Cone) (ha : a ∈ cones) (hb : b ∈ cones)
    (checked : checkGroupedPair a b = true)
    (det : b.determinant = 1 ∨ b.determinant = -1)
    (shift : Vec) (shiftMem : shift ∈ shifts) (x y : Fin 3 → ℤ)
    (neighbor : b.point y = (a.point x).add shift)
    (nonnegX : ∀ k, 0 ≤ x k) (nonnegY : ∀ k, 0 ≤ y k)
    (i : Fin 3) (large : 4 ≤ x i) :
    ∃ j,
      b.point (removeCoordinate y j) = (a.point (removeCoordinate x i)).add shift ∧
      (∀ k, 0 ≤ removeCoordinate y j k) ∧
      distanceInCone base u a x =
        distanceInCone base u a (removeCoordinate x i) + (a.ray i).length ∧
      distanceInCone base v b y =
        distanceInCone base v b (removeCoordinate y j) + (a.ray i).length := by
  obtain ⟨j, shared, enough, eq⟩ := cutoff_translates_neighbor a b checked det shift
    shiftMem x y neighbor nonnegX nonnegY i large
  refine ⟨j, ?_, (coordinates_remove y j nonnegY enough).1,
    distanceInCone_remove base u a x i nonnegX (by omega), ?_⟩
  · rw [eq, neighbor, point_remove]
    apply vec_eq_of_fields <;> simp [Vec.add] <;> omega
  · rw [distanceInCone_remove base v b y j nonnegY enough, ray_length_eq a b ha hb i j shared]

#print axioms remove_preserves_edge_difference
#print axioms distanceInCone_remove
#print axioms cutoff_translates_neighbor
#print axioms ray_length_eq

end A299898
