import Coverage
import Bellman

namespace A299898

open OMA.S_oeis_a299898

def ArchivedVertex (v : Vertex) : Prop := 1 ≤ v.1 ∧ v.1 ≤ 72

def cell (v : Vertex) : Vec := ⟨v.2.1, v.2.2.1, v.2.2.2⟩

def offset (z : Vec) : Translation := (z.x, z.y, z.z)

theorem endpoints_valid :
    edges.all (fun (u, v, _, _, _) => decide (1 ≤ u ∧ u ≤ 72 ∧ 1 ≤ v ∧ v ≤ 72)) =
      true := by decide +kernel

private instance : LawfulBEq Vec where
  eq_of_beq := by
    rintro ⟨ax, ay, az⟩ ⟨bx, byy, bz⟩ eq
    simp [BEq.beq, instBEqVec.beq] at eq
    simp_all
  rfl := by
    rintro ⟨x, y, z⟩
    simp [BEq.beq, instBEqVec.beq]

theorem edge_valid_and_shift {u v : Vertex} (edge : v ∈ neighbors u) :
    ArchivedVertex u ∧ ArchivedVertex v ∧
      ∃ shift ∈ shifts, cell u = (cell v).add shift := by
  simp only [neighbors, List.mem_toFinset, List.mem_flatMap] at edge
  obtain ⟨⟨i, j, dx, dy, dz⟩, listed, edge⟩ := edge
  have valid := List.all_eq_true.mp endpoints_valid _ listed
  have shiftsOk := List.all_eq_true.mp archived_shifts_checked _ listed
  change decide (1 ≤ i ∧ i ≤ 72 ∧ 1 ≤ j ∧ j ≤ 72) = true at valid
  change (shifts.contains ⟨dx, dy, dz⟩ && shifts.contains ⟨-dx, -dy, -dz⟩) = true at shiftsOk
  simp only [decide_eq_true_eq] at valid
  have pos : (⟨dx, dy, dz⟩ : Vec) ∈ shifts :=
    List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp shiftsOk).1
  have neg : (⟨-dx, -dy, -dz⟩ : Vec) ∈ shifts :=
    List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp shiftsOk).2
  simp only [List.mem_append] at edge
  rcases edge with h | h
  · by_cases source : u.1 = i
    · simp only [if_pos source, List.mem_singleton] at h
      subst v
      refine ⟨⟨by omega, by omega⟩, ⟨valid.2.2.1, valid.2.2.2⟩,
        ⟨-dx, -dy, -dz⟩, neg, ?_⟩
      apply vec_eq_of_fields <;> simp [cell, Vec.add]
    · simp [source] at h
  · by_cases source : u.1 = j
    · simp only [if_pos source, List.mem_singleton] at h
      subst v
      refine ⟨⟨by omega, by omega⟩, ⟨valid.1, valid.2.1⟩, ⟨dx, dy, dz⟩, pos, ?_⟩
      apply vec_eq_of_fields <;> simp [cell, Vec.add]
    · simp [source] at h

theorem neighbor_symm {u v : Vertex} (h : v ∈ neighbors u) : u ∈ neighbors v := by
  simp only [neighbors, List.mem_toFinset, List.mem_flatMap] at h ⊢
  obtain ⟨⟨a, b, dx, dy, dz⟩, listed, h⟩ := h
  refine ⟨⟨a, b, dx, dy, dz⟩, listed, ?_⟩
  simp only [List.mem_append] at h ⊢
  rcases h with h | h
  · by_cases e : u.1 = a
    · simp only [if_pos e, List.mem_singleton] at h
      subst v
      right
      simp [← e]
    · simp [e] at h
  · by_cases e : u.1 = b
    · simp only [if_pos e, List.mem_singleton] at h
      subst v
      left
      simp [← e]
    · simp [e] at h

abbrev PairsChecked := ∀ a b : Cone, a ∈ cones → b ∈ cones → checkGroupedPair a b = true

theorem cone_det {c : Cone} (mem : c ∈ cones) : c.determinant = 1 ∨ c.determinant = -1 := by
  simpa using (Bool.and_eq_true_iff.mp (List.all_eq_true.mp cone_data_valid c mem)).1

theorem cone_ray_positive {c : Cone} (mem : c ∈ cones) (i : Fin 3) : 0 < (c.ray i).length := by
  exact of_decide_eq_true (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp cone_data_valid c mem)).2 i (List.mem_finRange i))

noncomputable def candidateDistance (base : ℕ → Vec → ℕ) (v : Vertex) : ℕ :=
  let witness := cone_coverage (cell v)
  distanceInCone base v.1 (Classical.choose witness)
    (Classical.choose (Classical.choose_spec witness).2)

theorem candidateDistance_of_cone (base : ℕ → Vec → ℕ) (checked : PairsChecked)
    (v : Vertex) (a : Cone) (ha : a ∈ cones) (x : Fin 3 → ℤ)
    (point : a.point x = cell v) (nonneg : ∀ k, 0 ≤ x k) :
    candidateDistance base v = distanceInCone base v.1 a x := by
  let cover := cone_coverage (cell v)
  let b := Classical.choose cover
  have hb : b ∈ cones := (Classical.choose_spec cover).1
  let y := Classical.choose (Classical.choose_spec cover).2
  have hy : b.point y = cell v ∧ ∀ k, 0 ≤ y k :=
    Classical.choose_spec (Classical.choose_spec cover).2
  exact distance_overlap base v.1 b a hb ha (checked b a hb ha) (checked a b ha hb)
    (cone_det hb) (cone_det ha) y x (hy.1.trans point.symm) hy.2 nonneg

def containsCell (z : Vec) (c : Cone) : Bool :=
  (List.finRange 3).all fun k => decide (0 ≤ (c.dual k).dot z)

def executableDistance (base : ℕ → Vec → ℕ) (v : Vertex) : ℕ :=
  match cones.find? (containsCell (cell v)) with
  | none => 0
  | some c => distanceInCone base v.1 c (fun k => (c.dual k).dot (cell v))

theorem executableDistance_eq (base : ℕ → Vec → ℕ) (checked : PairsChecked)
    (v : Vertex) : executableDistance base v = candidateDistance base v := by
  cases h : cones.find? (containsCell (cell v)) with
  | none =>
    obtain ⟨c, member, x, p, nonneg⟩ := cone_coverage (cell v)
    have contained : containsCell (cell v) c = true := by
      apply List.all_eq_true.mpr
      intro k _
      simpa [← p, point_coord c (cone_det member)] using nonneg k
    exact False.elim ((List.find?_eq_none.mp h c member) contained)
  | some c =>
    have member := List.mem_of_find?_eq_some h
    have nonneg : ∀ k, 0 ≤ (c.dual k).dot (cell v) := by
      have pass : containsCell (cell v) c = true := List.find?_some h
      intro k
      exact of_decide_eq_true (List.all_eq_true.mp pass k (List.mem_finRange k))
    rw [executableDistance, h]
    exact (candidateDistance_of_cone base checked v c member _
      (point_of_dual c (cone_det member) _) nonneg).symm

theorem cell_translate (t : Vec) (v : Vertex) :
    cell (translate (offset t) v) = (cell v).add t := rfl

theorem candidate_predecessor_remove (base : ℕ → Vec → ℕ) (checked : PairsChecked)
    {u v : Vertex} (edge : v ∈ neighbors u) (a : Cone) (ha : a ∈ cones)
    (x : Fin 3 → ℤ) (point : a.point x = cell v) (nonneg : ∀ k, 0 ≤ x k)
    (i : Fin 3) (large : 4 ≤ x i) :
    candidateDistance base u =
      candidateDistance base (translate (offset ((a.ray i).vector.scale (-1))) u) +
        (a.ray i).length := by
  obtain ⟨_, _, shift, shiftMem, displacement⟩ := edge_valid_and_shift edge
  obtain ⟨b, hb, y, hy, nonnegY⟩ := cone_coverage (cell u)
  have neighbor : b.point y = (a.point x).add shift := by rw [hy, point, displacement]
  obtain ⟨j, shared, enough, removed⟩ := cutoff_translates_neighbor a b
    (checked a b ha hb) (cone_det hb) shift shiftMem x y neighbor nonneg nonnegY i large
  rw [candidateDistance_of_cone base checked u b hb y hy nonnegY,
    candidateDistance_of_cone base checked _ b hb (removeCoordinate y j)
      (by rw [removed, cell_translate, hy]) (coordinates_remove y j nonnegY enough).1,
    distanceInCone_remove base u.1 b y j nonnegY enough, ray_length_eq a b ha hb i j shared]
  rfl

def ConeSmall (v : Vertex) : Prop :=
  ∃ c ∈ cones, ∃ x : Fin 3 → ℤ,
    c.point x = cell v ∧ ∀ k, 0 ≤ x k ∧ x k ≤ 3

theorem global_bellman (base : ℕ → Vec → ℕ) (checked : PairsChecked)
    (finite : ∀ v, ArchivedVertex v → ConeSmall v → BellmanAt (candidateDistance base) v)
    (v : Vertex) (valid : ArchivedVertex v) : BellmanAt (candidateDistance base) v := by
  induction v using WellFounded.induction (measure (candidateDistance base)).wf with
  | h v ih =>
    by_cases small : ConeSmall v
    · exact finite v valid small
    · obtain ⟨a, ha, x, point, nonneg⟩ := cone_coverage (cell v)
      have large : ∃ i, 4 ≤ x i := by
        by_contra no
        push Not at no
        exact small ⟨a, ha, x, point, fun k => ⟨nonneg k, by have := no k; omega⟩⟩
      obtain ⟨i, hi⟩ := large
      let ray := (a.ray i).vector
      let t := offset (ray.scale (-1))
      let w := translate t v
      have wPoint : a.point (removeCoordinate x i) = cell w := by
        rw [point_remove, point, show cell w = (cell v).add (ray.scale (-1)) from rfl]
      have wNonneg := (coordinates_remove x i nonneg (by omega)).1
      have diff : candidateDistance base v = candidateDistance base w + (a.ray i).length := by
        rw [candidateDistance_of_cone base checked v a ha x point nonneg,
          candidateDistance_of_cone base checked w a ha (removeCoordinate x i) wPoint wNonneg]
        exact distanceInCone_remove base v.1 a x i nonneg (by omega)
      have notSeed (p : Vertex) (z : Fin 3 → ℤ) (pPoint : a.point z = cell p)
          (pos : 0 < z i) : p ≠ seed := by
        intro h
        have coord := point_coord a (cone_det ha) z i
        rw [pPoint, h] at coord
        simp [cell, Vec.dot] at coord
        omega
      apply bellman_of_translation (candidateDistance base)
        (notSeed v x point (by omega))
        (notSeed w (removeCoordinate x i) wPoint (by simp [removeCoordinate]; omega))
        (translate t) (a.ray i).length diff
      · intro u edge
        exact ⟨(mem_neighbors_translate t u v).2 edge,
          candidate_predecessor_remove base checked edge a ha x point nonneg i hi⟩
      · intro q edge
        let u := translate (offset ray) q
        have inv : translate t u = q := by
          rcases q with ⟨q, qx, qy, qz⟩
          simp [t, u, translate, offset, Vec.scale]
        have oldEdge : v ∈ neighbors u := (mem_neighbors_translate t u v).1 (by
          change w ∈ neighbors (translate t u)
          rwa [inv])
        refine ⟨u, oldEdge, ?_⟩
        have eq := candidate_predecessor_remove base checked oldEdge a ha x point nonneg i hi
        change candidateDistance base u = candidateDistance base (translate t u) + _ at eq
        rwa [inv] at eq
      · have hpos := cone_ray_positive ha i
        exact ih w (show candidateDistance base w < candidateDistance base v by omega) valid

theorem ball_iff_candidate (base : ℕ → Vec → ℕ) (checked : PairsChecked)
    (finite : ∀ v, ArchivedVertex v → ConeSmall v → BellmanAt (candidateDistance base) v)
    (n : ℕ) (v : Vertex) :
    v ∈ ball n ↔ ArchivedVertex v ∧ candidateDistance base v ≤ n := by
  have atValid := global_bellman base checked finite
  induction n generalizing v with
  | zero =>
    simp only [ball, Finset.mem_singleton, Nat.le_zero]
    constructor
    · rintro rfl
      have h : ArchivedVertex seed := by simp [ArchivedVertex]
      exact ⟨h, (atValid seed h).1.mpr rfl⟩
    · exact fun ⟨valid, zero⟩ => (atValid v valid).1.mp zero
  | succ n ih =>
    simp only [ball, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (old | ⟨u, hu, edge⟩)
      · exact ⟨((ih v).1 old).1, Nat.le_succ_of_le ((ih v).1 old).2⟩
      · have valid := (edge_valid_and_shift edge).2.1
        exact ⟨valid, ((atValid v valid).2.1 u edge).trans
          (Nat.succ_le_succ ((ih u).1 hu).2)⟩
    · intro ⟨valid, bound⟩
      by_cases old : candidateDistance base v ≤ n
      · exact Or.inl ((ih v).2 ⟨valid, old⟩)
      · have bellman := atValid v valid
        have nonseed : v ≠ seed := by
          intro e
          have zero := bellman.1.mpr e
          omega
        obtain ⟨u, edge, diff⟩ := bellman.2.2 nonseed
        exact Or.inr ⟨u, (ih u).2 ⟨(edge_valid_and_shift edge).1, by omega⟩, edge⟩

theorem shell_iff_candidate (base : ℕ → Vec → ℕ) (checked : PairsChecked)
    (finite : ∀ v, ArchivedVertex v → ConeSmall v → BellmanAt (candidateDistance base) v)
    (n : ℕ) (v : Vertex) :
    v ∈ ball (n+1) \ ball n ↔ ArchivedVertex v ∧ candidateDistance base v = n+1 := by
  simp only [Finset.mem_sdiff, ball_iff_candidate base checked finite]
  constructor
  · intro ⟨⟨valid, upper⟩, notOld⟩
    have lower : ¬ candidateDistance base v ≤ n := fun h => notOld ⟨valid, h⟩
    exact ⟨valid, by omega⟩
  · intro ⟨valid, exactDistance⟩
    exact ⟨⟨valid, by omega⟩, fun ⟨_, upper⟩ => by omega⟩

def checkBellmanAt (distance : Vertex → ℕ) (v : Vertex) : Bool :=
  decide ((distance v = 0 ↔ v = seed) ∧
    (∀ u ∈ neighbors v, distance v ≤ distance u + 1) ∧
    (v ≠ seed → ∃ u ∈ neighbors v, distance v = distance u + 1))

theorem checkBellmanAt_sound (distance : Vertex → ℕ) (v : Vertex)
    (checked : checkBellmanAt distance v = true) : BellmanAt distance v := by
  obtain ⟨zero, upper, lower⟩ := of_decide_eq_true checked
  refine ⟨zero, fun u edge => upper u (neighbor_symm edge), fun nonseed => ?_⟩
  obtain ⟨u, edge, equal⟩ := lower nonseed
  exact ⟨u, neighbor_symm edge, equal⟩

#print axioms checkBellmanAt_sound
#print axioms shell_iff_candidate
#print axioms global_bellman
#print axioms executableDistance_eq

end A299898
