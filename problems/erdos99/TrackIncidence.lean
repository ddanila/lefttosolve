import Mathlib

namespace Erdos99Local

open Set

/-- Each track point is either inside a traversed tile or at a midpoint
of an edge parallel to the track's defining edges. In a face-to-face
tiling, tracks of distinct defining directions can therefore meet only
inside a common tile. -/
theorem track_intersection_common_tile {Point Tile Edge Direction : Type*}
    (inside : Tile → Set Point) (midpoint : Edge → Point)
    (direction : Edge → Direction)
    (disjointInterior : Pairwise fun i j => Disjoint (inside i) (inside j))
    (midpointOutside : ∀ e i, midpoint e ∉ inside i)
    (midpointInjective : Function.Injective midpoint)
    {d₁ d₂ : Direction} (different : d₁ ≠ d₂)
    (tiles₁ tiles₂ : Set Tile) {q : Point}
    (on₁ : (∃ i ∈ tiles₁, q ∈ inside i) ∨ ∃ e, direction e = d₁ ∧ midpoint e = q)
    (on₂ : (∃ i ∈ tiles₂, q ∈ inside i) ∨ ∃ e, direction e = d₂ ∧ midpoint e = q) :
    ∃ i ∈ tiles₁ ∩ tiles₂, q ∈ inside i := by
  rcases on₁ with ⟨i, hi, hqi⟩ | ⟨e, he, rfl⟩
  · rcases on₂ with ⟨j, hj, hqj⟩ | ⟨e, _, rfl⟩
    · have eq : i = j := by
        by_contra ne
        exact (Set.disjoint_left.mp (disjointInterior ne)) hqi hqj
      subst j
      exact ⟨i, ⟨hi, hj⟩, hqi⟩
    · exact (midpointOutside e i hqi).elim
  · rcases on₂ with ⟨j, _, hqj⟩ | ⟨f, hf, hmid⟩
    · exact (midpointOutside e j hqj).elim
    · have eq := midpointInjective hmid
      subst f
      exact (different (he.symm.trans hf)).elim

/-- In parallelogram coordinates, a segment joining opposite side
midpoints has fixed coordinate one half. Away from the two
midpoints, both coordinates lie strictly between zero and one. -/
theorem midpoint_segment_cases {E : Type*} [AddCommGroup E] [Module ℝ E]
    (o u v : E) {q : E}
    (hq : q ∈ segment ℝ (o + (1 / 2 : ℝ) • u) (o + (1 / 2 : ℝ) • u + v)) :
    q = o + (1 / 2 : ℝ) • u ∨ q = o + (1 / 2 : ℝ) • u + v ∨
      ∃ t ∈ Ioo (0 : ℝ) 1, q = o + (1 / 2 : ℝ) • u + t • v := by
  obtain ⟨t, ht, rfl⟩ := (segment_eq_image_lineMap ℝ _ _).subset hq
  rcases ht.1.eq_or_lt with h | h
  · subst t
    exact Or.inl (AffineMap.lineMap_apply_zero _ _)
  rcases ht.2.eq_or_lt with h' | h'
  · subst t
    exact Or.inr (Or.inl (AffineMap.lineMap_apply_one _ _))
  refine Or.inr (Or.inr ⟨t, ⟨h, h'⟩, ?_⟩)
  rw [AffineMap.lineMap_apply_module']
  rw [add_sub_cancel_left, add_comm]

#print axioms midpoint_segment_cases
#print axioms track_intersection_common_tile

end Erdos99Local
