import Boundary
import BoundaryClassification
import InteriorGap

open OMA.S_oeis_a389392

namespace A389392
namespace CornerIndexedTiling

private theorem zero_footprint (shape : Shape) (u v x y : ℤ) (d : Fin 2) :
    (tileFaceRegion shape 0 (u, v) d).contains x y ↔
      u ≤ x ∧ x ≤ u + shape.1 - 1 ∧ v ≤ y ∧ y ≤ v + shape.2 - 1 ∧
      u + v - d.val ≤ x + y ∧ x + y ≤ u + v + shape.1 - d.val - 1 := Iff.rfl

private theorem two_footprint (shape : Shape) (u v x y : ℤ) (d : Fin 2) :
    (tileFaceRegion shape 2 (u, v) d).contains x y ↔
      u - shape.1 ≤ x ∧ x ≤ u - 1 ∧ v ≤ y ∧ y ≤ v + shape.1 - 1 ∧
      u + v - shape.2 - d.val ≤ x + y ∧ x + y ≤ u + v - d.val - 1 := Iff.rfl

private theorem four_footprint (shape : Shape) (u v x y : ℤ) (d : Fin 2) :
    (tileFaceRegion shape 4 (u, v) d).contains x y ↔
      u ≤ x ∧ x ≤ u + shape.2 - 1 ∧ v - shape.1 ≤ y ∧ y ≤ v - 1 ∧
      u + v - shape.1 - d.val ≤ x + y ∧ x + y ≤ u + v - d.val - 1 := Iff.rfl

private theorem fourth_complement {n : ℕ} (t : CornerIndexedTiling n)
    (d : Fin 2) (x y : ℤ) (hb : (boardIndexRegion n d).contains x y) :
    let R (j : Fin 4) := (tileFaceRegion (t.shape j) (t.turn j) (t.shift j) d).contains x y
    R 3 ↔ ¬ (R 0 ∨ R 1 ∨ R 2) := by
  let R (j : Fin 4) := (tileFaceRegion (t.shape j) (t.turn j) (t.shift j) d).contains x y
  obtain ⟨hx, hy, hs⟩ := (boardIndexRegion_contains _ _ _ _).mp hb
  have hc := t.uniqueCover _ (boardFace_iff_index.mpr ⟨d, x, y, hx, hy, hs, rfl⟩)
  have he (j : Fin 4) :
      covers (t.shape j) (t.turn j) (t.shift j) (3 * x + d.val + 1, 3 * y + d.val + 1) ↔ R j :=
    covers_iff_face_region (t.shortShape j).1 (t.shortShape j).2.1 _ _ _ _ _
  simp only [he] at hc
  simp [ExistsUnique, Fin.exists_fin_succ, Fin.forall_fin_succ] at hc
  change R 3 ↔ ¬ (R 0 ∨ R 1 ∨ R 2)
  tauto

/-- A short cover with cyclic corner turns 4, 0, 2 cannot have an
interior fourth tile. -/
theorem no_interior_fourth_402 {n : ℕ} (t : CornerIndexedTiling n)
    (h₀ : t.turn 0 = 4) (h₁ : t.turn 1 = 0) (h₂ : t.turn 2 = 2)
    (hb : ¬ t.bottom) (hl : ¬ t.left) (hd : ¬ t.diagonal) : False := by
  have hvals := t.side_lengths_of_interior_fourth hb hl hd
  simp [h₀, h₁, h₂] at hvals
  obtain ⟨hlen0, hlen1, hlen2⟩ := hvals
  obtain ⟨_, hs₀⟩ := (origin_face_placement (t.shortShape 0).1 (t.shortShape 0).2.1
    _ _ (t.inside 0) (by simpa [upFace] using t.origin)).resolve_left (by simp [h₀])
  obtain ⟨_, hs₁⟩ := (right_corner_placement (t.shortShape 1).1 (t.shortShape 1).2.1
    _ _ (t.inside 1) (by simpa [upFace] using t.right)).resolve_left (by simp [h₁])
  obtain ⟨_, hs₂⟩ := (top_corner_placement (t.shortShape 2).1 (t.shortShape 2).2.1
    _ _ (t.inside 2) (by simpa [upFace] using t.top)).resolve_left (by simp [h₂])
  let h : ℤ := (t.shape 0).2
  let k : ℤ := (t.shape 1).2
  let c : ℤ := (t.shape 0).1
  have ht0 := t.shortShape 0
  have ht1 := t.shortShape 1
  have ht2 := t.shortShape 2
  apply cyclic_interior_gap_not_tile (t.shortShape 3).1 (t.shortShape 3).2.1 _ _ (t.inside 3)
    (h := h) (k := k) (c := c)
    (by dsimp [h]; omega) (by dsimp [k]; omega) (by dsimp [h, c]; omega)
    (by dsimp [k, c]; omega) (by dsimp [c]; omega) (by dsimp [h, k]; omega)
  intro d x y hboard
  have ⟨hx, hy, hsum⟩ := (boardIndexRegion_contains _ _ _ _).mp hboard
  have hcomplement := t.fourth_complement d x y hboard
  dsimp only at hcomplement
  rw [hcomplement]
  rw [h₀, h₁, h₂, hs₀, hs₁, hs₂, four_footprint, zero_footprint, two_footprint]
  dsimp [h, k, c]
  omega

private def transposeTurn (turn : Fin 6) : Fin 6 := ![4, 3, 2, 1, 0, 5] turn

private def transposeShift (shape : Shape) (turn : Fin 6) (shift : Point) : Point :=
  let p := place turn shift (shape.1, 0)
  (p.2, p.1)

private theorem vec_six_last {α : Type*} (a b c d e f : α) :
    (![a, b, c, d, e, f] : Fin 6 → α) 5 = f := rfl

private theorem transpose_face_region (shape : Shape) (turn : Fin 6) (shift : Point)
    (d : Fin 2) (x y : ℤ) :
    (tileFaceRegion shape (transposeTurn turn) (transposeShift shape turn shift) d).contains x y ↔
      (tileFaceRegion shape turn shift d).contains y x := by
  fin_cases turn <;>
    norm_num [transposeTurn, transposeShift, place, OMA.S_oeis_a389392.rotate, Function.iterate_succ_apply',
      tileFaceRegion, tileVertexRegion, IndexRegion.contains, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail, vec_six_last] <;>
    omega

/-- The reverse cyclic order also excludes an interior fourth tile. -/
theorem no_interior_fourth_024 {n : ℕ} (t : CornerIndexedTiling n)
    (h₀ : t.turn 0 = 0) (h₁ : t.turn 1 = 2) (h₂ : t.turn 2 = 4)
    (hb : ¬ t.bottom) (hl : ¬ t.left) (hd : ¬ t.diagonal) : False := by
  have hvals := t.side_lengths_of_interior_fourth hb hl hd
  simp [h₀, h₁, h₂] at hvals
  obtain ⟨hlen0, hlen1, hlen2⟩ := hvals
  obtain ⟨_, hs₀⟩ := (origin_face_placement (t.shortShape 0).1 (t.shortShape 0).2.1
    _ _ (t.inside 0) (by simpa [upFace] using t.origin)).resolve_right (by simp [h₀])
  obtain ⟨_, hs₁⟩ := (right_corner_placement (t.shortShape 1).1 (t.shortShape 1).2.1
    _ _ (t.inside 1) (by simpa [upFace] using t.right)).resolve_right (by simp [h₁])
  obtain ⟨_, hs₂⟩ := (top_corner_placement (t.shortShape 2).1 (t.shortShape 2).2.1
    _ _ (t.inside 2) (by simpa [upFace] using t.top)).resolve_right (by simp [h₂])
  let h : ℤ := (t.shape 0).2
  let k : ℤ := (t.shape 2).2
  let c : ℤ := (t.shape 0).1
  let r := transposeTurn (t.turn 3)
  let s := transposeShift (t.shape 3) (t.turn 3) (t.shift 3)
  have ht0 := t.shortShape 0
  have ht1 := t.shortShape 1
  have ht2 := t.shortShape 2
  have tr (d : Fin 2) (x y : ℤ) :
      (tileFaceRegion (t.shape 3) r s d).contains x y ↔
      (tileFaceRegion (t.shape 3) (t.turn 3) (t.shift 3) d).contains y x :=
    transpose_face_region (t.shape 3) (t.turn 3) (t.shift 3) d x y
  have hin := face_containment_implies_vertices (t.shortShape 3).1 (t.shortShape 3).2.1 r s (by
    intro d x y hx
    have hp := (covers_iff_face_region (t.shortShape 3).1 (t.shortShape 3).2.1 _ _ _ _ _).mpr
      ((tr d x y).mp hx)
    have hboard := covered_index_in_board (t.shortShape 3).1 (t.shortShape 3).2.1
      _ _ (t.inside 3) d y x hp
    obtain ⟨e, a, b, ha, hb, hsum, he⟩ := boardFace_iff_index.mp hboard
    rw [Prod.mk.injEq] at he
    exact (boardIndexRegion_contains n d x y).mpr (by omega))
  apply cyclic_interior_gap_not_tile (t.shortShape 3).1 (t.shortShape 3).2.1 r s hin
    (h := h) (k := k) (c := c)
    (by dsimp [h]; omega) (by dsimp [k]; omega) (by dsimp [h, c]; omega)
    (by dsimp [k, c]; omega) (by dsimp [c]; omega) (by dsimp [h, k]; omega)
  intro d x y hboard
  have ⟨hx, hy, hsum⟩ := (boardIndexRegion_contains _ _ _ _).mp hboard
  have hcomplement := t.fourth_complement d y x
    ((boardIndexRegion_contains _ _ _ _).mpr ⟨hy, hx, by omega⟩)
  dsimp only at hcomplement
  rw [tr, hcomplement, h₀, h₁, h₂, hs₀, hs₁, hs₂, zero_footprint, two_footprint, four_footprint]
  dsimp [h, k, c]
  omega

/-- Two short legs meeting along the bottom overlap on the downward
face at their join. -/
private theorem no_two_bottom_legs {n : ℕ} (t : CornerIndexedTiling n)
    (hbottom : ¬ t.bottom) : ¬ (t.turn 0 = 4 ∧ t.turn 1 = 2) := by
  rintro ⟨h₀, h₁⟩
  have hlen := t.bottom_length_of_no_fourth hbottom
  simp [h₀, h₁] at hlen
  have hshort0 := t.shortShape 0
  have hshort1 := t.shortShape 1
  obtain ⟨_, hs₀⟩ := (origin_face_placement hshort0.1 hshort0.2.1
    _ _ (t.inside 0) (by simpa [upFace] using t.origin)).resolve_left (by simp [h₀])
  obtain ⟨_, hs₁⟩ := (right_corner_placement hshort1.1 hshort1.2.1
    _ _ (t.inside 1) (by simpa [upFace] using t.right)).resolve_right (by simp [h₁])
  let x : ℤ := ((t.shape 0).2 : ℤ) - 1
  let d : Fin 2 := 1
  let p : Point := (3 * x + d.val + 1, 3 * (0 : ℤ) + d.val + 1)
  have hp : BoardFace n p :=
    boardFace_iff_index.mpr ⟨d, x, 0, by dsimp [x]; omega, by omega,
      by norm_num [d, x]; omega, rfl⟩
  have ha : covers (t.shape 0) (t.turn 0) (t.shift 0) p := by
    dsimp only [p]
    rw [h₀, hs₀, covers_iff_face_region hshort0.1 hshort0.2.1, four_footprint]
    norm_num [d, x]
    omega
  have hb : covers (t.shape 1) (t.turn 1) (t.shift 1) p := by
    dsimp only [p]
    rw [h₁, hs₁, covers_iff_face_region hshort1.1 hshort1.2.1, two_footprint]
    norm_num [d, x]
    omega
  obtain ⟨j, _, hj⟩ := t.uniqueCover p hp
  exact (by decide : (0 : Fin 4) ≠ 1) ((hj 0 ha).trans (hj 1 hb).symm)

/-- The fourth tile of any short four-tile cover must meet a side. -/
theorem fourth_meets_some_side {n : ℕ} (t : CornerIndexedTiling n) :
    t.bottom ∨ t.left ∨ t.diagonal := by
  classical
  by_contra! hnone
  obtain ⟨hb, hl, hd⟩ := hnone
  have hrb : ¬ t.rotate.bottom := fun h => hl ((t.rotate_bottom_iff_left).mp h)
  have hrrb : ¬ t.rotate.rotate.bottom := fun h =>
    hd ((t.rotate_left_iff_diagonal).mp ((t.rotate.rotate_bottom_iff_left).mp h))
  have hbottom := t.no_two_bottom_legs hb
  have hleft : ¬ (t.turn 2 = 2 ∧ t.turn 0 = 0) := by
    rintro ⟨h₂, h₀⟩
    apply t.rotate.no_two_bottom_legs hrb
    rw [t.rotated_corner_turns.1, t.rotated_corner_turns.2.1, h₂, h₀]
    decide
  have hdiag : ¬ (t.turn 1 = 0 ∧ t.turn 2 = 4) := by
    rintro ⟨h₁, h₂⟩
    apply t.rotate.rotate.no_two_bottom_legs hrrb
    rw [t.rotate.rotated_corner_turns.1, t.rotate.rotated_corner_turns.2.1,
      t.rotated_corner_turns.2.2, t.rotated_corner_turns.1, h₁, h₂]
    decide
  have h₀ : t.turn 0 = 0 ∨ t.turn 0 = 4 :=
    (origin_face_placement (t.shortShape 0).1 (t.shortShape 0).2.1
      _ _ (t.inside 0) (by simpa [upFace] using t.origin)).imp And.left And.left
  have h₁ : t.turn 1 = 2 ∨ t.turn 1 = 0 :=
    (right_corner_placement (t.shortShape 1).1 (t.shortShape 1).2.1
      _ _ (t.inside 1) (by simpa [upFace] using t.right)).imp
        (fun h => Fin.ext h.1) (fun h => Fin.ext h.1)
  have h₂ : t.turn 2 = 4 ∨ t.turn 2 = 2 :=
    (top_corner_placement (t.shortShape 2).1 (t.shortShape 2).2.1
      _ _ (t.inside 2) (by simpa [upFace] using t.top)).imp
        (fun h => Fin.ext h.1) (fun h => Fin.ext h.1)
  have hcyclic : (t.turn 0 = 0 ∧ t.turn 1 = 2 ∧ t.turn 2 = 4) ∨
      (t.turn 0 = 4 ∧ t.turn 1 = 0 ∧ t.turn 2 = 2) := by tauto
  rcases hcyclic with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact t.no_interior_fourth_024 a b c hb hl hd
  · exact t.no_interior_fourth_402 a b c hb hl hd

/-- The fourth tile meets exactly one board side. -/
theorem fourth_meets_exactly_one_side {n : ℕ} (t : CornerIndexedTiling n) :
    exactlyOneOfThree t.bottom t.left t.diagonal := by
  have hsome := t.fourth_meets_some_side
  have hmost := t.fourth_meets_at_most_one_side
  unfold exactlyOneOfThree
  tauto

end CornerIndexedTiling
end A389392
