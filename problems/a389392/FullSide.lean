import Grid
import Symmetry

open OMA.S_oeis_a389392

namespace A389392

/-- A full-length base fits only along a board side. -/
theorem full_base_placement {n s : ℕ} (hs : 0 < s) (hb : s < n)
    (turn : Fin 6) (shift : Point)
    (hi : ∀ i, inBoard n (place turn shift (corners (n, s) i))) :
    (turn.val = 0 ∧ shift = (0, 0)) ∨
    (turn.val = 2 ∧ shift = ((n : ℤ), 0)) ∨
    (turn.val = 4 ∧ shift = (0, (n : ℤ))) := by
  obtain ⟨x, y⟩ := shift
  have hv := (tile_vertices_inBoard_iff hb.le turn (x, y)).mp hi
  fin_cases turn <;> norm_num [tileVertexRegion] at hv ⊢ <;> omega

/-- A tile inside the board covers a face on the row of its lowest vertex. -/
theorem tile_covers_lowest_row {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point)
    (hi : ∀ i, inBoard n (place turn shift (corners (b, s) i))) :
    ∃ (d : Fin 2) (x : ℤ),
      let y := (tileVertexRegion (b, s) turn shift).ly
      let p : Point := (3 * x + d.val + 1, 3 * y + d.val + 1)
      BoardFace n p ∧ covers (b, s) turn shift p := by
  let y := (tileVertexRegion (b, s) turn shift).ly
  have hv := (tile_vertices_inBoard_iff hb.le turn shift).mp hi
  suffices ∃ (d : Fin 2) (x : ℤ), (boardIndexRegion n d).contains x y ∧
      (tileFaceRegion (b, s) turn shift d).contains x y by
    obtain ⟨d, x, hboard, htile⟩ := this
    obtain ⟨hx, hy, hsum⟩ := (boardIndexRegion_contains n d x y).mp hboard
    exact ⟨d, x, boardFace_iff_index.mpr ⟨d, x, y, hx, hy, hsum, rfl⟩,
      (covers_iff_face_region hs hb turn shift d x y).mpr htile⟩
  fin_cases turn
  · refine ⟨0, shift.1, ?_⟩
    norm_num [y, tileVertexRegion, tileFaceRegion, boardIndexRegion, IndexRegion.contains] at hv ⊢
    omega
  · refine ⟨1, shift.1 - 1, ?_⟩
    norm_num [y, tileVertexRegion, tileFaceRegion, boardIndexRegion, IndexRegion.contains] at hv ⊢
    omega
  · refine ⟨0, shift.1 - s, ?_⟩
    norm_num [y, tileVertexRegion, tileFaceRegion, boardIndexRegion, IndexRegion.contains] at hv ⊢
    omega
  · refine ⟨0, shift.1 - b + s, ?_⟩
    norm_num [y, tileVertexRegion, tileFaceRegion, boardIndexRegion, IndexRegion.contains] at hv ⊢
    omega
  · refine ⟨0, shift.1, ?_⟩
    norm_num [y, tileVertexRegion, tileFaceRegion, boardIndexRegion, IndexRegion.contains] at hv ⊢
    omega
  · refine ⟨1, shift.1 + b - 1, ?_⟩
    norm_num [y, tileVertexRegion, tileFaceRegion, boardIndexRegion, IndexRegion.contains] at hv ⊢
    omega

/-- On either face orientation, the full bottom tile occupies the rows below its leg length. -/
theorem full_bottom_covers_iff {n s : ℕ} (hs : 0 < s) (hb : s < n)
    (d : Fin 2) (x y : ℤ) (hboard : (boardIndexRegion n d).contains x y) :
    covers (n, s) 0 (0, 0) (3 * x + d.val + 1, 3 * y + d.val + 1) ↔ y < s := by
  rw [covers_iff_face_region hs hb]
  norm_num [boardIndexRegion, tileVertexRegion, tileFaceRegion, IndexRegion.contains] at hboard ⊢
  omega

/-- Any tile disjoint from the full bottom tile has every vertex at or above its upper edge. -/
theorem disjoint_tile_above_full_bottom {n t b s : ℕ}
    (ht : 0 < t) (htn : t < n) (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point)
    (hi : ∀ i, inBoard n (place turn shift (corners (b, s) i)))
    (hdisjoint : ∀ p, BoardFace n p →
      covers (b, s) turn shift p → ¬ covers (n, t) 0 (0, 0) p) :
    (t : ℤ) ≤ (tileVertexRegion (b, s) turn shift).ly := by
  by_contra! hbelow
  obtain ⟨d, x, hboard, htile⟩ := tile_covers_lowest_row hs hb turn shift hi
  let y := (tileVertexRegion (b, s) turn shift).ly
  have hindices (d : Fin 2) (x y : ℤ)
      (h : BoardFace n (3 * x + d.val + 1, 3 * y + d.val + 1)) :
      (boardIndexRegion n d).contains x y := by
    obtain ⟨e, u, v, hu, hv, hsum, heq⟩ := boardFace_iff_index.mp h
    rw [Prod.mk.injEq] at heq
    obtain ⟨h₁, h₂⟩ := heq
    exact (boardIndexRegion_contains n d x y).mpr (by omega)
  exact hdisjoint _ hboard htile
    ((full_bottom_covers_iff ht htn d x y (hindices d x y hboard)).mpr hbelow)

private theorem shift_down_inBoard {n t b s : ℕ} (ht : t ≤ n) (hb : s ≤ b)
    (turn : Fin 6) (shift : Point)
    (hi : ∀ i, inBoard n (place turn shift (corners (b, s) i)))
    (hmin : (t : ℤ) ≤ (tileVertexRegion (b, s) turn shift).ly) :
    ∀ i, inBoard (n - t)
      (place turn (shift.1, shift.2 - t) (corners (b, s) i)) := by
  have h := (tile_vertices_inBoard_iff hb turn shift).mp hi
  apply (tile_vertices_inBoard_iff hb turn (shift.1, shift.2 - t)).mpr
  fin_cases turn <;> norm_num [tileVertexRegion] at h hmin ⊢ <;> omega

private theorem move_face_up {n t : ℕ} (ht : t ≤ n) {p : Point}
    (hp : BoardFace (n - t) p) :
    BoardFace n (p.1, p.2 + 3 * (t : ℤ)) := by
  obtain ⟨d, x, y, hx, hy, hsum, rfl⟩ := boardFace_iff_index.mp hp
  refine boardFace_iff_index.mpr ⟨d, x, y + t, hx, by omega, by omega, ?_⟩
  apply Prod.ext
  · rfl
  · dsimp
    ring

private theorem cover_shift_down (shape : Shape) (turn : Fin 6) (shift p : Point) (t : ℤ) :
    covers shape turn (shift.1, shift.2 - t) p ↔
      covers shape turn shift (p.1, p.2 + 3 * t) := by
  unfold covers
  apply forall_congr'
  intro i
  simp only [place, leftOf]
  ring_nf

/-- Removing the full bottom tile and translating leaves an exact cover
of the smaller triangle by the remaining tiles. -/
theorem remove_full_bottom {n t count : ℕ} (ht : 0 < t) (htn : t < n)
    {shape : Fin count → Shape} {turn : Fin count → Fin 6} {shift : Fin count → Point}
    (hshape : ∀ j, 0 < (shape j).2 ∧ (shape j).2 < (shape j).1)
    (hin : ∀ j i, inBoard n (place (turn j) (shift j) (corners (shape j) i)))
    (hexact : ∀ p, BoardFace n p →
      (covers (n, t) 0 (0, 0) p ∧ ∀ j, ¬ covers (shape j) (turn j) (shift j) p) ∨
      (¬ covers (n, t) 0 (0, 0) p ∧ ∃! j, covers (shape j) (turn j) (shift j) p)) :
    (∀ j i, inBoard (n - t)
      (place (turn j) ((shift j).1, (shift j).2 - t) (corners (shape j) i))) ∧
    (∀ p, BoardFace (n - t) p → ∃! j,
      covers (shape j) (turn j) ((shift j).1, (shift j).2 - t) p) := by
  constructor
  · intro j
    apply shift_down_inBoard htn.le (hshape j).2.le _ _ (hin j)
    apply disjoint_tile_above_full_bottom ht htn (hshape j).1 (hshape j).2 _ _ (hin j)
    intro p hp hj hfull
    rcases hexact p hp with ⟨_, hnone⟩ | ⟨hnot, _⟩
    · exact hnone j hj
    · exact hnot hfull
  · intro p hp
    simp only [cover_shift_down]
    have hlarge := move_face_up htn.le hp
    have hnot : ¬ covers (n, t) 0 (0, 0) (p.1, p.2 + 3 * (t : ℤ)) := by
      obtain ⟨d, x, y, hx, hy, hsum, rfl⟩ := boardFace_iff_index.mp hp
      have heq : 3 * y + d.val + 1 + 3 * (t : ℤ) = 3 * (y + t) + d.val + 1 := by ring
      rw [heq]
      have hboard := (boardIndexRegion_contains n d x (y + t)).mpr
        ⟨hx, by omega, by omega⟩
      rw [full_bottom_covers_iff ht htn d x (y + t) hboard]
      omega
    rcases hexact _ hlarge with ⟨hfull, _⟩ | ⟨_, hrest⟩
    · exact (hnot hfull).elim
    · exact hrest

/-- The long base of every contained tile is at most the board side. -/
theorem tile_base_le_board {n b s : ℕ} (hb : s ≤ b) (r : Fin 6) (shift : Point)
    (hin : ∀ i, inBoard n (place r shift (corners (b, s) i))) : b ≤ n := by
  have h := (tile_vertices_inBoard_iff hb r shift).mp hin
  fin_cases r <;> norm_num [tileVertexRegion] at h <;> omega

/-- Any full-side tile can be moved to the bottom and removed. The
remaining tile shapes keep their original indices apart from the removed tile. -/
theorem remove_full_tile {n count : ℕ} {shape : Fin (count + 1) → Shape}
    {turn : Fin (count + 1) → Fin 6} {shift : Fin (count + 1) → Point}
    (hshape : ∀ j, 0 < (shape j).2 ∧ (shape j).2 < (shape j).1)
    (hin : ∀ j i, inBoard n (place (turn j) (shift j) (corners (shape j) i)))
    (hcover : ∀ p, BoardFace n p → ∃! j, covers (shape j) (turn j) (shift j) p)
    (pivot : Fin (count + 1)) (hfull : (shape pivot).1 = n) :
    ∃ (newTurn : Fin count → Fin 6) (newShift : Fin count → Point),
      (∀ j i, inBoard (n - (shape pivot).2)
        (place (newTurn j) (newShift j) (corners (shape (pivot.succAbove j)) i))) ∧
      ∀ p, BoardFace (n - (shape pivot).2) p →
        ∃! j, covers (shape (pivot.succAbove j)) (newTurn j) (newShift j) p := by
  let t := (shape pivot).2
  have htile : shape pivot = (n, t) := Prod.ext hfull rfl
  have ht : 0 < t := (hshape pivot).1
  have htn : t < n := hfull ▸ (hshape pivot).2
  have remove (r : Fin (count + 1) → Fin 6) (s : Fin (count + 1) → Point)
      (hi : ∀ j i, inBoard n (place (r j) (s j) (corners (shape j) i)))
      (hc : ∀ p, BoardFace n p → ∃! j, covers (shape j) (r j) (s j) p)
      (hr : r pivot = 0) (hs : s pivot = (0, 0)) :
      ∃ (newTurn : Fin count → Fin 6) (newShift : Fin count → Point),
        (∀ j i, inBoard (n - t)
          (place (newTurn j) (newShift j) (corners (shape (pivot.succAbove j)) i))) ∧
        ∀ p, BoardFace (n - t) p →
          ∃! j, covers (shape (pivot.succAbove j)) (newTurn j) (newShift j) p := by
    have hexact (p : Point) (hp : BoardFace n p) :
        (covers (n, t) 0 (0, 0) p ∧
          ∀ j, ¬ covers (shape (pivot.succAbove j)) (r (pivot.succAbove j)) (s (pivot.succAbove j)) p) ∨
        (¬ covers (n, t) 0 (0, 0) p ∧
          ∃! j, covers (shape (pivot.succAbove j)) (r (pivot.succAbove j)) (s (pivot.succAbove j)) p) := by
      obtain ⟨j, hj, hu⟩ := hc p hp
      by_cases he : j = pivot
      · subst j
        left
        refine ⟨by simpa only [htile, hr, hs] using hj, fun k hk => ?_⟩
        exact Fin.succAbove_ne _ _ (hu _ hk)
      · right
        refine ⟨fun hpivot => he (hu _ (by simpa only [htile, hr, hs] using hpivot)).symm, ?_⟩
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq he
        exact ⟨k, hj, fun l hl => Fin.succAbove_right_injective (hu _ hl)⟩
    obtain ⟨hinside, hcovered⟩ := remove_full_bottom ht htn
      (fun j => hshape (pivot.succAbove j)) (fun j i => hi (pivot.succAbove j) i) hexact
    exact ⟨fun j => r (pivot.succAbove j),
      fun j => ((s (pivot.succAbove j)).1, (s (pivot.succAbove j)).2 - t),
      hinside, hcovered⟩
  have hplace := full_base_placement ht htn (turn pivot) (shift pivot)
    (fun i => by simpa [htile] using hin pivot i)
  rcases hplace with ⟨hr, hs⟩ | ⟨hr, hs⟩ | ⟨hr, hs⟩
  · exact remove turn shift hin hcover (Fin.ext hr) hs
  · obtain ⟨hi, hc⟩ := rotate_indexed_tiling hin hcover
    obtain ⟨hi', hc'⟩ := rotate_indexed_tiling hi hc
    have hturn : turn pivot = 2 := Fin.ext hr
    exact remove _ _ hi' hc' (by rw [hturn]; decide) (by simp [hs, rotateBoard])
  · obtain ⟨hi, hc⟩ := rotate_indexed_tiling hin hcover
    have hturn : turn pivot = 4 := Fin.ext hr
    exact remove _ _ hi hc (by rw [hturn]; decide) (by simp [hs, rotateBoard])

end A389392
