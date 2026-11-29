import Grid
import Boundary
import Symmetry

open OMA.S_oeis_a389392

namespace A389392

private theorem bottom_row_tile {b s : ℕ} (hs : 0 < s) (hb : s < b)
    (u x : ℤ) (d : Fin 2) :
    covers (b, s) 0 (u, 0) (3 * x + d.val + 1, d.val + 1) ↔
      u ≤ x ∧ x ≤ u + b - d.val - 1 := by
  have h := covers_iff_face_region hs hb 0 (u, 0) d x 0
  rw [show (3 * (0 : ℤ) + d.val + 1) = d.val + 1 by ring] at h
  rw [h]
  norm_num [tileVertexRegion, tileFaceRegion, IndexRegion.contains]
  omega

private theorem top_corner_avoids_bottom_row {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (hshort : b < n) (turn : Fin 6) (shift : Point)
    (hi : ∀ i, inBoard n (place turn shift (corners (b, s) i)))
    (hc : covers (b, s) turn shift (1, 3 * ((n : ℤ) - 1) + 1))
    (x : ℤ) (d : Fin 2) :
    ¬ covers (b, s) turn shift (3 * x + d.val + 1, d.val + 1) := by
  have h := covers_iff_face_region hs hb turn shift d x 0
  rw [show (3 * (0 : ℤ) + d.val + 1) = d.val + 1 by ring] at h
  rw [h]
  obtain ⟨u, v⟩ := shift
  have ht := top_corner_placement hs hb turn (u, v) hi hc
  fin_cases turn <;> norm_num at ht
  all_goals norm_num [tileVertexRegion, tileFaceRegion, IndexRegion.contains]
  all_goals omega

/-- Two short corner bases sharing the bottom side leave a gap in
the other face orientation just above where they meet. -/
theorem three_tiles_no_two_bottom_bases {n : ℕ} {shape : Fin 3 → Shape}
    {turn : Fin 3 → Fin 6} {shift : Fin 3 → Point}
    (hshape : ∀ j, 0 < (shape j).2 ∧ (shape j).2 < (shape j).1 ∧ (shape j).1 < n)
    (hin : ∀ j i, inBoard n (place (turn j) (shift j) (corners (shape j) i)))
    (hcover : ∀ p, BoardFace n p → ∃! j, covers (shape j) (turn j) (shift j) p)
    (htop : covers (shape 2) (turn 2) (shift 2) (1, 3 * ((n : ℤ) - 1) + 1))
    (hr₀ : turn 0 = 0) (hr₁ : turn 1 = 0)
    (hs₀ : shift 0 = (0, 0)) (hs₁ : shift 1 = ((n : ℤ) - (shape 1).1, 0)) :
    False := by
  let x : ℤ := ((shape 0).1 : ℤ) - 1
  have hsmall (d : Fin 2) : x + 0 ≤ (n : ℤ) - d.val - 1 := by
    have := (hshape 0).2.2
    dsimp [x]
    omega
  have hx : 0 ≤ x := by
    have := (hshape 0).1
    have := (hshape 0).2.1
    dsimp [x]
    omega
  have hface (d : Fin 2) : BoardFace n (3 * x + d.val + 1, d.val + 1) :=
    boardFace_iff_index.mpr ⟨d, x, 0, hx, by omega, hsmall d, by simp⟩
  have h0 (d : Fin 2) :
      covers (shape 0) (turn 0) (shift 0) (3 * x + d.val + 1, d.val + 1) ↔
        0 ≤ x ∧ x ≤ (shape 0).1 - (d.val : ℤ) - 1 := by
    rw [hr₀, hs₀]
    simpa only [zero_add] using bottom_row_tile (hshape 0).1 (hshape 0).2.1 0 x d
  have h1 (d : Fin 2) :
      covers (shape 1) (turn 1) (shift 1) (3 * x + d.val + 1, d.val + 1) ↔
        (n : ℤ) - (shape 1).1 ≤ x ∧ x ≤ n - (d.val : ℤ) - 1 := by
    rw [hr₁, hs₁, bottom_row_tile (hshape 1).1 (hshape 1).2.1]
    omega
  have hc0 := (h0 0).mpr ⟨hx, by simp [x]⟩
  obtain ⟨i, _, huniq⟩ := hcover _ (hface 0)
  have hleft : x < (n : ℤ) - (shape 1).1 := by
    by_contra! hle
    have hc1 := (h1 0).mpr ⟨hle, by simpa using hsmall 0⟩
    exact (by decide : (0 : Fin 3) ≠ 1) ((huniq 0 hc0).trans (huniq 1 hc1).symm)
  obtain ⟨j, hj, _⟩ := hcover _ (hface 1)
  fin_cases j
  · have hf := (h0 1).mp hj
    norm_num [x] at hf
  · exact hleft.not_ge ((h1 1).mp hj).1
  · exact top_corner_avoids_bottom_row (hshape 2).1 (hshape 2).2.1
      (hshape 2).2.2 (turn 2) (shift 2) (hin 2) htop x 1 hj

/-- No admissible trapezoid inside the board covers all three corners. -/
theorem tile_cannot_cover_three_corners {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point)
    (hi : ∀ i, inBoard n (place turn shift (corners (b, s) i)))
    (hzero : covers (b, s) turn shift (1, 1))
    (hright : covers (b, s) turn shift (3 * ((n : ℤ) - 1) + 1, 1))
    (htop : covers (b, s) turn shift (1, 3 * ((n : ℤ) - 1) + 1)) : False := by
  let region := tileFaceRegion (b, s) turn shift 0
  have hface (x y : ℤ) :
      covers (b, s) turn shift (3 * x + 1, 3 * y + 1) ↔ region.contains x y := by
    simpa using covers_iff_face_region hs hb turn shift 0 x y
  have hz := (hface 0 0).mp (by simpa using hzero)
  have hr := (hface (n - 1) 0).mp (by simpa using hright)
  have ht := (hface 0 (n - 1)).mp (by simpa using htop)
  have hv := (tile_vertices_inBoard_iff hb.le turn shift).mp hi
  fin_cases turn <;>
    norm_num [region, tileVertexRegion, tileFaceRegion, IndexRegion.contains] at hz hr ht hv <;>
    omega

/-- A short three-tile cover indexed by its corner tiles. -/
structure ThreeCornerCover (n : ℕ) where
  shape : Fin 3 → Shape
  turn : Fin 3 → Fin 6
  shift : Fin 3 → Point
  shortShape : ∀ j, 0 < (shape j).2 ∧ (shape j).2 < (shape j).1 ∧ (shape j).1 < n
  inside : ∀ j i, inBoard n (place (turn j) (shift j) (corners (shape j) i))
  uniqueCover : ∀ p, BoardFace n p → ∃! j, covers (shape j) (turn j) (shift j) p
  origin : covers (shape 0) (turn 0) (shift 0) (1, 1)
  right : covers (shape 1) (turn 1) (shift 1) (3 * ((n : ℤ) - 1) + 1, 1)
  top : covers (shape 2) (turn 2) (shift 2) (1, 3 * ((n : ℤ) - 1) + 1)

namespace ThreeCornerCover

private def permutation : Fin 3 ≃ Fin 3 :=
  (Equiv.swap 0 1).trans (Equiv.swap 1 2)

private theorem rotate_face (n x y : ℤ) :
    rotateBoard (3 * n) (3 * x + 1, 3 * y + 1) =
      (3 * (n - x - y - 1) + 1, 3 * x + 1) := by
  simpa using rotateBoard_face_indices n x y 0

private def rotated {n : ℕ} (t : ThreeCornerCover n) : ThreeCornerCover n := by
  have he₀ : permutation 0 = 2 := by decide
  have he₁ : permutation 1 = 0 := by decide
  have he₂ : permutation 2 = 1 := by decide
  have hcover (p : Point) (hp : BoardFace n p) :
      ∃! j, covers (t.shape (permutation j)) (t.turn (permutation j)) (t.shift (permutation j)) p := by
    obtain ⟨j, hj, hu⟩ := t.uniqueCover p hp
    refine ⟨permutation.symm j, ?_, fun k hk => ?_⟩
    · simpa only [Equiv.apply_symm_apply] using hj
    · apply permutation.injective
      simpa only [Equiv.apply_symm_apply] using hu (permutation k) hk
  have hrot := rotate_indexed_tiling (fun j i => t.inside (permutation j) i) hcover
  refine ⟨t.shape ∘ permutation, fun j => t.turn (permutation j) + 2,
    fun j => rotateBoard n (t.shift (permutation j)), fun j => t.shortShape (permutation j),
    hrot.1, hrot.2, ?_, ?_, ?_⟩
  · have h := (board_rotation_preserves_coverage (n : ℤ) (t.shape 2) (t.turn 2) (t.shift 2)
      (3 * (0 : ℤ) + 1, 3 * ((n : ℤ) - 1) + 1)).mpr (by simpa using t.top)
    rw [rotate_face, show (n : ℤ) - 0 - ((n : ℤ) - 1) - 1 = 0 by omega] at h
    simpa [he₀] using h
  · have h := (board_rotation_preserves_coverage (n : ℤ) (t.shape 0) (t.turn 0) (t.shift 0)
      (3 * (0 : ℤ) + 1, 3 * (0 : ℤ) + 1)).mpr (by simpa using t.origin)
    rw [rotate_face, sub_zero, sub_zero] at h
    simpa [he₁] using h
  · have h := (board_rotation_preserves_coverage (n : ℤ) (t.shape 1) (t.turn 1) (t.shift 1)
      (3 * ((n : ℤ) - 1) + 1, 3 * (0 : ℤ) + 1)).mpr (by simpa using t.right)
    rw [rotate_face, show (n : ℤ) - ((n : ℤ) - 1) - 0 - 1 = 0 by omega] at h
    simpa [he₂] using h

private theorem no_two_bottom {n : ℕ} (t : ThreeCornerCover n) :
    ¬ (t.turn 0 = 0 ∧ t.turn 1 = 0) := by
  rintro ⟨h₀, h₁⟩
  obtain ⟨_, hs₀⟩ := (origin_face_placement (t.shortShape 0).1 (t.shortShape 0).2.1
    _ _ (t.inside 0) t.origin).resolve_right (by simp [h₀])
  obtain ⟨_, hs₁⟩ := (right_corner_placement (t.shortShape 1).1 (t.shortShape 1).2.1
    _ _ (t.inside 1) t.right).resolve_left (by simp [h₁])
  exact three_tiles_no_two_bottom_bases t.shortShape t.inside t.uniqueCover t.top h₀ h₁ hs₀ hs₁

/-- The long bases of the three corner pieces follow one of the two
cyclic orders around the board. -/
theorem cyclic_turns {n : ℕ} (t : ThreeCornerCover n) :
    (t.turn 0 = 0 ∧ t.turn 1 = 2 ∧ t.turn 2 = 4) ∨
      (t.turn 0 = 4 ∧ t.turn 1 = 0 ∧ t.turn 2 = 2) := by
  have e₀ : permutation 0 = 2 := by decide
  have e₁ : permutation 1 = 0 := by decide
  have e₂ : permutation 2 = 1 := by decide
  have hbottom := t.no_two_bottom
  have hleft : ¬ (t.turn 0 = 4 ∧ t.turn 2 = 4) := by
    rintro ⟨h₀, h₂⟩
    apply t.rotated.no_two_bottom
    constructor
    · simp only [rotated, e₀, h₂]
      decide
    · simp only [rotated, e₁, h₀]
      decide
  have hdiag : ¬ (t.turn 1 = 2 ∧ t.turn 2 = 2) := by
    rintro ⟨h₁, h₂⟩
    apply t.rotated.rotated.no_two_bottom
    constructor
    · simp only [rotated, e₀, e₂, h₁]
      decide
    · simp only [rotated, e₁, e₀, h₂]
      decide
  have h₀ : t.turn 0 = 0 ∨ t.turn 0 = 4 :=
    (origin_face_placement (t.shortShape 0).1 (t.shortShape 0).2.1 _ _ (t.inside 0)
      t.origin).imp And.left And.left
  have h₁ : t.turn 1 = 2 ∨ t.turn 1 = 0 :=
    (right_corner_placement (t.shortShape 1).1 (t.shortShape 1).2.1 _ _ (t.inside 1)
      t.right).imp (fun h => Fin.ext h.1) (fun h => Fin.ext h.1)
  have h₂ : t.turn 2 = 4 ∨ t.turn 2 = 2 :=
    (top_corner_placement (t.shortShape 2).1 (t.shortShape 2).2.1 _ _ (t.inside 2)
      t.top).imp (fun h => Fin.ext h.1) (fun h => Fin.ext h.1)
  tauto

private theorem origin_bottom_exact {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (r : Fin 6) (shift : Point)
    (hi : ∀ i, inBoard n (place r shift (corners (b, s) i)))
    (hc : covers (b, s) r shift (1, 1)) (x : ℤ) (hx : 0 ≤ x) :
    covers (b, s) r shift (3 * x + 1, 1) ↔ x < (if r = 0 then b else s : ℕ) := by
  have h := origin_face_placement hs hb r shift hi hc
  have hregion :
      covers (b, s) r shift (3 * x + 1, 1) ↔ (tileFaceRegion (b, s) r shift 0).contains x 0 := by
    simpa using covers_iff_face_region hs hb r shift 0 x 0
  rw [hregion]
  obtain ⟨u, v⟩ := shift
  fin_cases r <;> norm_num [Fin.ext_iff] at h
  all_goals norm_num [tileFaceRegion, tileVertexRegion, IndexRegion.contains, Fin.ext_iff]
  all_goals omega

private theorem right_bottom_exact {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (r : Fin 6) (shift : Point)
    (hi : ∀ i, inBoard n (place r shift (corners (b, s) i)))
    (hc : covers (b, s) r shift (3 * ((n : ℤ) - 1) + 1, 1)) (x : ℤ) (hx : x < n) :
    covers (b, s) r shift (3 * x + 1, 1) ↔ (n : ℤ) - (if r = 0 then b else s : ℕ) ≤ x := by
  have h := right_corner_placement hs hb r shift hi hc
  have hregion :
      covers (b, s) r shift (3 * x + 1, 1) ↔ (tileFaceRegion (b, s) r shift 0).contains x 0 := by
    simpa using covers_iff_face_region hs hb r shift 0 x 0
  rw [hregion]
  obtain ⟨u, v⟩ := shift
  fin_cases r <;> norm_num [Fin.ext_iff] at h
  all_goals norm_num [tileFaceRegion, tileVertexRegion, IndexRegion.contains, Fin.ext_iff]
  all_goals omega

private theorem bottom_length {n : ℕ} (t : ThreeCornerCover n) :
    (if t.turn 0 = 0 then (t.shape 0).1 else (t.shape 0).2) +
      (if t.turn 1 = 0 then (t.shape 1).1 else (t.shape 1).2) = n := by
  let left := if t.turn 0 = 0 then (t.shape 0).1 else (t.shape 0).2
  let right := if t.turn 1 = 0 then (t.shape 1).1 else (t.shape 1).2
  have hl : left < n := by
    dsimp [left]
    split <;> have := t.shortShape 0 <;> omega
  have hr : right < n := by
    dsimp [right]
    split <;> have := t.shortShape 1 <;> omega
  have side (x : ℤ) (hx : 0 ≤ x) (hxn : x < n) :
      (x < left ∧ ¬ (n : ℤ) - right ≤ x) ∨
      ((n : ℤ) - right ≤ x ∧ ¬ x < left) := by
    have hp : BoardFace n (3 * x + 1, 1) :=
      boardFace_iff_index.mpr ⟨0, x, 0, hx, by omega, by simp; omega, by simp⟩
    have hc := t.uniqueCover _ hp
    simp [ExistsUnique, Fin.exists_fin_succ, Fin.forall_fin_succ] at hc
    have hleft := origin_bottom_exact (t.shortShape 0).1 (t.shortShape 0).2.1
      _ _ (t.inside 0) t.origin x hx
    have hright := right_bottom_exact (t.shortShape 1).1 (t.shortShape 1).2.1
      _ _ (t.inside 1) t.right x hxn
    have haway := top_corner_avoids_bottom_row (t.shortShape 2).1 (t.shortShape 2).2.1
      (t.shortShape 2).2.2 _ _ (t.inside 2) t.top x 0
    simp only [Fin.val_zero, Nat.cast_zero, add_zero, zero_add] at haway
    change _ ↔ x < left at hleft
    change _ ↔ (n : ℤ) - right ≤ x at hright
    tauto
  have hfirst := side left (by omega) (by omega)
  have hsecond := side ((n : ℤ) - right) (by omega) (by
    have : 0 < right := by dsimp [right]; split <;> have := t.shortShape 1 <;> omega
    omega)
  change left + right = n
  omega

/-- The three board sides give one base-plus-leg equation each. -/
theorem cyclic_side_lengths {n : ℕ} (t : ThreeCornerCover n) :
    ((t.turn 0 = 0 ∧ t.turn 1 = 2 ∧ t.turn 2 = 4) ∧
      (t.shape 0).1 + (t.shape 1).2 = n ∧ (t.shape 2).1 + (t.shape 0).2 = n ∧
      (t.shape 1).1 + (t.shape 2).2 = n) ∨
    ((t.turn 0 = 4 ∧ t.turn 1 = 0 ∧ t.turn 2 = 2) ∧
      (t.shape 0).2 + (t.shape 1).1 = n ∧ (t.shape 2).2 + (t.shape 0).1 = n ∧
      (t.shape 1).2 + (t.shape 2).1 = n) := by
  have e₀ : permutation 0 = 2 := by decide
  have e₁ : permutation 1 = 0 := by decide
  have e₂ : permutation 2 = 1 := by decide
  have h₁ := t.bottom_length
  have h₂ := t.rotated.bottom_length
  have h₃ := t.rotated.rotated.bottom_length
  simp only [rotated, Function.comp_apply, e₀, e₁, e₂] at h₂ h₃
  rcases t.cyclic_turns with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact Or.inl ⟨⟨a, b, c⟩, by simpa [a, b, c] using h₁,
      by simpa [a, b, c] using h₂, by simpa [a, b, c] using h₃⟩
  · exact Or.inr ⟨⟨a, b, c⟩, by simpa [a, b, c] using h₁,
      by simpa [a, b, c] using h₂, by simpa [a, b, c] using h₃⟩

/-- The central junction of three cyclic regions is forced. A strict
inequality in either direction leaves a face in one orientation uncovered. -/
theorem central_junction {n h k c : ℕ} (hh : 0 < h) (hhc : h < c) (hcn : c < n)
    (hcover : ∀ (d : Fin 2) (x y : ℤ), 0 ≤ x → 0 ≤ y →
      x + y ≤ (n : ℤ) - d.val - 1 →
      (x < h ∧ x + y ≤ (c : ℤ) - d.val - 1) ∨
      ((h : ℤ) ≤ x ∧ y < k) ∨
      ((k : ℤ) ≤ y ∧ (c : ℤ) - d.val ≤ x + y)) :
    c = h + k := by
  rcases lt_trichotomy c (h + k) with hlt | heq | hgt
  · have h := hcover 1 ((h : ℤ) - 1) ((c : ℤ) - h)
      (by omega) (by omega) (by norm_num; omega)
    norm_num at h
    omega
  · exact heq
  · have h := hcover 0 h k (by omega) (by omega) (by norm_num; omega)
    norm_num at h
    omega

end ThreeCornerCover

end A389392
