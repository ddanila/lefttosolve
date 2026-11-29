import Grid
import CyclicGap
import Boundary
import BoundaryClassification
import ThreeTiles
import InteriorGap

open OMA.S_oeis_a389392

namespace A389392

/-- The upward interval and the downward endpoint offsets of a tile
touching the bottom of the board. -/
structure BottomContact where
  start : ℤ
  finish : ℤ
  leftOffset : ℤ
  rightOffset : ℤ

def bottomContact (shape : Shape) (turn : Fin 6) (u : ℤ) : BottomContact :=
  let b : ℤ := shape.1
  let s : ℤ := shape.2
  ![⟨u, u + b, 0, 1⟩, ⟨0, 0, 0, 0⟩, ⟨u - s, u, 1, 1⟩,
    ⟨u - b + s, u, 1, 0⟩, ⟨u, u + s, 0, 0⟩, ⟨0, 0, 0, 0⟩] turn

/-- The bottom-row footprint is an exact interval for either face
orientation. Turns one and five cannot cover an upward bottom face. -/
theorem bottom_contact_footprint {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point)
    (hin : ∀ i, inBoard n (place turn shift (corners (b, s) i)))
    (x : ℤ) (hx : (tileFaceRegion (b, s) turn shift 0).contains x 0) :
    let contact := bottomContact (b, s) turn shift.1
    (turn.val = 0 ∧ shift.2 = 0 ∨ turn.val = 2 ∧ shift.2 = 0 ∨
      turn.val = 3 ∧ shift.2 = s ∨ turn.val = 4 ∧ shift.2 = b) ∧
    ∀ z : ℤ,
      ((tileFaceRegion (b, s) turn shift 0).contains z 0 ↔ contact.start ≤ z ∧ z < contact.finish) ∧
      ((tileFaceRegion (b, s) turn shift 1).contains z 0 ↔
        contact.start - contact.leftOffset ≤ z ∧ z < contact.finish - contact.rightOffset) := by
  have hsInt : (0 : ℤ) < s := by exact_mod_cast hs
  have hv := (tile_vertices_inBoard_iff hb.le turn shift).mp hin
  fin_cases turn <;>
    norm_num [tileVertexRegion, tileFaceRegion, IndexRegion.contains, bottomContact] at hx hv ⊢
  all_goals first | exact False.elim (by omega) | skip
  all_goals exact ⟨by omega, fun z => ⟨by omega, by omega⟩⟩

/-- Exact coverage fixes both endpoints of the middle upward interval. -/
theorem bottom_middle_endpoints (n a c lo hi : ℤ)
    (ha : 0 ≤ a) (hc : c ≤ n) (hlo : 0 ≤ lo) (hne : lo < hi) (hhi : hi ≤ n)
    (hcover : ∀ x : ℤ, 0 ≤ x → x < n →
      exactlyOneOfThree (x < a) (lo ≤ x ∧ x < hi) (c ≤ x)) :
    lo = a ∧ hi = c := by
  have hstart := middle_interval_starts_after_prefix n a c lo hi ha hlo hne hhi hcover
  have hend := hcover (hi - 1) (by omega) (by omega)
  unfold exactlyOneOfThree at hend
  have hp : hi ≤ c := by omega
  have hsuffix := hcover (c - 1) (by omega) (by omega)
  unfold exactlyOneOfThree at hsuffix
  exact ⟨hstart, by omega⟩

/-- At each downward join the endpoint offsets on the two incident
tiles must agree. -/
theorem bottom_join_offsets (n a c leftLoss middleGain middleLoss rightGain : ℤ)
    (ha : 0 < a) (hac : a < c) (hc : c < n)
    (hL : 0 ≤ leftLoss ∧ leftLoss ≤ 1)
    (hM₁ : 0 ≤ middleGain ∧ middleGain ≤ 1)
    (hM₂ : 0 ≤ middleLoss ∧ middleLoss ≤ 1)
    (hR : 0 ≤ rightGain ∧ rightGain ≤ 1)
    (hcover : ∀ x : ℤ, 0 ≤ x → x < n - 1 →
      exactlyOneOfThree (x < a - leftLoss)
        (a - middleGain ≤ x ∧ x < c - middleLoss) (c - rightGain ≤ x)) :
    middleGain = leftLoss ∧ middleLoss = rightGain := by
  have hleft := hcover (a - 1) (by omega) (by omega)
  have hright := hcover (c - 1) (by omega) (by omega)
  unfold exactlyOneOfThree at hleft hright
  exact ⟨by omega, by omega⟩

private theorem bottomContact_offsets (shape : Shape) (turn : Fin 6) (u : ℤ) :
    ((bottomContact shape turn u).leftOffset = if turn = 2 ∨ turn = 3 then 1 else 0) ∧
    ((bottomContact shape turn u).rightOffset = if turn = 0 ∨ turn = 2 then 1 else 0) := by
  fin_cases turn <;> norm_num [bottomContact, Fin.ext_iff]

namespace CornerIndexedTiling

/-- Exact coverage determines the joins and limits the turns of
the origin tile, fourth tile and right tile to four triples. -/
theorem bottom_joins {n : ℕ} (t : CornerIndexedTiling n) (hbottom : t.bottom) :
    let C (j : Fin 4) := bottomContact (t.shape j) (t.turn j) (t.shift j).1
    ((C 0).start = 0 ∧ (C 1).finish = n ∧
      (C 3).start = (C 0).finish ∧ (C 3).finish = (C 1).start) ∧
    ((t.turn 0 = 4 ∧ t.turn 3 = 0 ∧ t.turn 1 = 2) ∨
      (t.turn 0 = 0 ∧ t.turn 3 = 2 ∧ t.turn 1 = 2) ∨
      (t.turn 0 = 0 ∧ t.turn 3 = 3 ∧ t.turn 1 = 0) ∨
      (t.turn 0 = 4 ∧ t.turn 3 = 4 ∧ t.turn 1 = 0)) := by
  let C (j : Fin 4) := bottomContact (t.shape j) (t.turn j) (t.shift j).1
  let R (j : Fin 4) (d : Fin 2) (x : ℤ) :=
    (tileFaceRegion (t.shape j) (t.turn j) (t.shift j) d).contains x 0
  have owns (j : Fin 4) (d : Fin 2) (x : ℤ) :
      covers (t.shape j) (t.turn j) (t.shift j) (3 * x + d.val + 1, d.val + 1) ↔ R j d x := by
    simpa using covers_iff_face_region (t.shortShape j).1 (t.shortShape j).2.1
      (t.turn j) (t.shift j) d x 0
  have h0 : R 0 0 0 := (owns 0 0 0).mp (by simpa [upFace] using t.origin)
  have h1 : R 1 0 (n - 1) := (owns 1 0 (n - 1)).mp (by simpa [upFace] using t.right)
  obtain ⟨x₃, hx₃⟩ := hbottom
  have h3 : R 3 0 x₃ := (owns 3 0 x₃).mp (by simpa [upFace] using hx₃)
  have footprint (j : Fin 4) (x : ℤ) (hx : R j 0 x) :
      (t.turn j).val = 0 ∨ (t.turn j).val = 2 ∨ (t.turn j).val = 3 ∨ (t.turn j).val = 4 := by
    have h := bottom_contact_footprint (t.shortShape j).1 (t.shortShape j).2.1 _ _ (t.inside j) x hx
    dsimp only at h
    omega
  have rows (j : Fin 4) (x : ℤ) (hx : R j 0 x) (z : ℤ) :
      (R j 0 z ↔ (C j).start ≤ z ∧ z < (C j).finish) ∧
      (R j 1 z ↔ (C j).start - (C j).leftOffset ≤ z ∧ z < (C j).finish - (C j).rightOffset) :=
    (bottom_contact_footprint (t.shortShape j).1 (t.shortShape j).2.1 _ _ (t.inside j) x hx).2 z
  have bounds (j : Fin 4) (x : ℤ) (hx : R j 0 x) :
      0 ≤ (C j).start ∧ (C j).start < (C j).finish ∧ (C j).finish ≤ n := by
    obtain ⟨ha, hb⟩ := ((rows j x hx x).1).mp hx
    have bound (z : ℤ) (hz : R j 0 z) : 0 ≤ z ∧ z < n := by
      have hp := covered_index_in_board (t.shortShape j).1 (t.shortShape j).2.1
        _ _ (t.inside j) 0 z 0
        ((covers_iff_face_region (t.shortShape j).1 (t.shortShape j).2.1 _ _ _ _ _).mpr hz)
      obtain ⟨d, a, b, ha, hb, hs, he⟩ := boardFace_iff_index.mp hp
      simp only [Prod.mk.injEq, Fin.val_zero, Nat.cast_zero, add_zero, mul_zero, zero_add] at he
      omega
    have hs := bound (C j).start (((rows j x hx _).1).mpr ⟨le_rfl, by omega⟩)
    have he := bound ((C j).finish - 1) (((rows j x hx _).1).mpr ⟨by omega, by omega⟩)
    exact ⟨hs.1, by omega, by omega⟩
  have contact0 := bounds 0 0 h0
  have contact1 := bounds 1 (n - 1) h1
  have contact3 := bounds 3 x₃ h3
  have start0 : (C 0).start = 0 := by
    have := ((rows 0 0 h0 0).1).mp h0
    omega
  have finish1 : (C 1).finish = n := by
    have := ((rows 1 (n - 1) h1 (n - 1)).1).mp h1
    omega
  have exactRow (d : Fin 2) (z : ℤ) (hz : 0 ≤ z) (hn : z + 0 ≤ (n : ℤ) - d.val - 1) :
      exactlyOneOfThree (R 0 d z) (R 3 d z) (R 1 d z) := by
    have hface : BoardFace n (3 * z + d.val + 1, d.val + 1) :=
      boardFace_iff_index.mpr ⟨d, z, 0, hz, by omega, hn, by simp⟩
    have hc := t.uniqueCover _ hface
    simp only [owns] at hc
    simp [ExistsUnique, Fin.exists_fin_succ, Fin.forall_fin_succ] at hc
    have htop : ¬ R 2 d z := fun h => top_corner_avoids_bottom_row
      (t.shortShape 2).1 (t.shortShape 2).2.1 (t.shortShape 2).2.2 _ _
      (t.inside 2) (by simpa [upFace] using t.top) z d ((owns 2 d z).mpr h)
    unfold exactlyOneOfThree
    tauto
  have endpoints := bottom_middle_endpoints n (C 0).finish (C 1).start (C 3).start (C 3).finish
    (by omega) (by omega) contact3.1 contact3.2.1 contact3.2.2 (by
      intro z hz hn
      have h := exactRow 0 z hz (by norm_num; omega)
      rw [(rows 0 0 h0 z).1, (rows 1 (n - 1) h1 z).1, (rows 3 x₃ h3 z).1, start0, finish1] at h
      simpa [hz, hn] using h)
  have off (j : Fin 4) := bottomContact_offsets (t.shape j) (t.turn j) (t.shift j).1
  have nonneg (j : Fin 4) :
      (0 ≤ (C j).leftOffset ∧ (C j).leftOffset ≤ 1) ∧
      (0 ≤ (C j).rightOffset ∧ (C j).rightOffset ≤ 1) := by
    dsimp only [C]
    rw [(off j).1, (off j).2]
    split <;> split <;> norm_num
  have join := bottom_join_offsets n (C 0).finish (C 1).start (C 0).rightOffset
    (C 3).leftOffset (C 3).rightOffset (C 1).leftOffset (by omega) (by omega) (by omega)
    (nonneg 0).2 (nonneg 3).1 (nonneg 3).2 (nonneg 1).1 (by
      intro z hz hn
      have h := exactRow 1 z hz (by norm_num; omega)
      rw [(rows 0 0 h0 z).2, (rows 1 (n - 1) h1 z).2, (rows 3 x₃ h3 z).2,
        start0, finish1, endpoints.1, endpoints.2] at h
      have hleft : -(C 0).leftOffset ≤ z := by have := (nonneg 0).1; omega
      have hright : z < (n : ℤ) - (C 1).rightOffset := by have := (nonneg 1).2; omega
      simpa [hleft, hright] using h)
  refine ⟨⟨start0, finish1, endpoints.1, endpoints.2⟩, ?_⟩
  have turn0 : t.turn 0 = 0 ∨ t.turn 0 = 4 :=
    (origin_face_placement (t.shortShape 0).1 (t.shortShape 0).2.1
      _ _ (t.inside 0) (by simpa [upFace] using t.origin)).imp And.left And.left
  have turn1 : t.turn 1 = 2 ∨ t.turn 1 = 0 :=
    (right_corner_placement (t.shortShape 1).1 (t.shortShape 1).2.1
      _ _ (t.inside 1) (by simpa [upFace] using t.right)).imp
        (fun h => Fin.ext h.1) (fun h => Fin.ext h.1)
  have turn3 : t.turn 3 = 0 ∨ t.turn 3 = 2 ∨ t.turn 3 = 3 ∨ t.turn 3 = 4 :=
    (footprint 3 x₃ h3).imp (fun h => Fin.ext h) (fun h =>
      h.imp (fun h => Fin.ext h) (fun h => h.imp (fun h => Fin.ext h) (fun h => Fin.ext h)))
  simp only [C, (off 0).2, (off 1).1, (off 3).1, (off 3).2] at join
  rcases turn0 with h₀ | h₀ <;> rcases turn1 with h₁ | h₁ <;>
    rcases turn3 with h₃ | h₃ | h₃ | h₃ <;>
    simp [h₀, h₁, h₃] at join ⊢

private theorem long_bottom_bases_require_fourth {n : ℕ} (t : CornerIndexedTiling n)
    (h₀ : t.turn 0 = 0) (h₁ : t.turn 1 = 0) :
    ∃ x : ℤ, covers (t.shape 3) (t.turn 3) (t.shift 3) (3 * x + 2, 2) := by
  have hshort0 := t.shortShape 0
  have hshort1 := t.shortShape 1
  obtain ⟨_, hs₀⟩ := (origin_face_placement hshort0.1 hshort0.2.1 _ _ (t.inside 0)
    (by simpa [upFace] using t.origin)).resolve_right (by simp [h₀])
  obtain ⟨_, hs₁⟩ := (right_corner_placement hshort1.1 hshort1.2.1 _ _ (t.inside 1)
    (by simpa [upFace] using t.right)).resolve_left (by simp [h₁])
  let x : ℤ := ((t.shape 0).1 : ℤ) - 1
  have hx : 0 ≤ x := by dsimp [x]; omega
  have hsmall (d : Fin 2) : x + 0 ≤ (n : ℤ) - d.val - 1 := by dsimp [x]; omega
  have hface (d : Fin 2) : BoardFace n (3 * x + d.val + 1, d.val + 1) :=
    boardFace_iff_index.mpr ⟨d, x, 0, hx, by omega, hsmall d, by simp⟩
  have hA (d : Fin 2) :
      covers (t.shape 0) (t.turn 0) (t.shift 0) (3 * x + d.val + 1, d.val + 1) ↔
        0 ≤ x ∧ x ≤ (t.shape 0).1 - (d.val : ℤ) - 1 := by
    rw [h₀, hs₀]
    simpa only [zero_add] using bottom_row_tile hshort0.1 hshort0.2.1 0 x d
  have hB (d : Fin 2) :
      covers (t.shape 1) (t.turn 1) (t.shift 1) (3 * x + d.val + 1, d.val + 1) ↔
        (n : ℤ) - (t.shape 1).1 ≤ x ∧ x ≤ n - (d.val : ℤ) - 1 := by
    rw [h₁, hs₁, bottom_row_tile hshort1.1 hshort1.2.1]
    omega
  obtain ⟨i, _, hu⟩ := t.uniqueCover _ (hface 0)
  have hgap : x < (n : ℤ) - (t.shape 1).1 := by
    by_contra! hc
    have hfirst := (hA 0).mpr ⟨hx, by simp [x]⟩
    have hsecond := (hB 0).mpr ⟨hc, by simpa using hsmall 0⟩
    exact (by decide : (0 : Fin 4) ≠ 1) ((hu 0 hfirst).trans (hu 1 hsecond).symm)
  obtain ⟨j, hj, _⟩ := t.uniqueCover _ (hface 1)
  fin_cases j
  · have hf := (hA 1).mp hj
    norm_num [x] at hf
  · exact (hgap.not_ge ((hB 1).mp hj).1).elim
  · exact (top_corner_avoids_bottom_row (t.shortShape 2).1 (t.shortShape 2).2.1
      (t.shortShape 2).2.2 _ _ (t.inside 2) (by simpa [upFace] using t.top) x 1 hj).elim
  · change covers (t.shape 3) (t.turn 3) (t.shift 3) _ at hj
    exact ⟨x, by simpa [add_assoc] using hj⟩

private theorem fourth_bottom_absent_of_positive_min {n : ℕ} (t : CornerIndexedTiling n)
    (hmin : 0 < (tileVertexRegion (t.shape 3) (t.turn 3) (t.shift 3)).ly)
    (x : ℤ) : ¬ covers (t.shape 3) (t.turn 3) (t.shift 3) (3 * x + 2, 2) := by
  intro h
  have hh := (covers_iff_face_region (t.shortShape 3).1 (t.shortShape 3).2.1 _ _ 1 x 0).mp
    (by simpa [add_assoc] using h)
  exact hmin.not_ge hh.2.2.1

private theorem zero_fourth_interior_other_rows {n : ℕ} (t : CornerIndexedTiling n)
    (hbottom : t.bottom) (h₀ : t.turn 0 = 4) (h₁ : t.turn 1 = 2) (h₃ : t.turn 3 = 0) :
    (0 < (tileVertexRegion (t.rotate.shape 3) (t.rotate.turn 3) (t.rotate.shift 3)).ly) ∧
    (0 < (tileVertexRegion (t.rotate.rotate.shape 3) (t.rotate.rotate.turn 3)
      (t.rotate.rotate.shift 3)).ly) := by
  have hjoin := t.bottom_joins hbottom
  dsimp only at hjoin
  obtain ⟨_, _, hstart, hend⟩ := hjoin.1
  have hshort0 := t.shortShape 0
  have hshort1 := t.shortShape 1
  obtain ⟨_, hs₀⟩ := (origin_face_placement hshort0.1 hshort0.2.1 _ _ (t.inside 0)
    (by simpa [upFace] using t.origin)).resolve_left (by simp [h₀])
  obtain ⟨_, hs₁⟩ := (right_corner_placement hshort1.1 hshort1.2.1 _ _ (t.inside 1)
    (by simpa [upFace] using t.right)).resolve_right (by simp [h₁])
  rw [h₃, h₀, hs₀] at hstart
  rw [h₃, h₁, hs₁] at hend
  change (t.shift 3).1 = 0 + (t.shape 0).2 at hstart
  change (t.shift 3).1 + (t.shape 3).1 = (n : ℤ) - (t.shape 1).2 at hend
  obtain ⟨x, hx⟩ := hbottom
  have hregion := (covers_iff_face_region (t.shortShape 3).1 (t.shortShape 3).2.1 _ _ 0 x 0).mp
    (by simpa [upFace] using hx)
  have hy := (bottom_contact_footprint (t.shortShape 3).1 (t.shortShape 3).2.1
    _ _ (t.inside 3) x hregion).1
  simp [h₃] at hy
  simp only [t.rotate_fourth_data.1, t.rotate_fourth_data.2.1, t.rotate_fourth_data.2.2,
    t.rotate.rotate_fourth_data.1, t.rotate.rotate_fourth_data.2.1,
    t.rotate.rotate_fourth_data.2.2, h₃]
  change (0 : ℤ) < (rotateBoard n (t.shift 3)).2 ∧
    (0 : ℤ) < (rotateBoard n (rotateBoard n (t.shift 3))).2 - (t.shape 3).1
  simp only [rotateBoard]
  omega

/-- If the fourth tile meets the bottom, the two surviving join patterns
are the split construction and its reflection. -/
theorem split_bottom_turns {n : ℕ} (t : CornerIndexedTiling n) (hbottom : t.bottom) :
    (t.turn 0 = 0 ∧ t.turn 3 = 2 ∧ t.turn 1 = 2) ∨
    (t.turn 0 = 4 ∧ t.turn 3 = 4 ∧ t.turn 1 = 0) := by
  have hh := t.bottom_joins hbottom
  dsimp only at hh
  have htop : t.turn 2 = 4 ∨ t.turn 2 = 2 :=
    (top_corner_placement (t.shortShape 2).1 (t.shortShape 2).2.1
      _ _ (t.inside 2) (by simpa [upFace] using t.top)).imp
        (fun h => Fin.ext h.1) (fun h => Fin.ext h.1)
  have hmost := t.fourth_meets_at_most_one_side
  have hleft : ¬ t.rotate.bottom := fun h =>
    hmost.1 ⟨hbottom, t.rotate_bottom_iff_left.mp h⟩
  have hdiag : ¬ t.rotate.rotate.bottom := fun h =>
    hmost.2.2 ⟨t.rotate_left_iff_diagonal.mp (t.rotate.rotate_bottom_iff_left.mp h), hbottom⟩
  rcases hh.2 with ⟨a, b, c⟩ | h | ⟨a, b, c⟩ | h
  · obtain ⟨hmin₁, hmin₂⟩ := t.zero_fourth_interior_other_rows hbottom a c b
    rcases htop with hd | hd
    · have ht₀ : t.rotate.turn 0 = 0 := by rw [t.rotated_corner_turns.1, hd]; decide
      have ht₁ : t.rotate.turn 1 = 0 := by rw [t.rotated_corner_turns.2.1, a]; decide
      obtain ⟨x, hx⟩ := t.rotate.long_bottom_bases_require_fourth ht₀ ht₁
      exact (t.rotate.fourth_bottom_absent_of_positive_min hmin₁ x hx).elim
    · have ht₀ : t.rotate.rotate.turn 0 = 0 := by
        rw [t.rotate.rotated_corner_turns.1, t.rotated_corner_turns.2.2, c]
        decide
      have ht₁ : t.rotate.rotate.turn 1 = 0 := by
        rw [t.rotate.rotated_corner_turns.2.1, t.rotated_corner_turns.1, hd]
        decide
      obtain ⟨x, hx⟩ := t.rotate.rotate.long_bottom_bases_require_fourth ht₀ ht₁
      exact (t.rotate.rotate.fourth_bottom_absent_of_positive_min hmin₂ x hx).elim
  · exact Or.inl h
  · exfalso
    rcases htop with hd | hd
    · apply t.rotate.rotate.no_two_bottom_legs hdiag
      rw [t.rotate.rotated_corner_turns.1, t.rotate.rotated_corner_turns.2.1,
        t.rotated_corner_turns.2.2, t.rotated_corner_turns.1, c, hd]
      decide
    · apply t.rotate.no_two_bottom_legs hleft
      rw [t.rotated_corner_turns.1, t.rotated_corner_turns.2.1, hd, a]
      decide
  · exact Or.inr h

end CornerIndexedTiling

end A389392
