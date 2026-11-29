import Grid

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

end A389392
