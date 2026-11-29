import BottomJoin

open OMA.S_oeis_a389392

namespace A389392
namespace CornerIndexedTiling

private theorem split_diagonal_lengths {n a b k c e : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hn : a + b + k < n)
    (hcover : ∀ (d : Fin 2) (x y : ℤ), 0 ≤ x → 0 ≤ y → x + y ≤ n - d.val - 1 →
      let A := x < a ∧ x + y ≤ c - d.val - 1
      let B := a ≤ x ∧ x < a + b ∧ x + y ≤ e - d.val - 1
      let C := a + b ≤ x ∧ y < k
      let D := k ≤ y ∧ c - d.val ≤ x + y
      (A ∨ B ∨ C ∨ D) ∧ ¬ (B ∧ D)) :
    c = a + b + k ∧ e = a + b + k := by
  have hbelow := hcover 1 (a + b - 1) (k - 1) (by omega) (by omega) (by norm_num; omega)
  have hright := hcover 0 (a + b) k (by omega) (by omega) (by norm_num; omega)
  have hleftUp := hcover 0 (a + b - 1) k (by omega) (by omega) (by norm_num; omega)
  have hleftDown := hcover 1 (a + b - 1) k (by omega) (by omega) (by norm_num; omega)
  norm_num at hbelow hright hleftUp hleftDown
  omega

set_option maxHeartbeats 1000000 in
/-- In the unreflected bottom orientation, the four shapes come from
splitting one tile in the three-leg construction. -/
theorem split_family_of_440 {n : ℕ} (t : CornerIndexedTiling n)
    (hbottom : t.bottom) (h₀ : t.turn 0 = 4) (h₃ : t.turn 3 = 4) (h₁ : t.turn 1 = 0) :
    ∃ a b k l : ℕ, 0 < a ∧ 0 < b ∧ 0 < k ∧ 0 < l ∧ n = a + b + k + l ∧
      Finset.univ.image t.shape =
        {(a + b + k, a), (b + k, b), (k + l, k), (l + a + b, l)} := by
  have hmost := t.fourth_meets_at_most_one_side
  have hleft : ¬ t.rotate.bottom := fun h => hmost.1 ⟨hbottom, t.rotate_bottom_iff_left.mp h⟩
  have hdiag : ¬ t.rotate.rotate.bottom := fun h =>
    hmost.2.2 ⟨t.rotate_left_iff_diagonal.mp (t.rotate.rotate_bottom_iff_left.mp h), hbottom⟩
  have ho := origin_face_placement (t.shortShape 0).1 (t.shortShape 0).2.1
    _ _ (t.inside 0) (by simpa [upFace] using t.origin)
  have hr := right_corner_placement (t.shortShape 1).1 (t.shortShape 1).2.1
    _ _ (t.inside 1) (by simpa [upFace] using t.right)
  have ht := top_corner_placement (t.shortShape 2).1 (t.shortShape 2).2.1
    _ _ (t.inside 2) (by simpa [upFace] using t.top)
  obtain ⟨_, hs₀⟩ := ho.resolve_left (by simp [h₀])
  obtain ⟨_, hs₁⟩ := hr.resolve_left (by simp [h₁])
  obtain ⟨h₂val, hs₂⟩ := ht.resolve_left (by
    rintro ⟨h₂val, _⟩
    have h₂ : t.turn 2 = 4 := Fin.ext h₂val
    apply t.rotate.rotate.no_two_bottom_legs hdiag
    rw [t.rotate.rotated_corner_turns.1, t.rotate.rotated_corner_turns.2.1,
      t.rotated_corner_turns.2.2, t.rotated_corner_turns.1, h₁, h₂]
    decide)
  have h₂ : t.turn 2 = 2 := Fin.ext h₂val
  have heLeft := t.rotate.bottom_length_of_no_fourth hleft
  have heDiag := t.rotate.rotate.bottom_length_of_no_fourth hdiag
  simp only [t.rotated_corner_turns.1, t.rotated_corner_turns.2.1, t.rotated_corner_turns.2.2,
    t.rotate.rotated_corner_turns.1, t.rotate.rotated_corner_turns.2.1,
    t.rotated_corner_shapes.1, t.rotated_corner_shapes.2.1, t.rotated_corner_shapes.2.2,
    t.rotate.rotated_corner_shapes.1, t.rotate.rotated_corner_shapes.2.1] at heLeft heDiag
  simp [h₀, h₁, h₂] at heLeft heDiag
  have hjoin := t.bottom_joins hbottom
  dsimp only at hjoin
  obtain ⟨_, _, hstart, hend⟩ := hjoin.1
  rw [h₃, h₀, hs₀] at hstart
  rw [h₃, h₁, hs₁] at hend
  change (t.shift 3).1 = 0 + (t.shape 0).2 at hstart
  change (t.shift 3).1 + (t.shape 3).2 = (n : ℤ) - (t.shape 1).1 at hend
  obtain ⟨x₃, hx₃⟩ := hbottom
  have hregion := (covers_iff_face_region (t.shortShape 3).1 (t.shortShape 3).2.1 _ _ 0 x₃ 0).mp
    (by simpa [upFace] using hx₃)
  have hshift := (bottom_contact_footprint (t.shortShape 3).1 (t.shortShape 3).2.1
    _ _ (t.inside 3) x₃ hregion).1
  simp [h₃] at hshift
  have hs₃ : t.shift 3 = (((t.shape 0).2 : ℤ), ((t.shape 3).1 : ℤ)) :=
    Prod.ext (by omega) hshift
  let a := (t.shape 0).2
  let b := (t.shape 3).2
  let k := (t.shape 1).2
  let l := (t.shape 2).2
  let c := (t.shape 0).1
  let e : ℤ := (a : ℤ) + (t.shape 3).1
  have hshort0 := t.shortShape 0
  have hshort1 := t.shortShape 1
  have hshort2 := t.shortShape 2
  have hshort3 := t.shortShape 3
  have hlength : (c : ℤ) = (a : ℤ) + b + k ∧ e = (a : ℤ) + b + k := by
    apply split_diagonal_lengths (n := n)
      (by dsimp [a]; omega) (by dsimp [b]; omega) (by dsimp [k]; omega)
      (by dsimp [a, b, k]; omega)
    intro d x y hx hy hsum
    have hp := boardFace_iff_index.mpr ⟨d, x, y, hx, hy, hsum, rfl⟩
    have hc := t.uniqueCover _ hp
    have he (j : Fin 4) := covers_iff_face_region (t.shortShape j).1
      (t.shortShape j).2.1 (t.turn j) (t.shift j) d x y
    simp only [he] at hc
    have ha : (tileFaceRegion (t.shape 0) (t.turn 0) (t.shift 0) d).contains x y ↔
        (x < a ∧ x + y ≤ (c : ℤ) - d.val - 1) := by
      rw [h₀, hs₀, four_footprint]
      dsimp [a, c]
      omega
    have hb : (tileFaceRegion (t.shape 3) (t.turn 3) (t.shift 3) d).contains x y ↔
        ((a : ℤ) ≤ x ∧ x < (a : ℤ) + b ∧ x + y ≤ e - d.val - 1) := by
      rw [h₃, hs₃, four_footprint]
      dsimp [a, b, e]
      omega
    have hk : (tileFaceRegion (t.shape 1) (t.turn 1) (t.shift 1) d).contains x y ↔
        ((a : ℤ) + b ≤ x ∧ y < k) := by
      rw [h₁, hs₁, zero_footprint]
      dsimp [a, b, k]
      omega
    have hl : (tileFaceRegion (t.shape 2) (t.turn 2) (t.shift 2) d).contains x y ↔
        ((k : ℤ) ≤ y ∧ (c : ℤ) - d.val ≤ x + y) := by
      rw [h₂, hs₂, two_footprint]
      dsimp [k, c]
      omega
    obtain ⟨j, hj, hu⟩ := hc
    dsimp only
    constructor
    · fin_cases j
      · exact Or.inl (ha.mp hj)
      · exact Or.inr (Or.inr (Or.inl (hk.mp hj)))
      · exact Or.inr (Or.inr (Or.inr (hl.mp hj)))
      · exact Or.inr (Or.inl (hb.mp hj))
    · rintro ⟨hb', hl'⟩
      exact (by decide : (3 : Fin 4) ≠ 2) ((hu 3 (hb.mpr hb')).trans (hu 2 (hl.mpr hl')).symm)
  have hsum : n = a + b + k + l := by
    dsimp [c, a, b, k, l] at hlength ⊢
    clear * - hlength heLeft
    omega
  have hshape0 : t.shape 0 = (a + b + k, a) :=
    Prod.ext (by dsimp [c] at hlength; exact_mod_cast hlength.1) rfl
  have hshape3 : t.shape 3 = (b + k, b) :=
    Prod.ext (by dsimp [e] at hlength; omega) rfl
  have hshape1 : t.shape 1 = (k + l, k) :=
    Prod.ext (by
      dsimp [a, b, k, l] at hsum ⊢
      clear * - hsum hstart hend
      omega) rfl
  have hshape2 : t.shape 2 = (l + a + b, l) :=
    Prod.ext (by
      dsimp [a, b, k, l] at hsum ⊢
      clear * - hsum heDiag
      omega) rfl
  refine ⟨a, b, k, l, hshort0.1, hshort3.1, hshort1.1, hshort2.1, hsum, ?_⟩
  ext p
  simp [Fin.exists_fin_succ, eq_comm, hshape0, hshape1, hshape2, hshape3]
  clear * - p
  tauto

end CornerIndexedTiling
end A389392
