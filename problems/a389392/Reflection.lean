import SplitConverse

open OMA.S_oeis_a389392

namespace A389392
namespace CornerIndexedTiling

private theorem transpose_cover {b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point) (d : Fin 2) (x y : ℤ) :
    covers (b, s) (transposeTurn turn) (transposeShift (b, s) turn shift)
        (3 * x + d.val + 1, 3 * y + d.val + 1) ↔
      covers (b, s) turn shift (3 * y + d.val + 1, 3 * x + d.val + 1) :=
  (covers_iff_face_region hs hb _ _ _ _ _).trans
    ((transpose_face_region (b, s) turn shift d x y).trans
      (covers_iff_face_region hs hb _ _ _ _ _).symm)

private def transposeIndex : Fin 4 ≃ Fin 4 := Equiv.swap 1 2

/-- Swapping the board coordinates exchanges the right and top corners. -/
def transpose {n : ℕ} (t : CornerIndexedTiling n) : CornerIndexedTiling n := by
  let e := transposeIndex
  let shape j := t.shape (e j)
  let turn j := transposeTurn (t.turn (e j))
  let shift j := transposeShift (shape j) (t.turn (e j)) (t.shift (e j))
  have short j := t.shortShape (e j)
  have cover (j : Fin 4) (d : Fin 2) (x y : ℤ) :
      covers (shape j) (turn j) (shift j) (3*x+d.val+1, 3*y+d.val+1) ↔
        covers (t.shape (e j)) (t.turn (e j)) (t.shift (e j))
          (3*y+d.val+1, 3*x+d.val+1) :=
    transpose_cover (short j).1 (short j).2.1 _ _ d x y
  have e₀ : e 0 = 0 := by decide
  have e₁ : e 1 = 2 := by decide
  have e₂ : e 2 = 1 := by decide
  refine ⟨shape, turn, shift, short, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    apply face_containment_implies_vertices (short j).1 (short j).2.1
    intro d x y h
    have hcover := (cover j d x y).mp ((covers_iff_face_region (short j).1 (short j).2.1 _ _ _ _ _).mpr h)
    have hboard := covered_index_in_board (short j).1 (short j).2.1 _ _ (t.inside (e j)) d y x hcover
    obtain ⟨f, a, b, ha, hb, hs, he⟩ := boardFace_iff_index.mp hboard
    rw [Prod.mk.injEq] at he
    exact (boardIndexRegion_contains n d x y).mpr (by omega)
  · intro p hp
    obtain ⟨d, x, y, hx, hy, hsum, rfl⟩ := boardFace_iff_index.mp hp
    have hswap : BoardFace n (3 * y + d.val + 1, 3 * x + d.val + 1) := boardFace_iff_index.mpr ⟨d, y, x, hy, hx, by omega, rfl⟩
    obtain ⟨j, hj, hu⟩ := t.uniqueCover _ hswap
    refine ⟨e.symm j, (cover _ _ _ _).mpr ?_, fun k hk => e.injective ?_⟩
    · simpa only [Equiv.apply_symm_apply] using hj
    · simpa only [Equiv.apply_symm_apply] using hu (e k) ((cover _ _ _ _).mp hk)
  · simpa [upFace, e₀] using (cover 0 0 0 0).mpr (by simpa [upFace, e₀] using t.origin)
  · simpa [upFace] using (cover 1 0 ((n : ℤ) - 1) 0).mpr (by simpa [upFace, e₁] using t.top)
  · simpa [upFace] using (cover 2 0 0 ((n : ℤ) - 1)).mpr (by simpa [upFace, e₂] using t.right)

private theorem transpose_data {n : ℕ} (t : CornerIndexedTiling n) :
    t.transpose.turn 0 = transposeTurn (t.turn 0) ∧
    t.transpose.turn 2 = transposeTurn (t.turn 1) ∧
    t.transpose.turn 3 = transposeTurn (t.turn 3) ∧
    t.transpose.shape 3 = t.shape 3 ∧
    t.transpose.shift 3 = transposeShift (t.shape 3) (t.turn 3) (t.shift 3) := by
  have e₀ : transposeIndex 0 = 0 := by decide
  have e₂ : transposeIndex 2 = 1 := by decide
  have e₃ : transposeIndex 3 = 3 := by decide
  simp [transpose, e₀, e₂, e₃]

private theorem transpose_left_of_bottom {n : ℕ} (t : CornerIndexedTiling n)
    (h : t.bottom) : t.transpose.left := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨_, _, hr, hs, hp⟩ := t.transpose_data
  refine ⟨x, ?_⟩
  rw [hs, hr, hp]
  simpa [upFace] using (transpose_cover (t.shortShape 3).1 (t.shortShape 3).2.1
    (t.turn 3) (t.shift 3) 0 0 x).mpr (by simpa [upFace] using hx)

private theorem same_shape_image (f g : Fin 4 → Shape)
    (h : ∀ s, (∃ j, f j = s) ↔ ∃ j, g j = s) :
    Finset.univ.image f = Finset.univ.image g := by
  ext s
  simpa using h s

private theorem transpose_shape_image {n : ℕ} (t : CornerIndexedTiling n) :
    Finset.univ.image t.transpose.shape = Finset.univ.image t.shape := by
  apply same_shape_image
  intro s
  change (∃ j, t.shape (transposeIndex j) = s) ↔ ∃ j, t.shape j = s
  exact ⟨fun ⟨j, hj⟩ => ⟨transposeIndex j, hj⟩,
    fun ⟨j, hj⟩ => ⟨transposeIndex.symm j, by simpa using hj⟩⟩

private theorem rotate_shape_image {n : ℕ} (t : CornerIndexedTiling n) :
    Finset.univ.image t.rotate.shape = Finset.univ.image t.shape := by
  obtain ⟨h₀, h₁, h₂⟩ := t.rotated_corner_shapes
  have h₃ := t.rotate_fourth_data.1
  apply same_shape_image
  intro s
  simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, or_false]
  change (t.rotate.shape 0 = s ∨ t.rotate.shape 1 = s ∨
    t.rotate.shape 2 = s ∨ t.rotate.shape 3 = s) ↔ _
  rw [h₀, h₁, h₂, h₃]
  tauto

private theorem split_family_of_bottom {n : ℕ} (t : CornerIndexedTiling n) (hb : t.bottom) :
    ∃ a b k l : ℕ, 0 < a ∧ 0 < b ∧ 0 < k ∧ 0 < l ∧ n = a + b + k + l ∧
      Finset.univ.image t.shape =
        {(a + b + k, a), (b + k, b), (k + l, k), (l + a + b, l)} := by
  rcases t.split_bottom_turns hb with ⟨h₀, h₃, h₁⟩ | ⟨h₀, h₃, h₁⟩
  · have hbottom := t.transpose.rotate_bottom_iff_left.mpr (t.transpose_left_of_bottom hb)
    obtain ⟨ht₀, ht₂, ht₃, _, _⟩ := t.transpose_data
    obtain ⟨hr₀, hr₁, _⟩ := t.transpose.rotated_corner_turns
    have hr₃ := t.transpose.rotate_fourth_data.2.1
    have h440 : t.transpose.rotate.turn 0 = 4 ∧ t.transpose.rotate.turn 3 = 4 ∧
        t.transpose.rotate.turn 1 = 0 := by
      rw [hr₀, hr₁, hr₃, ht₀, ht₂, ht₃, h₀, h₁, h₃]
      decide
    simpa only [rotate_shape_image, transpose_shape_image] using
      t.transpose.rotate.split_family_of_440 hbottom h440.1 h440.2.1 h440.2.2
  · exact t.split_family_of_440 hb h₀ h₃ h₁

/-- Every short four-tile cover has a shape set from the split construction. -/
theorem split_family {n : ℕ} (t : CornerIndexedTiling n) :
    ∃ a b k l : ℕ, 0 < a ∧ 0 < b ∧ 0 < k ∧ 0 < l ∧ n = a + b + k + l ∧
      Finset.univ.image t.shape =
        {(a + b + k, a), (b + k, b), (k + l, k), (l + a + b, l)} := by
  rcases t.fourth_meets_some_side with hb | hl | hd
  · exact t.split_family_of_bottom hb
  · simpa only [rotate_shape_image] using
      t.rotate.split_family_of_bottom (t.rotate_bottom_iff_left.mpr hl)
  · simpa only [rotate_shape_image] using t.rotate.rotate.split_family_of_bottom
      (t.rotate.rotate_bottom_iff_left.mpr (t.rotate_left_iff_diagonal.mpr hd))

end CornerIndexedTiling
end A389392
