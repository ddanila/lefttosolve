import Grid
import Symmetry
import ThreeTiles

open OMA.S_oeis_a389392

namespace A389392

def upFace (x y : ℤ) : Point := (3 * x + 1, 3 * y + 1)

/-- A four-tile cover with short bases and the corner tiles indexed first. -/
structure CornerIndexedTiling (n : ℕ) where
  shape : Fin 4 → Shape
  turn : Fin 4 → Fin 6
  shift : Fin 4 → Point
  shortShape : ∀ j, 0 < (shape j).2 ∧ (shape j).2 < (shape j).1 ∧ (shape j).1 < n
  inside : ∀ j i, inBoard n (place (turn j) (shift j) (corners (shape j) i))
  uniqueCover : ∀ p, BoardFace n p → ∃! j, covers (shape j) (turn j) (shift j) p
  origin : covers (shape 0) (turn 0) (shift 0) (upFace 0 0)
  right : covers (shape 1) (turn 1) (shift 1) (upFace ((n : ℤ) - 1) 0)
  top : covers (shape 2) (turn 2) (shift 2) (upFace 0 ((n : ℤ) - 1))

private def cornerFace (n : ℕ) (j : Fin 3) : Point :=
  if j.val = 0 then upFace 0 0 else
    if j.val = 1 then upFace ((n : ℤ) - 1) 0 else upFace 0 ((n : ℤ) - 1)

private theorem cornerFace_inBoard {n : ℕ} (hn : 0 < n) (j : Fin 3) :
    BoardFace n (cornerFace n j) := by
  fin_cases j
  · exact boardFace_iff_index.mpr ⟨0, 0, 0, by omega, by omega, by simp; omega, rfl⟩
  · exact boardFace_iff_index.mpr ⟨0, (n : ℤ) - 1, 0, by omega, by omega, by simp, by norm_num [cornerFace, upFace]⟩
  · exact boardFace_iff_index.mpr ⟨0, 0, (n : ℤ) - 1, by omega, by omega, by simp, by norm_num [cornerFace, upFace]⟩

/-- Every indexed four-tile cover with short bases admits a reindexing
that places the three corner tiles first. -/
theorem corner_reindex {n : ℕ} {shape : Fin 4 → Shape}
    {turn : Fin 4 → Fin 6} {shift : Fin 4 → Point}
    (hshape : ∀ j, 0 < (shape j).2 ∧ (shape j).2 < (shape j).1 ∧ (shape j).1 < n)
    (hin : ∀ j i, inBoard n (place (turn j) (shift j) (corners (shape j) i)))
    (hcover : ∀ p, BoardFace n p → ∃! j, covers (shape j) (turn j) (shift j) p) :
    ∃ (e : Fin 4 ≃ Fin 4) (t : CornerIndexedTiling n),
      t.shape = shape ∘ e ∧ t.turn = turn ∘ e ∧ t.shift = shift ∘ e := by
  classical
  have hn : 0 < n := by have := (hshape 0).2.2; omega
  let choice (i : Fin 3) := Classical.choose (hcover _ (cornerFace_inBoard hn i))
  have hchoice (i : Fin 3) : covers (shape (choice i)) (turn (choice i))
      (shift (choice i)) (cornerFace n i) :=
    (Classical.choose_spec (hcover _ (cornerFace_inBoard hn i))).1
  have hinj : Function.Injective choice := by
    intro i j he
    by_contra hne
    have hi := hchoice i
    have hj := hchoice j
    rw [← he] at hj
    let a := choice i
    change covers (shape a) (turn a) (shift a) (cornerFace n i) at hi
    change covers (shape a) (turn a) (shift a) (cornerFace n j) at hj
    have hpair :
        let A := covers (shape a) (turn a) (shift a) (1, 1)
        let B := covers (shape a) (turn a) (shift a) (3 * ((n : ℤ) - 1) + 1, 1)
        let C := covers (shape a) (turn a) (shift a) (1, 3 * ((n : ℤ) - 1) + 1)
        (A ∧ B) ∨ (B ∧ C) ∨ (C ∧ A) := by
      dsimp only
      fin_cases i <;> fin_cases j
      all_goals try contradiction
      all_goals norm_num [cornerFace, upFace] at hi hj
      all_goals tauto
    exact (hshape a).2.2.ne
      (two_corner_faces_imply_full_base (hshape a).1 (hshape a).2.1 _ _ (hin a) hpair)
  have hcard : (Finset.univ.image choice).card < (Finset.univ : Finset (Fin 4)).card := by
    rw [Finset.card_image_of_injective _ hinj]
    decide
  obtain ⟨last, _, hlast⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hrest (i : Fin 3) : choice i ≠ last := by
    intro he
    exact hlast (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he⟩)
  let reorder := Fin.snoc (α := fun _ => Fin 4) choice last
  have hreorder : Function.Injective reorder := by
    intro i j he
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · rfl
    · change Fin.snoc (α := fun _ => Fin 4) choice last (Fin.last 3) =
        Fin.snoc (α := fun _ => Fin 4) choice last (Fin.castSucc _) at he
      rw [Fin.snoc_last, Fin.snoc_castSucc] at he
      exact (hrest _ he.symm).elim
    · change Fin.snoc (α := fun _ => Fin 4) choice last (Fin.castSucc _) =
        Fin.snoc (α := fun _ => Fin 4) choice last (Fin.last 3) at he
      rw [Fin.snoc_castSucc, Fin.snoc_last] at he
      exact (hrest _ he).elim
    · exact congrArg Fin.castSucc (hinj (by simpa [reorder] using he))
  let e := Equiv.ofBijective reorder ((Fintype.bijective_iff_injective_and_card reorder).mpr
    ⟨hreorder, rfl⟩)
  have hc (p : Point) (hp : BoardFace n p) :
      ∃! j, covers (shape (e j)) (turn (e j)) (shift (e j)) p := by
    obtain ⟨j, hj, hu⟩ := hcover p hp
    refine ⟨e.symm j, ?_, fun k hk => ?_⟩
    · simpa only [Equiv.apply_symm_apply] using hj
    · apply e.injective
      simpa only [Equiv.apply_symm_apply] using hu (e k) hk
  let t : CornerIndexedTiling n :=
    ⟨shape ∘ e, turn ∘ e, shift ∘ e, fun j => hshape (e j), fun j i => hin (e j) i,
      hc, hchoice 0, hchoice 1, hchoice 2⟩
  exact ⟨e, t, rfl, rfl, rfl⟩

/-- A shape-set tiling can be indexed by its cardinality. -/
theorem shape_set_indexed {n count : ℕ} {shapes : Finset Shape}
    (hcard : shapes.card = count) (htile : tiles n shapes) :
    ∃ (shape : Fin count → Shape) (turn : Fin count → Fin 6) (shift : Fin count → Point),
      Finset.univ.image shape = shapes ∧
      (∀ j i, inBoard n (place (turn j) (shift j) (corners (shape j) i))) ∧
      ∀ p, BoardFace n p → ∃! j, covers (shape j) (turn j) (shift j) p := by
  classical
  obtain ⟨turn, shift, hin, hcover⟩ := htile
  let label : Fin count ≃ shapes :=
    (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  let shape (j : Fin count) := (label j).val
  refine ⟨shape, turn ∘ label, shift ∘ label, ?_, fun j i => hin (label j) i, ?_⟩
  · ext s
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j, _, rfl⟩
      exact (label j).property
    · intro hs
      exact ⟨label.symm ⟨s, hs⟩, Finset.mem_univ _, by simp [shape]⟩
  · intro p hp
    obtain ⟨s, hs, hu⟩ := hcover p hp
    refine ⟨label.symm s, ?_, fun j hj => label.injective ?_⟩
    · simpa only [shape, Function.comp_apply, Equiv.apply_symm_apply] using hs
    · simpa only [Equiv.apply_symm_apply] using hu (label j) hj

/-- The statement's short-base shape-set tilings admit a corner indexing. -/
theorem short_shape_set_corner_indexed {n : ℕ} {shapes : Finset Shape}
    (hcard : shapes.card = 4)
    (hshape : ∀ s ∈ shapes, 0 < s.2 ∧ s.2 < s.1 ∧ s.1 < n)
    (htile : tiles n shapes) :
    ∃ t : CornerIndexedTiling n, Finset.univ.image t.shape = shapes := by
  classical
  obtain ⟨shape, turn, shift, himage, hin, hon⟩ := shape_set_indexed hcard htile
  have hbound (j : Fin 4) : 0 < (shape j).2 ∧ (shape j).2 < (shape j).1 ∧ (shape j).1 < n := by
    apply hshape
    rw [← himage]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨e, t, ht, _, _⟩ := corner_reindex hbound hin hon
  refine ⟨t, ?_⟩
  rw [ht, ← himage]
  ext s
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨j, hj⟩ => ⟨e j, hj⟩, fun ⟨j, hj⟩ => ⟨e.symm j, by simpa using hj⟩⟩

namespace CornerIndexedTiling

def bottom {n : ℕ} (t : CornerIndexedTiling n) : Prop :=
  ∃ x, covers (t.shape 3) (t.turn 3) (t.shift 3) (upFace x 0)

def left {n : ℕ} (t : CornerIndexedTiling n) : Prop :=
  ∃ y, covers (t.shape 3) (t.turn 3) (t.shift 3) (upFace 0 y)

def diagonal {n : ℕ} (t : CornerIndexedTiling n) : Prop :=
  ∃ x y : ℤ, x + y = (n : ℤ) - 1 ∧
    covers (t.shape 3) (t.turn 3) (t.shift 3) (upFace x y)

private def cornerPermutation : Fin 4 ≃ Fin 4 :=
  (Equiv.swap 0 1).trans (Equiv.swap 1 2)

private theorem rotate_upFace (n x y : ℤ) :
    rotateBoard (3 * n) (upFace x y) = upFace (n - x - y - 1) x := by
  simpa [upFace] using rotateBoard_face_indices n x y 0

def rotate {n : ℕ} (t : CornerIndexedTiling n) : CornerIndexedTiling n := by
  let e := cornerPermutation
  have inside (j i) : inBoard n (place (t.turn (e j)) (t.shift (e j)) (corners (t.shape (e j)) i)) :=
    t.inside _ _
  have uniqueCover (p : Point) (hp : BoardFace n p) :
      ∃! j, covers (t.shape (e j)) (t.turn (e j)) (t.shift (e j)) p := by
    obtain ⟨j, hj, hu⟩ := t.uniqueCover p hp
    refine ⟨e.symm j, ?_, fun k hk => ?_⟩
    · simpa only [Equiv.apply_symm_apply] using hj
    · apply e.injective
      simpa only [Equiv.apply_symm_apply] using hu (e k) hk
  have hrot := rotate_indexed_tiling inside uniqueCover
  have e₀ : e 0 = 2 := by decide
  have e₁ : e 1 = 0 := by decide
  have e₂ : e 2 = 1 := by decide
  refine ⟨t.shape ∘ e, fun j => t.turn (e j) + 2, fun j => rotateBoard n (t.shift (e j)),
    fun j => t.shortShape (e j), hrot.1, hrot.2, ?_, ?_, ?_⟩
  · have h := (board_rotation_preserves_coverage (n : ℤ)
      (t.shape 2) (t.turn 2) (t.shift 2) (upFace 0 ((n : ℤ) - 1))).mpr t.top
    rw [rotate_upFace, show (n : ℤ) - 0 - ((n : ℤ) - 1) - 1 = 0 by omega] at h
    simpa only [Function.comp_apply, e₀] using h
  · have h := (board_rotation_preserves_coverage (n : ℤ)
      (t.shape 0) (t.turn 0) (t.shift 0) (upFace 0 0)).mpr t.origin
    rw [rotate_upFace, sub_zero, sub_zero] at h
    simpa only [Function.comp_apply, e₁] using h
  · have h := (board_rotation_preserves_coverage (n : ℤ)
      (t.shape 1) (t.turn 1) (t.shift 1) (upFace ((n : ℤ) - 1) 0)).mpr t.right
    rw [rotate_upFace, show (n : ℤ) - ((n : ℤ) - 1) - 0 - 1 = 0 by omega] at h
    simpa only [Function.comp_apply, e₂] using h

/-- Rotation adds two turns and cyclically reindexes the three corner tiles. -/
theorem rotated_corner_turns {n : ℕ} (t : CornerIndexedTiling n) :
    t.rotate.turn 0 = t.turn 2 + 2 ∧
    t.rotate.turn 1 = t.turn 0 + 2 ∧
    t.rotate.turn 2 = t.turn 1 + 2 := by
  have e₀ : cornerPermutation 0 = 2 := by decide
  have e₁ : cornerPermutation 1 = 0 := by decide
  have e₂ : cornerPermutation 2 = 1 := by decide
  simp [rotate, e₀, e₁, e₂]

theorem rotated_corner_shapes {n : ℕ} (t : CornerIndexedTiling n) :
    t.rotate.shape 0 = t.shape 2 ∧ t.rotate.shape 1 = t.shape 0 ∧
    t.rotate.shape 2 = t.shape 1 := by
  have e₀ : cornerPermutation 0 = 2 := by decide
  have e₁ : cornerPermutation 1 = 0 := by decide
  have e₂ : cornerPermutation 2 = 1 := by decide
  simp [rotate, e₀, e₁, e₂]

theorem rotate_fourth_data {n : ℕ} (t : CornerIndexedTiling n) :
    t.rotate.shape 3 = t.shape 3 ∧
    t.rotate.turn 3 = t.turn 3 + 2 ∧
    t.rotate.shift 3 = rotateBoard n (t.shift 3) := by
  have e₃ : cornerPermutation 3 = 3 := by decide
  simp [rotate, e₃]

private theorem rotated_fourth {n : ℕ} (t : CornerIndexedTiling n) (x y : ℤ) :
    covers (t.rotate.shape 3) (t.rotate.turn 3) (t.rotate.shift 3)
      (upFace ((n : ℤ) - x - y - 1) x) ↔
    covers (t.shape 3) (t.turn 3) (t.shift 3) (upFace x y) := by
  have e₃ : cornerPermutation 3 = 3 := by decide
  simpa only [rotate, Function.comp_apply, e₃, rotate_upFace] using
    board_rotation_preserves_coverage (n : ℤ) (t.shape 3) (t.turn 3) (t.shift 3) (upFace x y)

private theorem left_to_bottom {n : ℕ} {t : CornerIndexedTiling n} (h : t.left) :
    t.rotate.bottom := by
  obtain ⟨y, hy⟩ := h
  exact ⟨(n : ℤ) - 0 - y - 1, (t.rotated_fourth 0 y).mpr hy⟩

private theorem bottom_to_diagonal {n : ℕ} {t : CornerIndexedTiling n} (h : t.bottom) :
    t.rotate.diagonal := by
  obtain ⟨x, hx⟩ := h
  exact ⟨(n : ℤ) - x - 0 - 1, x, by omega, (t.rotated_fourth x 0).mpr hx⟩

private theorem diagonal_to_left {n : ℕ} {t : CornerIndexedTiling n} (h : t.diagonal) :
    t.rotate.left := by
  obtain ⟨x, y, he, hc⟩ := h
  exact ⟨x, by simpa only [show (n : ℤ) - x - y - 1 = 0 by omega] using
    (t.rotated_fourth x y).mpr hc⟩

private theorem no_bottom_left {n : ℕ} (t : CornerIndexedTiling n) : ¬ (t.bottom ∧ t.left) := by
  have h₀ := t.origin
  have h₁ := t.right
  have h₂ := t.top
  simp only [upFace, mul_zero, zero_add] at h₀ h₁ h₂
  exact indexed_no_two_origin_sides t.shortShape t.inside t.uniqueCover h₀ h₁ h₂

/-- When the three corner tiles are distinct, the fourth can meet at
most one of the three sides. -/
theorem fourth_meets_at_most_one_side {n : ℕ} (t : CornerIndexedTiling n) :
    ¬ (t.bottom ∧ t.left) ∧ ¬ (t.left ∧ t.diagonal) ∧ ¬ (t.diagonal ∧ t.bottom) := by
  refine ⟨t.no_bottom_left, ?_, ?_⟩
  · rintro ⟨hl, hd⟩
    exact t.rotate.no_bottom_left ⟨left_to_bottom hl, diagonal_to_left hd⟩
  · rintro ⟨hd, hb⟩
    exact t.rotate.rotate.no_bottom_left
      ⟨left_to_bottom (diagonal_to_left hd), diagonal_to_left (bottom_to_diagonal hb)⟩

theorem rotate_bottom_iff_left {n : ℕ} (t : CornerIndexedTiling n) :
    t.rotate.bottom ↔ t.left := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨(n : ℤ) - x - 1, (t.rotated_fourth 0 _).mp ?_⟩
    simpa only [show (n : ℤ) - 0 - ((n : ℤ) - x - 1) - 1 = x by omega] using hx
  · exact left_to_bottom

theorem rotate_left_iff_diagonal {n : ℕ} (t : CornerIndexedTiling n) :
    t.rotate.left ↔ t.diagonal := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, (n : ℤ) - x - 1, by omega, (t.rotated_fourth x _).mp ?_⟩
    simpa only [show (n : ℤ) - x - ((n : ℤ) - x - 1) - 1 = 0 by omega] using hx
  · exact diagonal_to_left

/-- If the fourth tile has no upward face on the bottom side, the
incident corner pieces account for the entire side length. -/
theorem bottom_length_of_no_fourth {n : ℕ} (t : CornerIndexedTiling n) (hfourth : ¬ t.bottom) :
    (if t.turn 0 = 0 then (t.shape 0).1 else (t.shape 0).2) +
      (if t.turn 1 = 0 then (t.shape 1).1 else (t.shape 1).2) = n := by
  let left := if t.turn 0 = 0 then (t.shape 0).1 else (t.shape 0).2
  let right := if t.turn 1 = 0 then (t.shape 1).1 else (t.shape 1).2
  have hl : left < n := by
    dsimp [left]
    split <;> have := t.shortShape 0 <;> omega
  have hr : 0 < right ∧ right ≤ n := by
    dsimp [right]
    split <;> have := t.shortShape 1 <;> omega
  apply ThreeCornerCover.prefix_suffix_fill hl hr.1 hr.2
  intro x hx hxn
  have hp : BoardFace n (3 * x + 1, 1) :=
    boardFace_iff_index.mpr ⟨0, x, 0, hx, by omega, by simp; omega, by simp⟩
  have hc := t.uniqueCover _ hp
  simp [ExistsUnique, Fin.exists_fin_succ, Fin.forall_fin_succ] at hc
  have hleft := ThreeCornerCover.origin_bottom_exact (t.shortShape 0).1 (t.shortShape 0).2.1
    _ _ (t.inside 0) (by simpa [upFace] using t.origin) x hx
  have hright := ThreeCornerCover.right_bottom_exact (t.shortShape 1).1 (t.shortShape 1).2.1
    _ _ (t.inside 1) (by simpa [upFace] using t.right) x hxn
  have htop := (corner_tile_avoids_opposite_side (t.shortShape 2).1 (t.shortShape 2).2.1
    (t.shortShape 2).2.2 _ _ (t.inside 2) x 0).2.2 (by simpa [upFace] using t.top)
  have hnone : ¬ covers (t.shape 3) (t.turn 3) (t.shift 3) (3 * x + 1, 1) := by
    intro h
    exact hfourth ⟨x, by simpa [upFace] using h⟩
  simp only [mul_zero, zero_add] at htop
  change _ ↔ x < left at hleft
  change _ ↔ (n : ℤ) - right ≤ x at hright
  tauto

/-- If the fourth tile meets no side, the three pairs of corner
pieces account for all three side lengths. -/
theorem side_lengths_of_interior_fourth {n : ℕ} (t : CornerIndexedTiling n)
    (hb : ¬ t.bottom) (hl : ¬ t.left) (hd : ¬ t.diagonal) :
    ((if t.turn 0 = 0 then (t.shape 0).1 else (t.shape 0).2) +
      (if t.turn 1 = 0 then (t.shape 1).1 else (t.shape 1).2) = n) ∧
    ((if t.turn 2 + 2 = 0 then (t.shape 2).1 else (t.shape 2).2) +
      (if t.turn 0 + 2 = 0 then (t.shape 0).1 else (t.shape 0).2) = n) ∧
    ((if t.turn 1 + 2 + 2 = 0 then (t.shape 1).1 else (t.shape 1).2) +
      (if t.turn 2 + 2 + 2 = 0 then (t.shape 2).1 else (t.shape 2).2) = n) := by
  have e₀ : cornerPermutation 0 = 2 := by decide
  have e₁ : cornerPermutation 1 = 0 := by decide
  have e₂ : cornerPermutation 2 = 1 := by decide
  have hleft : ¬ t.rotate.bottom := fun h => hl ((t.rotate_bottom_iff_left).mp h)
  have hdiag : ¬ t.rotate.rotate.bottom :=
    fun h => hd ((t.rotate_left_iff_diagonal).mp ((t.rotate.rotate_bottom_iff_left).mp h))
  refine ⟨t.bottom_length_of_no_fourth hb, ?_, ?_⟩
  · simpa only [rotate, Function.comp_apply, e₀, e₁] using t.rotate.bottom_length_of_no_fourth hleft
  · simpa only [rotate, Function.comp_apply, e₀, e₁, e₂] using
      t.rotate.rotate.bottom_length_of_no_fourth hdiag

end CornerIndexedTiling
end A389392
