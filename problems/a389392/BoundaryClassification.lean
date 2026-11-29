import Grid
import Symmetry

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

end CornerIndexedTiling
end A389392
