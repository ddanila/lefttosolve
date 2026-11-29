import OMAStatements.S_oeis_a389392
import Mathlib.Tactic

open OMA.S_oeis_a389392

namespace A389392

/-- Rotate the triangular board through 120 degrees. The argument is
the board side in the same coordinate units as p. -/
def rotateBoard (n : ℤ) (p : Point) : Point :=
  (n - p.1 - p.2, p.1)

theorem rotateBoard_three (n : ℤ) (p : Point) :
    rotateBoard n (rotateBoard n (rotateBoard n p)) = p := by
  apply Prod.ext <;> simp [rotateBoard] <;> ring

theorem board_rotation_preserves_vertices (n : ℕ) (p : Point) :
    inBoard n (rotateBoard n p) ↔ inBoard n p := by
  simp [rotateBoard, inBoard]
  omega

private theorem rotating_placement (n : ℤ) (r : Fin 6) (shift p : Point) :
    place (r + 2) (rotateBoard n shift) p = rotateBoard n (place r shift p) := by
  fin_cases r <;> apply Prod.ext <;>
    norm_num [place, rotateBoard, rotate, Fin.add_def, Function.iterate_succ_apply'] <;>
    ring

private theorem leftOf_rotation (n : ℤ) (a b p : Point) :
    leftOf (rotateBoard n a) (rotateBoard n b) (rotateBoard n p) ↔ leftOf a b p := by
  unfold leftOf rotateBoard
  dsimp only
  constructor <;> intro h <;> nlinarith only [h]

theorem board_rotation_preserves_coverage (n : ℤ) (shape : Shape)
    (r : Fin 6) (shift p : Point) :
    covers shape (r + 2) (rotateBoard n shift) (rotateBoard (3 * n) p) ↔
      covers shape r shift p := by
  have hscale (q : Point) :
      (3 * (rotateBoard n q).1, 3 * (rotateBoard n q).2) =
        rotateBoard (3 * n) (3 * q.1, 3 * q.2) := by
    apply Prod.ext
    · simp [rotateBoard]
      ring
    · rfl
  simp only [covers, rotating_placement, hscale, leftOf_rotation]

/-- Rotation cycles the two face indices and their remaining distance
from the opposite side. The face orientation stays fixed. -/
theorem rotateBoard_face_indices (n x y : ℤ) (d : Fin 2) :
    rotateBoard (3 * n) (3 * x + d.val + 1, 3 * y + d.val + 1) =
      (3 * (n - x - y - d.val - 1) + d.val + 1, 3 * x + d.val + 1) := by
  apply Prod.ext
  · simp [rotateBoard]
    ring
  · rfl

private theorem boardFace_rotate {n : ℕ} {p : Point} (hp : BoardFace n p) :
    BoardFace n (rotateBoard (3 * (n : ℤ)) p) := by
  obtain ⟨x, y, d, rfl, hx, hy, hsum⟩ := hp
  refine ⟨n - x - y - (d.val + 1), x, d, ?_, ?_⟩
  · fin_cases d <;> norm_num [rotateBoard, Prod.mk.injEq] at hsum ⊢ <;> omega
  · fin_cases d <;> norm_num [rotateBoard, inBoard] at hx hy hsum ⊢ <;> omega

theorem board_rotation_preserves_faces (n : ℕ) (p : Point) :
    BoardFace n (rotateBoard (3 * (n : ℤ)) p) ↔ BoardFace n p := by
  constructor
  · intro h
    simpa only [rotateBoard_three] using boardFace_rotate (boardFace_rotate h)
  · exact boardFace_rotate

/-- Rotating all indexed tiles preserves containment and exact-once coverage. -/
theorem rotate_indexed_tiling {n count : ℕ} {shape : Fin count → Shape}
    {turn : Fin count → Fin 6} {shift : Fin count → Point}
    (hin : ∀ j i, inBoard n (place (turn j) (shift j) (corners (shape j) i)))
    (hcover : ∀ p, BoardFace n p → ∃! j, covers (shape j) (turn j) (shift j) p) :
    (∀ j i, inBoard n (place (turn j + 2) (rotateBoard n (shift j)) (corners (shape j) i))) ∧
    ∀ p, BoardFace n p → ∃! j,
      covers (shape j) (turn j + 2) (rotateBoard n (shift j)) p := by
  constructor
  · intro j i
    rw [rotating_placement, board_rotation_preserves_vertices]
    exact hin j i
  · intro p hp
    let q := rotateBoard (3 * (n : ℤ)) (rotateBoard (3 * (n : ℤ)) p)
    have hq : BoardFace n q := boardFace_rotate (boardFace_rotate hp)
    have hrot : rotateBoard (3 * (n : ℤ)) q = p := rotateBoard_three _ _
    rw [← hrot]
    simp only [board_rotation_preserves_coverage]
    exact hcover q hq

end A389392
