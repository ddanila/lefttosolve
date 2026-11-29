import OMAStatements.S_oeis_a389392
import Mathlib.Tactic

open OMA.S_oeis_a389392

namespace A389392

private def scale (p : Point) : Point := (3 * p.1, 3 * p.2)

/-- Move a scaled face centroid into a placement's local coordinates. -/
def localPoint (turn : Fin 6) (shift p : Point) : Point :=
  (rotate^[6 - turn.val]) (p.1 - 3 * shift.1, p.2 - 3 * shift.2)

private theorem leftOf_local (turn : Fin 6) (shift a b p : Point) :
    leftOf (scale (place turn shift a)) (scale (place turn shift b)) p ↔
      leftOf (scale a) (scale b) (localPoint turn shift p) := by
  fin_cases turn <;>
    norm_num [leftOf, scale, place, localPoint, rotate, Function.iterate_succ_apply'] <;>
    (constructor <;> intro h <;> nlinarith only [h])

private theorem cover_in_local {b s : ℕ} (hs : 0 < s) (hb : s < b) (p : Point) :
    covers (b, s) 0 (0, 0) p ↔
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 3 * (s : ℤ) ∧ p.1 + p.2 ≤ 3 * (b : ℤ) := by
  rw [covers, Fin.forall_fin_succ]
  simp [Fin.forall_fin_succ, corners, place, leftOf]
  have hs' : (0 : ℤ) < s := by exact_mod_cast hs
  have hb' : (s : ℤ) < b := by exact_mod_cast hb
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Every placed trapezoid is specified by four linear bounds in its
local triangular-lattice coordinates. -/
theorem covers_iff_local_bounds {b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift p : Point) :
    covers (b, s) turn shift p ↔
      let q := localPoint turn shift p
      0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 3 * (s : ℤ) ∧ q.1 + q.2 ≤ 3 * (b : ℤ) := by
  rw [← cover_in_local hs hb (localPoint turn shift p)]
  unfold covers
  apply forall_congr'
  intro i
  simpa only [scale, place, Fin.val_zero, Function.iterate_zero_apply, add_zero] using
    leftOf_local turn shift (corners (b, s) i) (corners (b, s) (i + 1)) p

/-- Intersection of coordinate and diagonal intervals has an integer
point exactly when the coordinate ranges and attainable sums overlap. -/
theorem integer_region_nonempty (lx ux ly uy lsum usum : ℤ) :
    (∃ x y : ℤ, lx ≤ x ∧ x ≤ ux ∧ ly ≤ y ∧ y ≤ uy ∧
      lsum ≤ x + y ∧ x + y ≤ usum) ↔
    lx ≤ ux ∧ ly ≤ uy ∧ max lsum (lx + ly) ≤ min usum (ux + uy) := by
  constructor
  · rintro ⟨x, y, hx₁, hx₂, hy₁, hy₂, hs₁, hs₂⟩
    omega
  · rintro ⟨hx, hy, hsum⟩
    let total := max lsum (lx + ly)
    let x := max lx (total - uy)
    refine ⟨x, total - x, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      dsimp [x, total] <;> omega

/-- For each face orientation, its integer indices range over a triangle. -/
theorem boardFace_iff_index {n : ℕ} {p : Point} :
    BoardFace n p ↔
      ∃ (d : Fin 2) (x y : ℤ), 0 ≤ x ∧ 0 ≤ y ∧
        x + y ≤ (n : ℤ) - d.val - 1 ∧
        p = (3 * x + d.val + 1, 3 * y + d.val + 1) := by
  constructor
  · rintro ⟨x, y, d, rfl, hx, hy, hsum⟩
    refine ⟨d, x, y, by positivity, by positivity, ?_, rfl⟩
    fin_cases d <;> norm_num at hsum ⊢ <;> omega
  · rintro ⟨d, x, y, hx, hy, hsum, rfl⟩
    refine ⟨x.toNat, y.toNat, d, ?_, ?_⟩
    · simp [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy]
    · unfold inBoard
      fin_cases d <;> norm_num at hsum ⊢ <;> omega

end A389392
