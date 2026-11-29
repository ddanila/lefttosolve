import OMAStatements.S_oeis_a389392
import Mathlib.Tactic

open OMA.S_oeis_a389392

namespace A389392

private theorem cover_zero {h k l : ℕ} (hk : 0 < k) (hl : 0 < l) (p : Point) :
    covers (k + l, k) 0 (h, 0) p ↔
      3 * (h : ℤ) ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 3 * (k : ℤ) ∧
        p.1 + p.2 ≤ 3 * ((h : ℤ) + k + l) := by
  rw [covers, Fin.forall_fin_succ]
  simp [Fin.forall_fin_succ, corners, place, leftOf]
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have hl' : (0 : ℤ) < l := by exact_mod_cast hl
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

private theorem cover_four {h k : ℕ} (hh : 0 < h) (hk : 0 < k) (p : Point) :
    covers (h + k, h) 4 (0, (h : ℤ) + k) p ↔
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ≤ 3 * (h : ℤ) ∧ p.1 + p.2 ≤ 3 * ((h : ℤ) + k) := by
  rw [covers, Fin.forall_fin_succ]
  simp [Fin.forall_fin_succ, corners, place, rotate, leftOf, Function.iterate_succ_apply']
  have hh' : (0 : ℤ) < h := by exact_mod_cast hh
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

private theorem cover_two {h k l : ℕ} (hh : 0 < h) (hl : 0 < l) (p : Point) :
    covers (l + h, l) 2 ((l : ℤ) + h, k) p ↔
      0 ≤ p.1 ∧ 3 * (k : ℤ) ≤ p.2 ∧
        3 * ((h : ℤ) + k) ≤ p.1 + p.2 ∧
        p.1 + p.2 ≤ 3 * ((h : ℤ) + k + l) := by
  rw [covers, Fin.forall_fin_succ]
  simp [Fin.forall_fin_succ, corners, place, rotate, leftOf, Function.iterate_succ_apply']
  have hh' : (0 : ℤ) < h := by exact_mod_cast hh
  have hl' : (0 : ℤ) < l := by exact_mod_cast hl
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- All vertices of the three placements lie inside the board. -/
theorem three_tiles_inBoard (h k l : ℕ) (i : Fin 4) :
    inBoard (h + k + l) (place 4 (0, (h : ℤ) + k) (corners (h + k, h) i)) ∧
    inBoard (h + k + l) (place 0 (h, 0) (corners (k + l, k) i)) ∧
    inBoard (h + k + l) (place 2 ((l : ℤ) + h, k) (corners (l + h, l) i)) := by
  fin_cases i <;>
    norm_num [inBoard, place, corners, rotate, Function.iterate_succ_apply'] <;> omega

/-- The three placements cover every board face exactly once. -/
theorem three_tiles {h k l : ℕ} (hh : 0 < h) (hk : 0 < k) (hl : 0 < l)
    (p : Point) (hp : BoardFace (h + k + l) p) :
    let A := covers (h + k, h) 4 (0, (h : ℤ) + k) p
    let B := covers (k + l, k) 0 (h, 0) p
    let C := covers (l + h, l) 2 ((l : ℤ) + h, k) p
    (A ∧ ¬ B ∧ ¬ C) ∨ (B ∧ ¬ A ∧ ¬ C) ∨ (C ∧ ¬ A ∧ ¬ B) := by
  dsimp only
  rw [cover_four hh hk, cover_zero hk hl, cover_two hh hl]
  obtain ⟨x, y, d, rfl, hx, hy, hsum⟩ := hp
  fin_cases d <;> norm_num at hx hy hsum ⊢ <;> omega

end A389392
