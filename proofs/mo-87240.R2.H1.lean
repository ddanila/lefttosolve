import OMAReductions.R_mo_87240_R2
import Mathlib

/-!
MO 87240. Formalization of the covering word idea credited to @CBaquero
in desk note #613036. Specify the partial products by enumerating the
unit group, then use successive quotients as letters.
-/

open Finset

theorem OMA.solution : OMA.R_mo_87240_R2.H1 := by
  intro m inst
  let G := (ZMod m)ˣ
  let e := Fintype.equivFin G
  let p (i : ℕ) : G := if h : i < Fintype.card G then e.symm ⟨i,h⟩ else 1
  let w : ℕ → G
    | 0 => p 0
    | j+1 => (p j)⁻¹ * p (j+1)
  have telescope (j : ℕ) : ∏ i ∈ range (j+1), w i = p j := by
    induction j with
    | zero => simp [w]
    | succ j ih => rw [prod_range_succ,ih]; exact mul_inv_cancel_left (p j) (p (j+1))
  refine ⟨w,?_⟩
  intro u
  refine ⟨(e u).val+1,Nat.succ_pos _,(e u).isLt,?_⟩
  rw [telescope]
  simp [p,(e u).isLt]
