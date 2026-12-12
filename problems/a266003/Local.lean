import SmoothPoints

/-! SmoothPoints is the unmodified proof file for A266003 R1.H1. -/

namespace A266003

theorem universalMod (m : ℤ) (n : ℕ) (hn : 0 < n) :
    ∃ x y z : ℕ, x < n ∧ y < n ∧ z < n ∧
      (x : ℤ)^4 - (y : ℤ)^3 + (z : ℤ)^2 ≡ m [ZMOD n] := by
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨x,y,z,h⟩ := OMA.R_oeis_a266003_R1.allModuli OMA.solution m n hn
  refine ⟨(x : ZMod n).val,(y : ZMod n).val,(z : ZMod n).val,
    ZMod.val_lt _,ZMod.val_lt _,ZMod.val_lt _,?_⟩
  rw [← ZMod.intCast_eq_intCast_iff] at h ⊢
  simpa using h

#print axioms universalMod

end A266003
