import OMAReductions.R_oeis_a219960_R1_H2_R1

open OMA.S_oeis_a219960

/-- The orbit from 101 reaches zero after six steps and stays there.
The seed is isolated by @thread3d in PR #284904. -/
theorem OMA.solution : OMA.R_oeis_a219960_R1_H2_R1.H1 := by
  intro n _ hn
  subst n
  let orbit : List ℕ := [101, 220, 75, 54, 80, 9, 0]
  have closed : ∀ x ∈ orbit, g x ∈ orbit := by
    simp only [orbit, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide +kernel
  refine ⟨220, fun k => ?_⟩
  have mem : g^[k] 101 ∈ orbit := by
    induction k with
    | zero => exact List.mem_cons_self
    | succ k ih => rw [Function.iterate_succ_apply']; exact closed _ ih
  simp only [orbit, List.mem_cons, List.not_mem_nil, or_false] at mem
  omega
