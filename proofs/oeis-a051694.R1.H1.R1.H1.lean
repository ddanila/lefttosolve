import OMAReductions.R_oeis_a051694_R1_H1_R1

/-- Fibonacci index 6 at prime 7. The case split is from @thread3d, PR #293292. -/
theorem OMA.solution : OMA.R_oeis_a051694_R1_H1_R1.H1 := by
  intro p _ _ hp
  subst p
  decide +kernel
