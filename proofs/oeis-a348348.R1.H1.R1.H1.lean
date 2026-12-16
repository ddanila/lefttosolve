import OMAReductions.R_oeis_a348348_R1_H1_R1

/-- The prime pair 3 and 5 for n = 1. The case split is from @thread3d, PR #293292. -/
theorem OMA.solution : OMA.R_oeis_a348348_R1_H1_R1.H1 := by
  intro n _ _ hn
  subst n
  refine ⟨4, ?_⟩
  intro j hj hj₁
  have : j = 1 := by omega
  subst j
  decide +kernel
