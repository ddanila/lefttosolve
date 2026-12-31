import OMAReductions.R_oeis_a236568_c2_R1

/-!
This is review evidence for oeis-a236568-c2.R1.H1.
The negation concerns just the indicated hypothesis.
-/

theorem OMA.disproof : ¬ (OMA.R_oeis_a236568_c2_R1.H1) := by
  intro hi
  apply hi
  refine (Set.finite_singleton (2 : ℕ)).subset ?_
  rintro p ⟨hp, he⟩
  have hprime : p.Prime := hp.1
  change p = 2
  exact hprime.even_iff.mp (Nat.even_iff.mpr he)

#print axioms OMA.disproof
