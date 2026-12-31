import OMAReductions.R_oeis_a259539_R1

/-!
This is review evidence for oeis-a259539.R1.H2.
The negation concerns just the indicated hypothesis.
-/

theorem OMA.disproof : ¬ (OMA.R_oeis_a259539_R1.H2) := by
  intro hi
  apply hi
  refine (Set.finite_singleton (1 : ℕ)).subset ?_
  rintro m ⟨hm, ho⟩
  have hprime : (m + 1).Prime := hm.2.1
  have he : (m + 1) % 2 = 0 := by omega
  have ht := hprime.even_iff.mp (Nat.even_iff.mpr he)
  change m = 1
  omega

#print axioms OMA.disproof
