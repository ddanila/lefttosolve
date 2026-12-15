import OMAReductions.R_oeis_a194428_R1

open OMA.S_oeis_a194428

-- By step 6 all nine orbits have entered cycles of length 5 or 16.
-- Their common period 80 gives a single pair of witnesses.
theorem OMA.solution : OMA.R_oeis_a194428_R1.H2 := by
  intro n hn h
  refine ⟨6, 86, by decide, ?_⟩
  interval_cases n <;> decide +kernel
