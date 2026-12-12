import OMAReductions.R_oeis_a279142_R1

namespace A279142

open OMA.S_oeis_a279142
open private cell137_step cell137_eq_model from OMAReductions.R_oeis_a279142_R1

/-- The axis shift does not extend even to the adjacent row. -/
theorem offAxisShiftFails : cell 137 20 9 1 ≠ cell 137 12 1 1 := by
  simp only [cell137_step 19, cell137_step 18, cell137_step 17,
    cell137_eq_model 17 (by decide), cell137_eq_model 12 (by decide)]
  decide +kernel

end A279142

#print axioms A279142.offAxisShiftFails
