namespace OMA.S_oeis_a383586

theorem lastDiameter_seven_of_remaining
    (remaining : boundaryRowsCovered 1180 7 21 295) :
    hasDiameter 1180 7 ∧ ∀ n : ℕ, 1180 < n → ¬ hasDiameter n 7 := by
  refine ⟨exactBoundary 1180 6 (depthSevenUpper_of_remaining remaining) depthSevenLower, ?_⟩
  intro n lo exactSeven
  exact depthSevenAfter n lo exactSeven.1

#print axioms lastDiameter_seven_of_remaining

end OMA.S_oeis_a383586
