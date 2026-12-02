namespace OMA.S_oeis_a383586

theorem lastDiameter_seven_of_remaining
    (remaining : boundaryRowsCovered 1180 7 21 286) :
    hasDiameter 1180 7 ∧ ∀ n : ℕ, 1180 < n → ¬ hasDiameter n 7 := by
  have middleAndHigh : boundaryRowsCovered 1180 7 21 295 := by
    intro a b lo hi row index
    by_cases middle : a ≤ 286
    · exact remaining a b lo middle row index
    · exact depthSevenBoundaryHigh a b (by omega) hi row index
  refine ⟨exactBoundary 1180 6 (depthSevenUpper_of_remaining middleAndHigh) depthSevenLower, ?_⟩
  intro n lo exactSeven
  exact depthSevenAfter n lo exactSeven.1

#print axioms lastDiameter_seven_of_remaining

end OMA.S_oeis_a383586
