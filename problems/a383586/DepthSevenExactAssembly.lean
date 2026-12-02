namespace OMA.S_oeis_a383586

theorem lastDiameter_seven_of_remaining
    (remaining : boundaryRowsCovered 1180 7 30 30) :
    hasDiameter 1180 7 ∧ ∀ n : ℕ, 1180 < n → ¬ hasDiameter n 7 := by
  have middleAndHigh : boundaryRowsCovered 1180 7 21 295 := by
    intro a b lo hi row index
    by_cases first : a = 21
    · subst a
      exact depthSevenBoundaryMinimum21 21 b (by decide) (by decide) row index
    by_cases second : a = 22
    · subst a
      exact depthSevenBoundaryMinimum22 22 b (by decide) (by decide) row index
    by_cases minimum23 : a = 23
    · subst a
      exact depthSevenBoundaryMinimum23 23 b (by decide) (by decide) row index
    by_cases minimum24 : a = 24
    · subst a
      exact depthSevenBoundaryMinimum24 24 b (by decide) (by decide) row index
    by_cases minimum25 : a = 25
    · subst a
      exact depthSevenBoundaryMinimum25 25 b (by decide) (by decide) row index
    by_cases minimum26 : a = 26
    · subst a
      exact depthSevenBoundaryMinimum26 26 b (by decide) (by decide) row index
    by_cases minimum27 : a = 27
    · subst a
      exact depthSevenBoundaryMinimum27 27 b (by decide) (by decide) row index
    by_cases minimum28 : a = 28
    · subst a
      exact depthSevenBoundaryMinimum28 28 b (by decide) (by decide) row index
    by_cases minimum29 : a = 29
    · subst a
      exact depthSevenBoundaryMinimum29 29 b (by decide) (by decide) row index
    by_cases middle : a ≤ 30
    · exact remaining a b (by omega) middle row index
    · exact depthSevenBoundaryHigh a b (by omega) hi row index
  refine ⟨exactBoundary 1180 6 (depthSevenUpper_of_remaining middleAndHigh) depthSevenLower, ?_⟩
  intro n lo exactSeven
  exact depthSevenAfter n lo exactSeven.1

theorem lastDiameter_seven :
    hasDiameter 1180 7 ∧ ∀ n : ℕ, 1180 < n → ¬ hasDiameter n 7 :=
  lastDiameter_seven_of_remaining depthSevenBoundaryMinimum30

#print axioms lastDiameter_seven

end OMA.S_oeis_a383586
