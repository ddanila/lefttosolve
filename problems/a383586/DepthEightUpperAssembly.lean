namespace OMA.S_oeis_a383586

theorem depthEightUpper_of_rows
    (positive : boundaryRowsCovered 2876 8 1 719) : diameterAtMost 2876 8 := by
  rw [diameterAtMost_iff_boundaryRows]
  intro a b row index
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 2876 a b).mp row
  by_cases zero : a = 0
  · subst a
    exact Or.inl ⟨0, rfl⟩
  · exact positive a b (by omega) (by omega) row index

end OMA.S_oeis_a383586
