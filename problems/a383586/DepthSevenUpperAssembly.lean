namespace OMA.S_oeis_a383586

theorem depthSevenBoundaryThroughTwenty : boundaryRowsCovered 1180 7 1 20 := by
  intro a b lo hi row index
  interval_cases a
  · exact depthSevenBoundaryFirstOne _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryFirstTwo _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum3 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum4 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum5 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum6 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum7 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum8 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum9 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum10 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum11 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum12 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum13 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum14 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum15 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum16 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum17 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum18 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum19 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum20 _ b (by decide) (by decide) row index

theorem depthSevenUpper_of_remaining
    (remaining : boundaryRowsCovered 1180 7 21 295) : diameterAtMost 1180 7 := by
  rw [diameterAtMost_iff_boundaryRows]
  intro a b row index
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 1180 a b).mp row
  by_cases zero : a = 0
  · subst a
    exact Or.inl ⟨0, rfl⟩
  by_cases covered : a ≤ 20
  · exact depthSevenBoundaryThroughTwenty a b (by omega) covered row index
  · exact remaining a b (by omega) (by omega) row index

end OMA.S_oeis_a383586
