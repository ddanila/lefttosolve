import OMAStatements.S_oeis_a299898

namespace A299898

open OMA.S_oeis_a299898

/-- Upper bounds on edges and decreasing predecessors characterize the balls. -/
theorem mem_ball_iff
    (distance : Vertex → ℕ)
    (zero : ∀ v, distance v = 0 ↔ v = (3, 0, 0, 0))
    (step : ∀ u v, v ∈ neighbors u → distance v ≤ distance u + 1)
    (descend : ∀ v, distance v ≠ 0 →
      ∃ u, v ∈ neighbors u ∧ distance v = distance u + 1)
    (n : ℕ) (v : Vertex) : v ∈ ball n ↔ distance v ≤ n := by
  induction n generalizing v with
  | zero =>
    simpa [ball, Nat.le_zero] using (zero v).symm
  | succ n ih =>
    simp only [ball, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (old | ⟨u, hu, hv⟩)
      · exact Nat.le_succ_of_le ((ih v).1 old)
      · exact (step u v hv).trans (Nat.succ_le_succ ((ih u).1 hu))
    · intro bound
      by_cases old : distance v ≤ n
      · exact Or.inl ((ih v).2 old)
      · have positive : distance v ≠ 0 := by omega
        obtain ⟨u, hv, eq⟩ := descend v positive
        exact Or.inr ⟨u, (ih u).2 (by omega), hv⟩

theorem mem_shell_iff
    (distance : Vertex → ℕ)
    (zero : ∀ v, distance v = 0 ↔ v = (3, 0, 0, 0))
    (step : ∀ u v, v ∈ neighbors u → distance v ≤ distance u + 1)
    (descend : ∀ v, distance v ≠ 0 →
      ∃ u, v ∈ neighbors u ∧ distance v = distance u + 1)
    (n : ℕ) (v : Vertex) :
    v ∈ ball (n+1) \ ball n ↔ distance v = n+1 := by
  simp only [Finset.mem_sdiff, mem_ball_iff distance zero step descend]
  omega

#print axioms mem_shell_iff

end A299898
