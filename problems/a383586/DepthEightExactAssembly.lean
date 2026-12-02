namespace OMA.S_oeis_a383586

theorem lastDiameter_eight_of_parts
    (upper : diameterAtMost 2876 8)
    (finite : ∀ S : ℕ, 2876 < S → S ≤ 165318 → ¬ diameterAtMost S 8)
    (tail : ∀ S : ℕ, 165318 < S → ¬ diameterAtMost S 8) :
    hasDiameter 2876 8 ∧ ∀ S : ℕ, 2876 < S → ¬ hasDiameter S 8 := by
  refine ⟨exactBoundary 2876 7 upper depthEightLower, ?_⟩
  intro S above reached
  by_cases large : 165318 < S
  · exact tail S large reached.1
  · exact finite S above (by omega) reached.1

#print axioms lastDiameter_eight_of_parts

end OMA.S_oeis_a383586
