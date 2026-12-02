namespace OMA.S_oeis_a383586

theorem depthEightObstructionOfLow
    (low : ∀ n : ℕ, 2876 < n → n < 22688 →
      (¬ ∃ k q : ℕ, 2 ≤ k ∧ 2876 < q ∧ k * q = n) → ¬ diameterAtMost n 8)
    (n : ℕ) (above : 2876 < n) : ¬ diameterAtMost n 8 := by
  by_cases finite : n ≤ 165318
  · exact depthEightFinite_of_families low depthEightFamily0 depthEightFamily1 n above finite
  · exact depthEightTail n (by omega)

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

theorem depthEightObstructionOfMasks
    (first : ∀ n : ℕ, eightLowTarget0.getLsbD n = true → ¬ diameterAtMost n 8)
    (second : ∀ n : ℕ, eightLowTarget1.getLsbD n = true → ¬ diameterAtMost n 8)
    (third : ∀ n : ℕ, eightLowTarget2.getLsbD n = true → ¬ diameterAtMost n 8)
    (residual : ∀ n : ℕ, n ∈ eightLowResidualTotals → ¬ diameterAtMost n 8)
    (n : ℕ) (above : 2876 < n) :
    ¬ diameterAtMost n 8 :=
  depthEightObstructionOfLow
    (depthEightLow_of_families first second third (eightLowResidual_sound residual)) n above

end OMA.S_oeis_a383586
