namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
theorem eightTarget0_bounds (n : ℕ) (member : eightTarget0.getLsbD n = true) :
    22691 ≤ n ∧ n ≤ 165317 := by
  have mask : eightTarget0 = intervalMask 165319 22691 165317 &&& eightTarget0 := by decide +kernel
  rw [mask, BitVec.getLsbD_and, Bool.and_eq_true] at member
  obtain ⟨_, _, lo, hi⟩ := (intervalMask_bit _ _ _ _).mp member.1
  exact ⟨lo, hi⟩

set_option maxHeartbeats 0 in
theorem eightTarget1_bounds (n : ℕ) (member : eightTarget1.getLsbD n = true) :
    22717 ≤ n ∧ n ≤ 156041 := by
  have mask : eightTarget1 = intervalMask 165319 22717 156041 &&& eightTarget1 := by decide +kernel
  rw [mask, BitVec.getLsbD_and, Bool.and_eq_true] at member
  obtain ⟨_, _, lo, hi⟩ := (intervalMask_bit _ _ _ _).mp member.1
  exact ⟨lo, hi⟩

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

theorem depthEightFinite_of_families
    (published : ∀ n : ℕ, 2876 < n → n < 22688 →
      (¬ ∃ k q : ℕ, 2 ≤ k ∧ 2876 < q ∧ k * q = n) → ¬ diameterAtMost n 8)
    (first : ∀ n : ℕ, 22691 ≤ n → n ≤ 165317 →
      eightTarget0.getLsbD n = true → ¬ diameterAtMost n 8)
    (second : ∀ n : ℕ, 22717 ≤ n → n ≤ 156041 →
      eightTarget1.getLsbD n = true → ¬ diameterAtMost n 8)
    (n : ℕ) (lo : 2876 < n) (hi : n ≤ 165318) :
    ¬ diameterAtMost n 8 := by
  apply depthEightFinite_of_base _ n lo hi
  intro total above below base
  by_cases small : total < 22688
  · exact published total above small base
  · apply depthEightGap_of_families _ _ total (by omega) below base
    · intro t member
      exact first t (eightTarget0_bounds t member).1 (eightTarget0_bounds t member).2 member
    · intro t member
      exact second t (eightTarget1_bounds t member).1 (eightTarget1_bounds t member).2 member

#print axioms depthEightFinite_of_families

end OMA.S_oeis_a383586
