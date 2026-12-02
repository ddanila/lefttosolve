namespace OMA.S_oeis_a383586

def eightGapCovered (n : ℕ) : Bool :=
  eightTarget0.getLsbD n || eightTarget1.getLsbD n || (n == 22843) ||
    (List.range' 2 56).any (fun k => decide (n % k = 0 ∧ 2876 < n / k))

theorem eightGapCovered_sound
    (first : ∀ n : ℕ, eightTarget0.getLsbD n = true → ¬ diameterAtMost n 8)
    (second : ∀ n : ℕ, eightTarget1.getLsbD n = true → ¬ diameterAtMost n 8)
    (n : ℕ) (base : ¬ ∃ k q : ℕ, 2 ≤ k ∧ 2876 < q ∧ k * q = n)
    (checked : eightGapCovered n = true) : ¬ diameterAtMost n 8 := by
  simp only [eightGapCovered, Bool.or_eq_true, beq_iff_eq] at checked
  rcases checked with ((hit | hit) | rfl) | scaled
  · exact first n hit
  · exact second n hit
  · exact depthEightObstruction22843
  · obtain ⟨k, member, test⟩ := List.any_eq_true.mp scaled
    obtain ⟨divisible, large⟩ := of_decide_eq_true test
    have exactTotal := Nat.mod_add_div n k
    rw [divisible, Nat.zero_add] at exactTotal
    exact (base ⟨k, n / k, (List.mem_range'_1.mp member).1, large, exactTotal⟩).elim

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightGapCoverageSample : (List.range' 22688 256).all eightGapCovered = true := by
  decide +kernel

end OMA.S_oeis_a383586
