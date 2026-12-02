namespace OMA.S_oeis_a383586

def residualWitnessTotal (w : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  w.1 + w.2.1 + w.2.2.1 + w.2.2.2

def residualWitnessCheck (d : ℕ) (w : ℕ × ℕ × ℕ × ℕ) : Bool :=
  !canEmptyFour d w.1 w.2.1 w.2.2.1 w.2.2.2

theorem residualWitnessBatch_sound (d n : ℕ) (witnesses : List (ℕ × ℕ × ℕ × ℕ))
    (checked : witnesses.all (residualWitnessCheck d) = true)
    (member : n ∈ witnesses.map residualWitnessTotal) : ¬ diameterAtMost n d := by
  obtain ⟨⟨a, b, c, e⟩, included, rfl⟩ := List.mem_map.mp member
  intro upper
  have reached := upper ![a, b, c, e]
    (by simp [residualWitnessTotal, total, Fin.sum_univ_four])
  have accepted := (canEmptyCheckFast_spec d _).mpr reached
  rw [← canEmptyFour_spec] at accepted
  have rejected := List.all_eq_true.mp checked _ included
  simp [residualWitnessCheck, accepted] at rejected

end OMA.S_oeis_a383586
