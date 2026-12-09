import Certificate

namespace LonelyRunnerSieve

-- Each mask contains the positions with a 1 in one binary digit of their weight.
def weightedCount (bytes left : ℕ) : List ℕ → ℕ
  | [] => 0
  | plane :: rest => countBytes (left &&& plane) bytes + 2 * weightedCount bytes left rest

theorem weightedCount_le_gains (bytes left : ℕ) (bad : ℕ → ℕ) (used : Finset ℕ)
    (hcover : Covers (fun s => maskSet (8 * bytes) (bad s)) (maskSet (8 * bytes) left) used)
    (planes : List ℕ) :
    weightedCount bytes left planes ≤ ∑ s ∈ used, weightedCount bytes (left &&& bad s) planes := by
  induction planes with
  | nil => simp [weightedCount]
  | cons plane rest ih =>
    have hplane : Covers (fun s => maskSet (8 * bytes) (bad s))
        (maskSet (8 * bytes) (left &&& plane)) used := by
      rw [maskSet_and]
      intro t ht
      exact hcover t (Finset.mem_inter.mp ht).1
    have hg (s : ℕ) :
        gain (fun r => maskSet (8 * bytes) (bad r)) (maskSet (8 * bytes) (left &&& plane)) s =
          countBytes (left &&& bad s &&& plane) bytes := by
      rw [countBytes_eq_card, maskSet_and, maskSet_and, maskSet_and]
      simp only [gain]
      apply congrArg Finset.card
      ext t
      simp only [Finset.mem_inter]
      tauto
    have hplaneCount := hplane.card_le_sum_gain
    simp only [← countBytes_eq_card, hg] at hplaneCount
    simp only [weightedCount, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact Nat.add_le_add hplaneCount (Nat.mul_le_mul_left 2 ih)

def checkWeightedBound (bytes : ℕ) (bad cost : ℕ → ℕ) (choices planes : List ℕ)
    (fuel budget left price surcharge : ℕ) : Bool :=
  decide (price * fuel + surcharge * budget < weightedCount bytes left planes) &&
    choices.all fun s => decide
      (weightedCount bytes (left &&& bad s) planes ≤ price + surcharge * cost s)

theorem weightedBound_sound (bytes : ℕ) (bad cost : ℕ → ℕ) (choices planes : List ℕ)
    (fuel budget left price surcharge : ℕ)
    (h : checkWeightedBound bytes bad cost choices planes fuel budget left price surcharge = true) :
    ¬MaskCoverPossible bytes bad cost choices fuel budget left := by
  simp only [checkWeightedBound, Bool.and_eq_true_iff, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hstrict, hmax⟩ := h
  rintro ⟨used, hchoices, hfuel, hbudget, hcover⟩
  apply (not_lt.mpr _) hstrict
  calc
    weightedCount bytes left planes ≤ ∑ s ∈ used, weightedCount bytes (left &&& bad s) planes :=
      weightedCount_le_gains bytes left bad used hcover planes
    _ ≤ ∑ s ∈ used, (price + surcharge * cost s) :=
      Finset.sum_le_sum fun s hs => hmax s (hchoices s hs)
    _ = price * used.card + surcharge * (∑ s ∈ used, cost s) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [Nat.mul_comm]
    _ ≤ price * fuel + surcharge * budget :=
      Nat.add_le_add (Nat.mul_le_mul_left price hfuel) (Nat.mul_le_mul_left surcharge hbudget)

end LonelyRunnerSieve
