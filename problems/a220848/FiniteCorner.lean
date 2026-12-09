import OMAReductions.R_oeis_a220848_R1_H1_R1

/- The finite certificate is from the landed reduction by @MBimrose. -/
open OMA.S_oeis_a220848

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 4000000 in
/-- Kernel check of the parent step on the whole box `m ∈ {12,18,20,24}`, `n ≤ 624`. -/
private lemma corner_decide :
    ∀ m ∈ ({12, 18, 20, 24} : Finset ℕ), ∀ n ∈ Finset.Icc 1 624,
    (0 < m ∧ m < n ∧ ¬ n.Prime ∧ n.divisors.card < m.divisors.card ∧
      6 ≤ m.divisors.card ∧ m ^ m.divisors.card < n ^ n.divisors.card ∧
      n ^ n.divisors.card < (m + 1) ^ m.divisors.card ∧ Even n.divisors.card) →
    ((Even m ∧ Even n) ∨ (Odd m ∧ Even n ∧ Odd m.divisors.card) ∨
      (Odd m ∧ Odd n ∧ Even m.divisors.card)) → a m ≠ a n := by
  decide

theorem OMA.solution : OMA.R_oeis_a220848_R1_H1_R1.H1 := by
  intro m n hm hH hR hn
  have hlt : m < n := hH.2.1
  have hn1 : 1 ≤ n := by omega
  have hmem : n ∈ Finset.Icc 1 624 := Finset.mem_Icc.mpr ⟨hn1, hn⟩
  rcases hm with rfl | rfl | rfl | rfl
  · exact corner_decide 12 (by decide) n hmem hH hR
  · exact corner_decide 18 (by decide) n hmem hH hR
  · exact corner_decide 20 (by decide) n hmem hH hR
  · exact corner_decide 24 (by decide) n hmem hH hR
