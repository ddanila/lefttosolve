import OMAReductions.R_Erdos951_erdos_951_R1_H2_R1
import Mathlib

-- Credit: @ddanila
-- This refutes the reduction step, whose premise omits Erdos951Prop.

open Filter

theorem OMA.disproof : ¬ (OMA.R_Erdos951_erdos_951_R1_H2_R1.H2) := by
  intro h
  let a (i : ℕ) : ℝ := ((i + 2 : ℕ) : ℝ)
  have ha : IsBeurlingPrimes a := by
    refine ⟨by norm_num [a], ?_, tendsto_atTop_atTop.2 ?_⟩
    · intro i j hij
      dsimp [a]
      exact_mod_cast (show i + 2 < j + 2 by omega)
    · intro x
      obtain ⟨n, hn⟩ := exists_nat_ge x
      exact ⟨n, fun m hm => hn.trans (by dsimp [a]; exact_mod_cast (show n ≤ m + 2 by omega))⟩
  obtain ⟨M, hM⟩ := eventually_atTop.1 (h a ha)
  let N := max M 4
  have hN : 4 ≤ N := le_max_right _ _
  obtain ⟨f, hf, hinj⟩ := hM N (le_max_left _ _)
  have heligible : ∀ i ∈ Finset.range (N - 1), a i < (N : ℝ) + 1 := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    dsimp [a]
    exact_mod_cast (show i + 2 < N + 1 by omega)
  have hcard : (Finset.range (N - 1)).card ≤ (Nat.primesLE N).card :=
    Finset.card_le_card_of_injOn f (fun i hi => hf i (heligible i hi))
      (fun i hi j hj hij => hinj (heligible i hi) (heligible j hj) hij)
  have hsub : Nat.primesLE N ⊂ Finset.Icc 2 N := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
      exact Finset.mem_Icc.mpr ⟨hprime.two_le, hle⟩
    · intro heq
      have hfour : 4 ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨by decide, hN⟩
      exact (by decide : ¬ Nat.Prime 4) (Nat.mem_primesLE.mp (heq ▸ hfour)).2
  have hlt := Finset.card_lt_card hsub
  simp only [Finset.card_range] at hcard
  rw [Nat.card_Icc] at hlt
  omega
