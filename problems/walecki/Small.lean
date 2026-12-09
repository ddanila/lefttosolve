import OMAStatements.S_wp_walescki_s_theorem_for_hypergraphs

namespace OMA.WaleckiSmall
open OMA.S_wp_walescki_s_theorem_for_hypergraphs

private def cycles7 : Fin 5 → Fin 7 → Fin 7 :=
  ![![0, 1, 2, 3, 4, 5, 6],
  ![0, 1, 3, 4, 6, 2, 5],
  ![0, 2, 3, 5, 1, 4, 6],
  ![0, 4, 1, 2, 6, 3, 5],
  ![0, 3, 6, 1, 5, 2, 4]]

private noncomputable def perms7 (c : Fin 5) : Equiv.Perm (Fin 7) :=
  Equiv.ofBijective (cycles7 c) (by
    have h : ∀ j : Fin 5, Function.Bijective (cycles7 j) := by decide
    exact h c)

theorem triples7 :
    ∃ (m : ℕ) (σ : Fin m → Equiv.Perm (Fin 7)),
      ∀ s : Finset (Fin 7), s.card = 3 → ∃! c : Fin m, s ∈ tightCycleEdges 3 (σ c) := by
  refine ⟨5, perms7, ?_⟩
  have coverage : ∀ s : Finset (Fin 7), s.card = 3 →
      ∃ c : Fin 5, s ∈ tightCycleEdges 3 (perms7 c) ∧
        ∀ j : Fin 5, s ∈ tightCycleEdges 3 (perms7 j) → j = c := by decide +kernel
  exact coverage


private def cycles8 : Fin 7 → Fin 8 → Fin 8 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7],
  ![0, 1, 3, 4, 6, 2, 7, 5],
  ![0, 2, 3, 5, 1, 6, 7, 4],
  ![0, 2, 5, 4, 1, 6, 3, 7],
  ![0, 1, 4, 2, 7, 3, 5, 6],
  ![0, 3, 6, 2, 1, 7, 4, 5],
  ![0, 4, 3, 7, 1, 5, 2, 6]]

private noncomputable def perms8 (c : Fin 7) : Equiv.Perm (Fin 8) :=
  Equiv.ofBijective (cycles8 c) (by
    have h : ∀ j : Fin 7, Function.Bijective (cycles8 j) := by decide
    exact h c)

theorem triples8 :
    ∃ (m : ℕ) (σ : Fin m → Equiv.Perm (Fin 8)),
      ∀ s : Finset (Fin 8), s.card = 3 → ∃! c : Fin m, s ∈ tightCycleEdges 3 (σ c) := by
  refine ⟨7, perms8, ?_⟩
  have coverage : ∀ s : Finset (Fin 8), s.card = 3 →
      ∃ c : Fin 7, s ∈ tightCycleEdges 3 (perms8 c) ∧
        ∀ j : Fin 7, s ∈ tightCycleEdges 3 (perms8 j) → j = c := by decide +kernel
  exact coverage

end OMA.WaleckiSmall
