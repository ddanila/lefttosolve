import OMAStatements.S_oeis_a061220

/-!
Comparison with R. M. Wijaya's Theorem 1.1 at tag v1.0.
The external assertion here is its complex character formulation, written
in coordinates. The inequalities concern real parts, since the characters
of a symmetric group are integer-valued. This file checks the equivalence
of formulations. It does not formalize the paper's analytic argument.
-/

namespace LeastCharacter

open OMA.S_oeis_a061220

theorem irreducible_iff {G : Type} [Group G] {d : ℕ}
    (ρ : Representation ℂ G (Fin d → ℂ)) :
    IsIrreducibleRep ρ ↔ ρ.IsIrreducible := by
  constructor
  · rintro ⟨hd, h⟩
    let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have ne : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
      intro he
      exact (bot_ne_top : (⊥ : Submodule ℂ (Fin d → ℂ)) ≠ ⊤)
        (congrArg Subrepresentation.toSubmodule he)
    let _ : Nontrivial (Subrepresentation ρ) := ⟨⊥, ⊤, ne⟩
    refine IsSimpleOrder.of_forall_eq_top ?_
    intro W hn
    rcases h W.toSubmodule (fun g v hv => W.apply_mem_toSubmodule g hv) with he|he
    · exact (hn (Subrepresentation.toSubmodule_injective he)).elim
    · exact Subrepresentation.toSubmodule_injective he
  · intro irr
    let _ : ρ.IsIrreducible := irr
    constructor
    · by_contra hn
      have hd : d = 0 := by omega
      subst d
      apply (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤)
      apply Subrepresentation.toSubmodule_injective
      change (⊥ : Submodule ℂ (Fin 0 → ℂ)) = ⊤
      apply top_unique
      intro x _
      rw [Subsingleton.elim x 0]
      exact Submodule.zero_mem _
    · intro W hw
      let S : Subrepresentation ρ := ⟨W, fun g v hv => hw g v hv⟩
      rcases eq_bot_or_eq_top S with he|he
      · exact Or.inl (congrArg Subrepresentation.toSubmodule he)
      · exact Or.inr (congrArg Subrepresentation.toSubmodule he)

def EveryTransposition : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ i j : Fin n, i ≠ j →
    ∃ (d₀ : ℕ) (ρ₀ : Representation ℂ (Equiv.Perm (Fin n)) (Fin d₀ → ℂ)),
      ρ₀.IsIrreducible ∧
        ∀ (d : ℕ) (ρ : Representation ℂ (Equiv.Perm (Fin n)) (Fin d → ℂ))
          (σ : Equiv.Perm (Fin n)), ρ.IsIrreducible →
          (ρ₀.character (Equiv.swap i j)).re ≤ (ρ.character σ).re

theorem compare :
    EveryTransposition ↔ (type_of% @OMA.S_oeis_a061220.main) := by
  constructor
  · intro h n hn
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := fun e => Nat.zero_ne_one (congrArg Fin.val e)
    obtain ⟨d₀, ρ₀, h₀, low⟩ := h n hn i j hij
    exact ⟨d₀, ρ₀, i, j, (irreducible_iff ρ₀).mpr h₀, hij,
      fun d ρ σ hρ => low d ρ σ ((irreducible_iff ρ).mp hρ)⟩
  · intro h n hn i j hij
    obtain ⟨d₀, ρ₀, a, b, h₀, hab, low⟩ := h n hn
    refine ⟨d₀, ρ₀, (irreducible_iff ρ₀).mp h₀, ?_⟩
    intro d ρ σ hρ
    obtain ⟨g, hg⟩ := isConj_iff.mp (Equiv.Perm.isConj_swap hab hij)
    rw [← hg, ρ₀.char_conj]
    exact low d ρ σ ((irreducible_iff ρ).mpr hρ)

#print axioms irreducible_iff
#print axioms compare

end LeastCharacter
