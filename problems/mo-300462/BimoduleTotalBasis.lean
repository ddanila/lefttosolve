import BimoduleTotalDifferential

namespace MO300462

open TensorProduct DirectSum

universe u

variable (K : Type u) [Field K]

set_option synthInstance.maxHeartbeats 150000

abbrev ResolutionPathIndex (n : ℕ) :=
  Σ p : Bidegree n, BimodulePathIndex (leftResolutionVertex p.val.2) (rightResolutionVertex p.val.1)

noncomputable def totalPathBasis (n : ℕ) :
    Module.Basis (ResolutionPathIndex n) K (resolutionTerm K n) :=
  (Pi.basis fun p : Bidegree n =>
    bimodulePathBasis K (leftResolutionVertex p.val.2) (rightResolutionVertex p.val.1)).map
    (DFinsupp.linearEquivFunOnFintype (R := K)).symm

theorem totalPathBasis_apply (n : ℕ) (p : Bidegree n)
    (a : BimodulePathIndex (leftResolutionVertex p.val.2) (rightResolutionVertex p.val.1)) :
    totalPathBasis K n ⟨p, a⟩ =
      DirectSum.lof (Enveloping K) _ _ p (bimodulePathVector K _ _ a) := by
  apply (DFinsupp.linearEquivFunOnFintype (R := K)).injective
  simp only [totalPathBasis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply, Pi.basis_apply,
    bimodulePathBasis_apply]
  funext q
  change Pi.single p (bimodulePathVector K _ _ a) q =
    DFinsupp.single (β := resolutionCorner K n) p (bimodulePathVector K _ _ a) q
  by_cases h : q = p
  · subst q
    rw [Pi.single_eq_same, DFinsupp.single_eq_same]
  · rw [Pi.single_eq_of_ne h, DFinsupp.single_eq_of_ne h]

end MO300462
