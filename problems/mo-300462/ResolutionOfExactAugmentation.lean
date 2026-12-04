import Mathlib.CategoryTheory.Abelian.Projective.Resolution

namespace MO300462

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Package a sequence of projectives and an exact augmentation as a projective resolution. -/
noncomputable def resolutionOfExactAugmentation {X : C} (P : ℕ → C)
    (projective : ∀ n, Projective (P n)) (d : ∀ n, P (n + 1) ⟶ P n)
    (w : ∀ n, d (n + 1) ≫ d n = 0)
    (exactAt : ∀ n, (ShortComplex.mk (d (n + 1)) (d n) (w n)).Exact)
    (e : P 0 ⟶ X) [Epi e] (we : d 0 ≫ e = 0)
    (he : (ShortComplex.mk (d 0) e we).Exact) : ProjectiveResolution X where
  complex := ChainComplex.of P d w
  projective := projective
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨e,
    (congrArg (fun f => f ≫ e) (ChainComplex.of_d P d (0 : ℕ))).trans we⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · dsimp
        refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2 ⟨he, ‹Epi e›⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by
            change 𝟙 (P 1) ≫ d 0 = ChainComplex.of.d P d (0 + 1) 0 ≫ 𝟙 (P 0)
            rw [Category.id_comp, Category.comp_id]
            exact (ChainComplex.of_d P d (0 : ℕ)).symm)
          (by
            have hp : (ChainComplex.of P d w).d 1 0 ≫ e = 0 :=
              (congrArg (fun f => f ≫ e) (ChainComplex.of_d P d (0 : ℕ))).trans we
            change 𝟙 (P 0) ≫ e =
              ((ChainComplex.toSingle₀Equiv (ChainComplex.of P d w) X).symm ⟨e, hp⟩).f 0 ≫ 𝟙 X
            rw [Category.id_comp]
            exact (Category.comp_id e).symm.trans
              (congrArg (fun g : P 0 ⟶ X => g ≫ 𝟙 X)
                (ChainComplex.toSingle₀Equiv_symm_apply_f_zero (C := ChainComplex.of P d w) (X := X) e hp).symm))

      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt']
      · rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp)]
        simp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', ChainComplex.of_d]
        exact exactAt n
      · apply ChainComplex.exactAt_succ_single_obj⟩

end MO300462
