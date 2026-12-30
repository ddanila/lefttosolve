import OMAReductions.R_arxiv_2609_28509_R3

/-!
Comparison with @PythonProgrammer77, "A mixed-base Nahm sum at level 31",
28 December 2026, §§1 and 4. The disk identity away from zero is an explicit
assumption. The double-root calculation is independent of the analytic inputs.

The imported convergence and shift results are by @Qwert-ly, building on R1
and Hakimoglu-Brown's positive reformulation. See the accompanying review.
-/

namespace Level31Comparison

open Matrix TrivSqZeroExt
open scoped DualNumber

/-- At a double root, the two contractions of the projector vanish modulo
the infinitesimal. Their pairing then vanishes including the first derivative.
Here P is the sum of the powers, so P² = a P with a = LN nonzero. -/
theorem double_zero {ι : Type} [Fintype ι]
    (P : Matrix ι ι (DualNumber ℂ)) (r s : ι → DualNumber ℂ)
    (a : DualNumber ℂ) (ha : IsUnit a) (hP : P * P = a • P)
    (hr : ∀ i, fst ((r ᵥ* P) i) = 0)
    (hs : ∀ i, fst ((P *ᵥ s) i) = 0) :
    r ⬝ᵥ (P *ᵥ s) = 0 := by
  have pair : (r ᵥ* P) ⬝ᵥ (P *ᵥ s) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    apply TrivSqZeroExt.ext
    · simp [hr, hs]
    · rw [DualNumber.snd_mul, hr, hs]
      simp
  rw [← dotProduct_mulVec, mulVec_mulVec, hP, smul_mulVec, dotProduct_smul,
      smul_eq_mul] at pair
  exact ha.mul_right_eq_zero.mp pair

open OMA.S_arxiv_2609_28509 OMA.R_arxiv_2609_28509_R3

/-- The second shift in the manuscript is measured in units of 31. -/
noncomputable def A (q : ℂ) (n m : ℕ) := nahm q n (31*m)

/-- Reconcile the signed combination in (1.5) of the first preprint,
the four shifts in the new manuscript and the exact domain of the question. -/
theorem compare
    (four : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 →
      A q 0 0 + q^2 * A q 5 1 + q^8 * A q 9 2 + q^9 * A q 11 2 =
        rogersRamanujan q 1 * rogersRamanujan (q^31) 0 -
          q^6 * rogersRamanujan q 0 * rogersRamanujan (q^31) 1) :
    (type_of% @OMA.S_arxiv_2609_28509.main) ∧
    ∀ q : ℂ, ‖q‖ < 1 →
      A q 0 0 + q^2 * A q 3 1 - q^22 * A q 16 3 =
        rogersRamanujan q 1 * rogersRamanujan (q^31) 0 -
          q^6 * rogersRamanujan q 0 * rogersRamanujan (q^31) 1 := by
  have pos : type_of% @OMA.S_arxiv_2609_28509.main := by
    intro q hq
    by_cases hz : q = 0
    · subst q
      simp [eval_zero_RR, eval_zero_nahm]
    · exact four q hz hq
  refine ⟨pos, fun q hq => ?_⟩
  exact (signed_form hq).symm.trans (pos q hq)

#print axioms double_zero
#print axioms compare

end Level31Comparison
