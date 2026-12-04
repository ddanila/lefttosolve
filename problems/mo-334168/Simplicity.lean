import LatticeDirections

namespace MO334168

open LieAlgebra

private theorem isolateEigen (I : LieIdeal K ZeroConstant)
    (D : ZeroConstant →ₗ[K] ZeroConstant)
    (hstable : ∀ x ∈ I, D x ∈ I)
    (e : Degree → ZeroConstant) (value : Degree → K) (S : Finset Degree)
    (he : ∀ a ∈ S, D (e a) = value a • e a)
    (hsep : Set.InjOn value S) {a : Degree} (ha : a ∈ S)
    (c : Degree → K) (hc : c a ≠ 0)
    (hmem : ∑ b ∈ S, c b • e b ∈ I) : e a ∈ I := by
  induction S using Finset.strongInductionOn generalizing c
  rename_i S ih
  by_cases hsingle : S = {a}
  · subst S
    rw [Finset.sum_singleton] at hmem
    have h := I.smul_mem (c a)⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h
  · obtain ⟨b, hb, hba⟩ : ∃ b ∈ S, b ≠ a := by
      by_contra! h
      apply hsingle
      ext x
      simp only [Finset.mem_singleton]
      exact ⟨h x, fun hx => hx.symm ▸ ha⟩
    let c' : Degree → K := fun i => c i * (value i - value b)
    have hD := hstable _ hmem
    have h' := I.sub_mem hD (I.smul_mem (value b) hmem)
    have hexpand :
        D (∑ i ∈ S, c i • e i) - value b • ∑ i ∈ S, c i • e i =
          ∑ i ∈ S, c' i • e i := by
      rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_smul, he i hi]
      simp only [c', smul_smul, mul_sub, sub_smul, mul_comm (value b) (c i)]
    rw [hexpand, ← Finset.sum_erase_add _ _ hb] at h'
    simp only [c', sub_self, mul_zero, zero_smul, add_zero] at h'
    refine ih (S.erase b) (Finset.erase_ssubset hb) ?_ ?_ ?_ c' ?_ h'
    · intro i hi
      exact he i (Finset.mem_of_mem_erase hi)
    · intro i hi j hj
      exact hsep (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hj)
    · exact Finset.mem_erase.mpr ⟨Ne.symm hba, ha⟩
    · exact mul_ne_zero hc (sub_ne_zero.mpr (fun h => hba (hsep ha hb h).symm))

theorem ideal_eq_top_of_nonzero (I : LieIdeal K ZeroConstant) (x : ZeroConstant)
    (hx : x ≠ 0) (hxI : x ∈ I) : I = ⊤ := by
  let S := x.val.support
  have hs : S.Nonempty := by
    apply Finsupp.support_nonempty_iff.mpr
    intro h
    exact hx (Subtype.ext h)
  obtain ⟨a, ha⟩ := hs
  obtain ⟨w, hw, hshift⟩ := exists_positive_shift S
  let A := S.image (w + ·)
  obtain ⟨v, hv, hdir, hsep⟩ := exists_separating_direction A
  have hpos (b : Degree) (hb : b ∈ S) : 0 < (w + b).1 :=
    (hshift b hb (support_ne_zero x hb)).2
  have hn (b : Degree) (hb : b ∈ S) : w + b ≠ 0 := by
    intro h
    simpa [h] using hpos b hb
  have hA (b : Degree) (hb : b ∈ S) : w + b ∈ A :=
    Finset.mem_image_of_mem _ hb
  let D := (ad K ZeroConstant (lieBasis (-v) (neg_ne_zero.mpr hv))).comp
    (ad K ZeroConstant (lieBasis v hv))
  let e : Degree → ZeroConstant := fun b => extendedBasis (w + b)
  let value : Degree → K := fun b => -(bracketCoefficient (determinant v (w + b)) ^ 2)
  let c : Degree → K := fun b => x.val b * bracketCoefficient (determinant w b)
  have he (b : Degree) (hb : b ∈ S) : D (e b) = value b • e b := by
    simp only [D, e, value, extendedBasis, dif_pos (hn b hb), LinearMap.comp_apply, ad_apply]
    exact diagonal_eigenvector hv (hn b hb) (hdir _ (hA b hb) (hn b hb))
  have hinj : Set.InjOn value S := by
    intro b hb d hd heq
    have hdeg := congrArg RatFunc.intDegree heq
    change (-(bracketCoefficient (determinant v (w+b)) ^ 2)).intDegree =
      (-(bracketCoefficient (determinant v (w+d)) ^ 2)).intDegree at hdeg
    rw [diagonal_eigenvalue_degree (hdir _ (hA b hb) (hn b hb)),
      diagonal_eigenvalue_degree (hdir _ (hA d hd) (hn d hd))] at hdeg
    by_contra hbd
    have hc : w + b ≠ w + d := fun h => hbd (add_left_cancel h)
    have hneg : w + b ≠ -(w + d) := by
      intro h
      have hh := congrArg Prod.fst h
      change (w+b).1 = -(w+d).1 at hh
      have hp := hpos b hb
      have hq := hpos d hd
      omega
    exact hsep _ (hA b hb) _ (hA d hd) hc hneg (by omega)
  have hsum : ∑ b ∈ S, c b • e b ∈ I := by
    have hbr := lie_mem_right K ZeroConstant I (lieBasis w hw) x hxI
    rw [← basis_expansion x, lie_sum] at hbr
    have hh : (∑ b ∈ S, ⁅lieBasis w hw, x.val b • extendedBasis b⁆) =
        ∑ b ∈ S, c b • e b := by
      apply Finset.sum_congr rfl
      intro b hb
      simp only [e, c, extendedBasis, dif_pos (support_ne_zero x hb), dif_pos (hn b hb),
        lie_smul, lieBasis_bracket _ _ _ _ (hn b hb), smul_smul]
    rwa [hh] at hbr
  have hc : c a ≠ 0 := mul_ne_zero (Finsupp.mem_support_iff.mp ha)
    (bracketCoefficient_ne_zero (hshift a ha (support_ne_zero x ha)).1)
  have hstable (z : ZeroConstant) (hz : z ∈ I) : D z ∈ I := by
    change ⁅lieBasis (-v) (neg_ne_zero.mpr hv), ⁅lieBasis v hv, z⁆⁆ ∈ I
    exact lie_mem_right K ZeroConstant I _ _ (lie_mem_right K ZeroConstant I _ _ hz)
  have hm := isolateEigen I D hstable e value S he hinj ha c hc hsum
  change extendedBasis (w+a) ∈ I at hm
  rw [extendedBasis, dif_pos (hn a ha)] at hm
  exact ideal_eq_top_of_basis I (hn a ha) hm

theorem torus_ideal_dichotomy (I : LieIdeal K ZeroConstant) : I = ⊥ ∨ I = ⊤ := by
  by_cases h : ∃ x ∈ I, x ≠ 0
  · obtain ⟨x, hxI, hx⟩ := h
    exact Or.inr (ideal_eq_top_of_nonzero I x hx hxI)
  · left
    apply bot_unique
    intro x hxI
    by_cases hx : x = 0
    · simp [hx]
    · exact (h ⟨x, hxI, hx⟩).elim

theorem torus_not_abelian : ¬ IsLieAbelian ZeroConstant := by
  intro h
  let a : Degree := (1, 0)
  let b : Degree := (0, 1)
  have ha : a ≠ 0 := by decide
  have hb : b ≠ 0 := by decide
  have hab : a + b ≠ 0 := by decide
  have hd : determinant a b = 1 := by decide
  have hzero := h.trivial (lieBasis a ha) (lieBasis b hb)
  rw [lieBasis_bracket _ _ _ _ hab, hd] at hzero
  have hz := congrArg (fun z : ZeroConstant => z.val (a+b)) hzero
  change (bracketCoefficient 1 • basisVector (a+b) : Torus) (a+b) = 0 at hz
  have hc : bracketCoefficient 1 = 0 := by
    simpa [basisVector, Finsupp.smul_single] using hz
  exact bracketCoefficient_ne_zero (by decide : (1 : ℤ) ≠ 0) hc

end MO334168
