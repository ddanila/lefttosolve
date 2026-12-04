import Mathlib

namespace MO473603

open Bundle Filter Manifold Metric MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M]

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
attribute [local instance] normedSpaceTangentSpaceVectorSpace

set_option backward.isDefEq.respectTransparency false in
theorem inverse_chart_lipschitz_ball (x : M) :
    ∃ (r : ℝ) (C : ℝ≥0), 0 < r ∧
      ball (extChartAt 𝓘(ℝ, E) x x) r ⊆ (extChartAt 𝓘(ℝ, E) x).target ∧
      LipschitzOnWith C (extChartAt 𝓘(ℝ, E) x).symm (ball (extChartAt 𝓘(ℝ, E) x x) r) := by
  let I := 𝓘(ℝ, E)
  let c := extChartAt I x
  obtain ⟨C, _, hC⟩ := eventually_enorm_mfderivWithin_symm_extChartAt_lt I x
  have ht := extChartAt_target_mem_nhdsWithin (I := I) x
  simp only [I, range_id, modelWithCornersSelf_coe, nhdsWithin_univ] at ht hC
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem ht hC)
  have htarget : ball (c x) r ⊆ c.target := fun _ hz => (hball hz).1
  refine ⟨r, C, hr, htarget, ?_⟩
  intro u hu v hv
  let η := ContinuousAffineMap.lineMap (R := ℝ) u v
  let γ := c.symm ∘ η
  have hη : Icc 0 1 ⊆ ⇑η ⁻¹' ball (c x) r := by
    rw [← image_subset_iff, ContinuousAffineMap.coe_lineMap_eq, ← segment_eq_image_lineMap]
    exact (convex_ball _ _).segment_subset hu hv
  have hs : CMDiff[Icc 0 1] 1 η :=
    (contMDiff_iff_contDiff.mpr η.contDiff).contMDiffOn
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) :=
    (contMDiffOn_extChartAt_symm x).comp hs (hη.trans (preimage_mono htarget))
  have hlen : edist (c.symm u) (c.symm v) ≤ pathELength I γ 0 1 := by
    rw [IsRiemannianManifold.out (I := I)]
    exact riemannianEDist_le_pathELength hγ (by simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]) (by simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]) zero_le_one
  apply hlen.trans
  rw [← lintegral_fderiv_lineMap_eq_edist, pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc (fun t ht ↦ ?_)
  have heq : mfderiv[Icc 0 1] γ t =
      (mfderiv[range I] c.symm (η t)) ∘L (mfderiv[Icc 0 1] η t) := by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm (htarget (hη ht))
    · exact hs.mdifferentiableOn one_ne_zero t ht
    · exact (hη.trans (preimage_mono htarget)).trans (preimage_mono (extChartAt_target_subset_range x))
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
  have happly : mfderiv[Icc 0 1] γ t 1 =
      (mfderiv[range I] c.symm (η t)) (mfderiv[Icc 0 1] η t 1) := congr($heq 1)
  rw [happly]
  apply (ContinuousLinearMap.le_opENorm
    (mfderiv[range I] c.symm (η t)) (mfderiv[Icc 0 1] η t 1)).trans
  gcongr
  · simpa only [I, modelWithCornersSelf_coe, range_id] using (hball (hη ht)).2.le
  · simp only [mfderivWithin_eq_fderivWithin]
    rfl

theorem ae_differentiable_in_inverse_chart [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure]
    (x : M) {f : M → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    ∃ r > 0, ball (extChartAt 𝓘(ℝ, E) x x) r ⊆ (extChartAt 𝓘(ℝ, E) x).target ∧
      ∀ᵐ u ∂ν.restrict (ball (extChartAt 𝓘(ℝ, E) x x) r),
        DifferentiableAt ℝ (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) u := by
  obtain ⟨r, C, hr, htarget, hLip⟩ := inverse_chart_lipschitz_ball (E := E) x
  have h := hf.comp_lipschitzOnWith hLip
  refine ⟨r, hr, htarget, ?_⟩
  filter_upwards [h.ae_differentiableWithinAt (μ := ν) measurableSet_ball,
    ae_restrict_mem measurableSet_ball] with u hu hb
  exact hu.differentiableAt (isOpen_ball.mem_nhds hb)

end MO473603
