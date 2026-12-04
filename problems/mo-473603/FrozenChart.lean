import Mathlib

namespace MO473603

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Topology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

/-- Express the coordinates in the tangent space at the chart center, with its Riemannian norm. -/
noncomputable def frozenChart (x : M) : M → TangentSpace 𝓘(ℝ, E) x :=
  (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL ℝ x ∘ extChartAt 𝓘(ℝ, E) x

set_option backward.isDefEq.respectTransparency false in
theorem eventually_frozen_chart_derivative (x : M) {C : ℝ} (hC : 1 < C) :
    ∀ᶠ y in 𝓝 x,
      ‖((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL ℝ x).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) y)‖ < C := by
  let I := 𝓘(ℝ, E)
  filter_upwards [eventually_norm_symmL_trivializationAt_self_comp_lt E (TangentSpace I) x hC,
    chart_source_mem_nhds E x] with y hy hys
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hys]
  exact hy

set_option backward.isDefEq.respectTransparency false in
theorem eventually_inverse_chart_derivative_frozen (x : M) {C : ℝ} (hC : 1 < C) :
    ∀ᶠ y in 𝓝 x,
      ‖(mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E)
          (extChartAt 𝓘(ℝ, E) x).symm (range (𝓘(ℝ, E))) (extChartAt 𝓘(ℝ, E) x y)).comp
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).continuousLinearMapAt ℝ x)‖ < C := by
  let I := 𝓘(ℝ, E)
  filter_upwards [eventually_norm_symmL_trivializationAt_comp_self_lt E (TangentSpace I) x hC,
    chart_source_mem_nhds E x] with y hy hys
  rw [← TangentBundle.symmL_trivializationAt (I := I) hys]
  have hleft := (extChartAt I x).left_inv (by simpa [extChartAt_source] using hys)
  convert! hy using 3 <;> congr

omit [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)] in
set_option backward.isDefEq.respectTransparency false in
theorem frozen_chart_sub_le_path_length (x : M) (C : NNReal) {γ : ℝ → M}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 1))
    (hsrc : ∀ t ∈ Icc 0 1, γ t ∈ (chartAt E x).source)
    (hbound : ∀ t ∈ Icc 0 1,
      ‖((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL ℝ x).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) (γ t))‖ ≤ C) :
    ‖frozenChart (E := E) x (γ 1) - frozenChart (E := E) x (γ 0)‖ₑ ≤
      C * pathELength 𝓘(ℝ, E) γ 0 1 := by
  let I := 𝓘(ℝ, E)
  let c := extChartAt I x
  let L := (trivializationAt E (TangentSpace I) x).symmL ℝ x
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (c ∘ γ) (Icc 0 1) :=
    contMDiffOn_extChartAt.comp hγ hsrc
  have hs : ContDiffOn ℝ 1 (L ∘ c ∘ γ) (Icc 0 1) :=
    L.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.mp hc)
  change ‖(L ∘ c ∘ γ) 1 - (L ∘ c ∘ γ) 0‖ₑ ≤ _
  refine (enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hs zero_le_one).trans ?_
  rw [pathELength_eq_lintegral_mfderivWithin_Icc, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have huniq := uniqueDiffOn_Icc zero_lt_one t ht
  have hd := (mdifferentiableAt_extChartAt (I := I) (hsrc t ht)).hasMFDerivAt
  have hj := (hγ.mdifferentiableOn one_ne_zero t ht).hasMFDerivWithinAt
  have hk := hd.comp_hasMFDerivWithinAt t hj
  have hF := L.hasFDerivAt.comp_hasFDerivWithinAt t hk.hasFDerivWithinAt
  rw [← fderivWithin_derivWithin, hF.fderivWithin huniq]
  change ‖(L.comp (mfderiv I 𝓘(ℝ, E) c (γ t))) (mfderiv[Icc 0 1] γ t 1)‖ₑ ≤ _
  refine (ContinuousLinearMap.le_opENorm
    (L.comp (mfderiv I 𝓘(ℝ, E) c (γ t))) _).trans ?_
  gcongr
  exact_mod_cast hbound t ht

theorem eventually_frozen_chart_sub_le_edist [IsRiemannianManifold 𝓘(ℝ, E) M]
    (x : M) {C : NNReal} (hC : 1 < (C : ℝ)) :
    ∀ᶠ y in 𝓝 x, ‖frozenChart (E := E) x y - frozenChart (E := E) x x‖ₑ ≤ C * edist x y := by
  let I := 𝓘(ℝ, E)
  have hC0 : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show C ≠ 0 from (show 0 < C by exact_mod_cast (zero_lt_one.trans hC)).ne')
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (chart_source_mem_nhds E x) (eventually_frozen_chart_derivative (E := E) x hC))
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  rw [Metric.mem_ball, dist_comm] at hy
  by_contra! h
  let R := min (ENNReal.ofReal δ) (‖frozenChart (E := E) x y - frozenChart (E := E) x x‖ₑ / C)
  have hR : edist x y < R := by
    refine lt_min ?_ ((ENNReal.lt_div_iff_mul_lt (Or.inl hC0) (Or.inl ENNReal.coe_ne_top)).mpr ?_)
    · rw [edist_dist]
      exact ENNReal.ofReal_lt_ofReal_iff hδ |>.mpr hy
    · simpa [mul_comm] using h
  rw [IsRiemannianManifold.out (I := I)] at hR
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hR
  have hstay t (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ Metric.ball x δ := by
    have hfirst := riemannianEDist_le_pathELength (I := I)
      (hγ.mono (Icc_subset_Icc_right ht.2)) h0 (rfl : γ t = γ t) ht.1
    rw [← IsRiemannianManifold.out (I := I), edist_dist] at hfirst
    rw [Metric.mem_ball, dist_comm]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp
      (hfirst.trans_lt ((pathELength_mono le_rfl ht.2).trans_lt
        (hlen.trans_le (min_le_left _ _))))
  have hdist := frozen_chart_sub_le_path_length x C hγ
    (fun t ht => (hball (hstay t ht)).1) (fun t ht => (hball (hstay t ht)).2.le)
  rw [h0, h1] at hdist
  have hshort := hlen.trans_le (min_le_right _ _)
  apply (not_lt_of_ge hdist)
  simpa [mul_comm] using (ENNReal.lt_div_iff_mul_lt (Or.inl hC0)
    (Or.inl ENNReal.coe_ne_top)).mp hshort

set_option backward.isDefEq.respectTransparency false in
theorem eventually_edist_le_frozen_chart_sub [IsRiemannianManifold 𝓘(ℝ, E) M]
    (x : M) {C : NNReal} (hC : 1 < (C : ℝ)) :
    ∀ᶠ y in 𝓝 x, edist x y ≤ C *
      ‖frozenChart (E := E) x y - frozenChart (E := E) x x‖ₑ := by
  let I := 𝓘(ℝ, E)
  let c := extChartAt I x
  let T := trivializationAt E (TangentSpace I) x
  let L := T.symmL ℝ x
  let F := T.continuousLinearMapAt ℝ x
  have hc0 : c.symm (c x) = x := extChartAt_to_inv x
  have hc : ContinuousAt c.symm (c x) := continuousAt_extChartAt_symm x
  have ht := extChartAt_target_mem_nhdsWithin (I := I) x
  simp only [I, modelWithCornersSelf_coe, range_id, nhdsWithin_univ] at ht
  have hD : ∀ᶠ u in 𝓝 (c x), u ∈ c.target ∧
      ‖(mfderivWithin 𝓘(ℝ, E) I c.symm (range I) u).comp F‖ < (C : ℝ) := by
    have h := hc.eventually (show ∀ᶠ z in 𝓝 (c.symm (c x)), _ by
      rw [hc0]
      exact eventually_inverse_chart_derivative_frozen (E := E) x hC)
    filter_upwards [ht, h] with u hu hdu
    refine ⟨hu, ?_⟩
    have he := c.right_inv hu
    convert! hdu using 3 <;> congr <;> exact he.symm
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hD
  have hnear : ∀ᶠ y in 𝓝 x, c y ∈ Metric.ball (c x) r :=
    (continuousAt_extChartAt x).eventually (Metric.ball_mem_nhds _ hr)
  filter_upwards [hnear, extChartAt_source_mem_nhds (I := I) x] with y hy hys
  let η := ContinuousAffineMap.lineMap (R := ℝ) (c x) (c y)
  let γ := c.symm ∘ η
  have hη : Icc 0 1 ⊆ ⇑η ⁻¹' Metric.ball (c x) r := by
    rw [← image_subset_iff, ContinuousAffineMap.coe_lineMap_eq, ← segment_eq_image_lineMap]
    exact (convex_ball _ _).segment_subset (Metric.mem_ball_self hr) hy
  have hηt : Icc 0 1 ⊆ ⇑η ⁻¹' c.target := fun _ h => (hball (hη h)).1
  have hs : CMDiff[Icc 0 1] 1 η :=
    (contMDiff_iff_contDiff.mpr η.contDiff).contMDiffOn
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) :=
    (contMDiffOn_extChartAt_symm x).comp hs hηt
  have hlen : edist x y ≤ pathELength I γ 0 1 := by
    rw [IsRiemannianManifold.out (I := I)]
    refine riemannianEDist_le_pathELength hγ ?_ ?_ zero_le_one
    · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq, hc0]
    · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq, c.left_inv hys]
  refine hlen.trans ?_
  rw [pathELength_eq_lintegral_mfderivWithin_Icc,
    ← show (∫⁻ _ in Icc (0 : ℝ) 1, (C : ℝ≥0∞) * ‖L (c y - c x)‖ₑ) =
      C * ‖frozenChart (E := E) x y - frozenChart (E := E) x x‖ₑ by
        change _ = C * ‖L (c y) - L (c x)‖ₑ
        rw [← map_sub]
        simp]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have heq : mfderiv[Icc 0 1] γ t =
      (mfderiv[range I] c.symm (η t)) ∘L (mfderiv[Icc 0 1] η t) := by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm (hηt ht)
    · exact hs.mdifferentiableOn one_ne_zero t ht
    · exact hηt.trans (preimage_mono (extChartAt_target_subset_range x))
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
  have hvel : mfderiv[Icc 0 1] η t 1 = c y - c x := by
    rw [mfderivWithin_eq_fderivWithin, fderivWithin_eq_fderiv
      (uniqueDiffOn_Icc zero_lt_one t ht) η.differentiableAt]
    rw [η.fderiv]
    simp [η, ContinuousAffineMap.lineMap, ContinuousAffineMap.contLinear, AffineMap.lineMap]
    exact one_smul ℝ _
  have hFL : F (L (c y - c x)) = c y - c x :=
    T.continuousLinearMapAt_symmL (R := ℝ) (FiberBundle.mem_baseSet_trivializationAt' x) _
  have happly : mfderiv[Icc 0 1] γ t 1 =
      ((mfderiv[range I] c.symm (η t)).comp F) (L (c y - c x)) := by
    have hcomp : mfderiv[Icc 0 1] γ t 1 =
        (mfderiv[range I] c.symm (η t)) (mfderiv[Icc 0 1] η t 1) := congr($heq 1)
    refine hcomp.trans ?_
    exact congrArg (fun w : E => (mfderiv[range I] c.symm (η t)) w) (hvel.trans hFL.symm)
  rw [happly]
  refine (ContinuousLinearMap.le_opENorm
    ((mfderiv[range I] c.symm (η t)).comp F) _).trans ?_
  gcongr
  exact_mod_cast (hball (hη ht)).2.le

end MO473603
