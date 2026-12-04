import Mathlib
-- This fragment follows the statement snapshot in the combined checker input.

namespace MO473603

open MeasureTheory Set OMA.S_mo_473603

theorem exists_sFinite_dominating {n : ℕ} {M : Type*} [MetricSpace M]
    [SecondCountableTopology M] [ChartedSpace (Model n) M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M)
    (hμ : HasVolumeNullSets (n := n) μ) :
    ∃ ν : Measure M, SFinite ν ∧ μ ≪ ν := by
  classical
  obtain ⟨s, hs, hcover⟩ := TopologicalSpace.countable_cover_nhds
    (fun x : M => chart_source_mem_nhds (Model n) x)
  let : Countable s := hs.to_subtype
  let c (i : s) := chartAt (Model n) (i : M)
  let g (i : s) : Model n → M := (c i).target.piecewise (c i).symm (fun _ => (i : M))
  have hg (i : s) : Measurable (g i) :=
    (c i).symm.continuousOn.measurable_piecewise continuous_const.continuousOn
      (c i).open_target.measurableSet
  let chartMeasure (i : s) : Measure M := ((volume : Measure (Model n)).restrict (c i).target).map (g i)
  have hc (i : s) : μ.restrict (c i).source ≪ chartMeasure i := by
    have hf : AEMeasurable (c i) (μ.restrict (c i).source) :=
      (c i).continuousOn.aemeasurable (c i).open_source.measurableSet
    have heq : ((μ.restrict (c i).source).map (c i)).map (g i) =
        μ.restrict (c i).source := by
      rw [AEMeasurable.map_map_of_aemeasurable (hg i).aemeasurable hf]
      refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
      filter_upwards [ae_restrict_mem (c i).open_source.measurableSet] with x hx
      simpa only [Function.comp_apply, id_eq, g, piecewise_eq_of_mem _ _ _ ((c i).mapsTo hx)] using
        (c i).left_inv hx
    rw [← heq]
    exact (hμ (i : M)).1.map (hg i)
  let ν := Measure.sum chartMeasure
  let (i : s) : SFinite (chartMeasure i) := inferInstanceAs (SFinite (((volume : Measure (Model n)).restrict _).map _))
  refine ⟨ν, inferInstanceAs (SFinite (Measure.sum chartMeasure)), Measure.AbsolutelyContinuous.mk ?_⟩
  intro t ht hz
  have hn (i : s) : μ (t ∩ (c i).source) = 0 := by
    rw [← Measure.restrict_apply ht]
    exact (Measure.absolutelyContinuous_sum_right i (hc i)) hz
  have hu : (⋃ i : s, (c i).source) = univ := by
    simpa [c, iUnion_subtype] using hcover
  have heq : t = ⋃ i : s, t ∩ (c i).source := by
    rw [← inter_iUnion, hu, inter_univ]
  rw [heq]
  exact measure_iUnion_null hn

open Bundle Manifold
open scoped ContDiff

theorem no_unit_differential_zero_dim {M : Type*} [MetricSpace M] [Nonempty M]
    [ChartedSpace (Model 0) M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Model 0) x)]
    [MeasurableSpace M] (μ : Measure M) (hμ : HasVolumeNullSets (n := 0) μ)
    (f : M → ℝ) :
    ¬ (∀ᵐ x ∂μ, ‖mfderiv 𝓘(ℝ, Model 0) 𝓘(ℝ, ℝ) f x‖ = 1) := by
  intro h
  have hn : μ ≠ 0 := by
    intro hz
    let x : M := Classical.choice inferInstance
    let c := chartAt (Model 0) x
    have hpos : 0 < (volume : Measure (Model 0)) c.target :=
      c.open_target.measure_pos _ ⟨c x, c.mapsTo (mem_chart_source _ x)⟩
    have hnull : (volume.restrict c.target) univ = 0 :=
      (hμ x).2 (by simp [hz])
    rw [Measure.restrict_apply_univ] at hnull
    exact hpos.ne' hnull
  let : NeZero μ := ⟨hn⟩
  obtain ⟨x, hx⟩ := h.exists
  let : Subsingleton (TangentSpace 𝓘(ℝ, Model 0) x) :=
    inferInstanceAs (Subsingleton (Model 0))
  have hz : mfderiv 𝓘(ℝ, Model 0) 𝓘(ℝ, ℝ) f x = 0 := by
    ext v
    rw [Subsingleton.elim v 0]
    simp
  simp [hz] at hx

end MO473603
