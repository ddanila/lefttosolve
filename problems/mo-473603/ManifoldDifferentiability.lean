import Mathlib
-- This fragment follows the statement snapshot and ChartDistance.lean.

namespace MO473603

open Bundle Filter Manifold MeasureTheory Metric Set OMA.S_mo_473603
open scoped ContDiff Topology

set_option backward.isDefEq.respectTransparency false in
theorem ae_mdifferentiable_of_lipschitz {n : ℕ} {M : Type*}
    [MetricSpace M] [SecondCountableTopology M] [ChartedSpace (Model n) M]
    [IsManifold 𝓘(ℝ, Model n) 1 M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Model n) x)]
    [IsContinuousRiemannianBundle (Model n) (fun x : M => TangentSpace 𝓘(ℝ, Model n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Model n) M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) (hμ : HasVolumeNullSets (n := n) μ)
    {f : M → ℝ} {K : NNReal} (hf : LipschitzWith K f) :
    ∀ᵐ x ∂μ, MDifferentiableAt 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) f x := by
  classical
  let I := 𝓘(ℝ, Model n)
  have hlocal (x : M) : ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ᵐ y ∂μ.restrict U, MDifferentiableAt I 𝓘(ℝ, ℝ) f y := by
    let c := chartAt (Model n) x
    let e := extChartAt I x
    obtain ⟨r, hr, _, hdiff⟩ :=
      ae_differentiable_in_inverse_chart (volume : Measure (Model n)) x hf
    let B := ball (e x) r
    let U := c.source ∩ e ⁻¹' B
    have hU : IsOpen U := isOpen_extChartAt_preimage x isOpen_ball
    refine ⟨U, hU, ⟨mem_chart_source _ x, mem_ball_self hr⟩, ?_⟩
    have hchart : AEMeasurable c (μ.restrict c.source) :=
      c.continuousOn.aemeasurable c.open_source.measurableSet
    have hdiff' := (ae_restrict_iff' (s := B) measurableSet_ball).mp hdiff
    have htrans := (hμ x).1.ae_le
      (Filter.Eventually.filter_mono
        (ae_mono (Measure.restrict_le_self : volume.restrict c.target ≤ volume)) hdiff')
    have hpull := ae_of_ae_map hchart htrans
    filter_upwards [hpull.filter_mono (ae_mono (Measure.restrict_mono_set μ inter_subset_left)),
      ae_restrict_mem hU.measurableSet] with y hy hyU
    have hce : c y = e y := rfl
    have hd := hy (hce ▸ hyU.2)
    rw [hce] at hd
    have hcomp := hd.mdifferentiableAt.comp y (mdifferentiableAt_extChartAt (I := I) hyU.1)
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [c.open_source.mem_nhds hyU.1] with z hz
    change f z = f (e.symm (e z))
    rw [e.left_inv (by simpa [e, extChartAt_source] using hz)]
  choose U hOpen hMem hDiff using hlocal
  obtain ⟨s, hs, hcover⟩ := TopologicalSpace.countable_cover_nhds
    (fun x => (hOpen x).mem_nhds (hMem x))
  have : Countable s := hs.to_subtype
  have hall (i : s) : ∀ᵐ y ∂μ, y ∈ U i → MDifferentiableAt I 𝓘(ℝ, ℝ) f y :=
    (ae_restrict_iff' (hOpen i).measurableSet).mp (hDiff i)
  filter_upwards [ae_all_iff.mpr hall] with y hy
  have hmem : y ∈ ⋃ x ∈ s, U x := by rw [hcover]; trivial
  simp only [mem_iUnion] at hmem
  obtain ⟨x, hx, hxy⟩ := hmem
  exact hy ⟨x, hx⟩ hxy

theorem volume_null_sets_singleton {n : ℕ} {M : Type*}
    [MetricSpace M] [ChartedSpace (Model n) M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) (hμ : HasVolumeNullSets (n := n) μ) (hn : 0 < n) (x : M) :
    μ {x} = 0 := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let c := chartAt (Model n) x
  have hc : AEMeasurable c (μ.restrict c.source) :=
    c.continuousOn.aemeasurable c.open_source.measurableSet
  have hz : (volume.restrict c.target) {c x} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton (c x))]
    exact measure_mono_null inter_subset_left (measure_singleton (c x))
  have hm : (μ.restrict c.source).map c {c x} = 0 := (hμ x).1 hz
  rw [Measure.map_apply_of_aemeasurable hc (measurableSet_singleton (c x)),
    Measure.restrict_apply' c.open_source.measurableSet] at hm
  apply measure_mono_null _ hm
  intro y hy
  rw [mem_singleton_iff.mp hy]
  exact ⟨rfl, mem_chart_source _ x⟩

end MO473603
