import Mathlib.MeasureTheory.Function.L2Space

namespace MO98887

open MeasureTheory
open scoped ENNReal InnerProductSpace

private theorem norm_toLp_two {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {f : A → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ = Real.sqrt (∫ x, (f x)^2 ∂μ) := by
  have he : ‖hf.toLp f‖^2 = ∫ x, (f x)^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [← he, Real.sqrt_sq (norm_nonneg _)]

/-- The norm on finitely many time cells, each with its own restricted measure. -/
noncomputable def cellNorm {I A : Type*} [Fintype I] [MeasurableSpace A]
    (μ : I → Measure A) (f : I → A → ℝ) : ℝ :=
  Real.sqrt (∑ i, ∫ x, (f i x)^2 ∂μ i)

theorem cellNorm_compare {I A : Type*} [Fintype I] [MeasurableSpace A]
    (μ : I → Measure A) (f g u v : I → A → ℝ)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (hu : ∀ i, Measurable (u i)) (hv : ∀ i, Measurable (v i))
    (hf₂ : ∀ i, Integrable (fun x => (f i x)^2) (μ i))
    (hg₂ : ∀ i, Integrable (fun x => (g i x)^2) (μ i))
    (hu₂ : ∀ i, Integrable (fun x => (u i x)^2) (μ i))
    (hv₂ : ∀ i, Integrable (fun x => (v i x)^2) (μ i))
    (he : ∀ i x, f i x - g i x = u i x - v i x) :
    |cellNorm μ f - cellNorm μ g| ≤ cellNorm μ u + cellNorm μ v := by
  let : MeasurableSpace I := ⊤
  have : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  let tag (i : I) (x : A) := (i,x)
  let ω : Measure (I × A) := ∑ i, (μ i).map (tag i)
  let F (a : I → A → ℝ) (z : I × A) := a z.1 z.2
  have htag (i : I) : Measurable (tag i) := measurable_const.prodMk measurable_id
  have hF (a : I → A → ℝ) (ha : ∀ i, Measurable (a i)) : Measurable (F a) :=
    measurable_from_prod_countable_right ha
  have hsq (a : I → A → ℝ) (ha : ∀ i, Measurable (a i))
      (ha₂ : ∀ i, Integrable (fun x => (a i x)^2) (μ i)) (i : I) :
      Integrable (fun z => (F a z)^2) ((μ i).map (tag i)) :=
    (integrable_map_measure ((hF a ha).pow_const 2).aestronglyMeasurable
      (htag i).aemeasurable).mpr (ha₂ i)
  have hmem (a : I → A → ℝ) (ha : ∀ i, Measurable (a i))
      (ha₂ : ∀ i, Integrable (fun x => (a i x)^2) (μ i)) : MemLp (F a) 2 ω :=
    (memLp_two_iff_integrable_sq (hF a ha).aestronglyMeasurable).mpr
      (integrable_finsetSum_measure.mpr fun i _ => hsq a ha ha₂ i)
  have hnorm (a : I → A → ℝ) (ha : ∀ i, Measurable (a i))
      (ha₂ : ∀ i, Integrable (fun x => (a i x)^2) (μ i)) :
      ‖(hmem a ha ha₂).toLp (F a)‖ = cellNorm μ a := by
    rw [norm_toLp_two, cellNorm, integral_finsetSum_measure (fun i _ => hsq a ha ha₂ i)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_map (htag i).aemeasurable ((hF a ha).pow_const 2).aestronglyMeasurable]
  let a := (hmem f hf hf₂).toLp (F f)
  let b := (hmem g hg hg₂).toLp (F g)
  let c := (hmem u hu hu₂).toLp (F u)
  let d := (hmem v hv hv₂).toLp (F v)
  have hab : a - b = c - d := by
    unfold a b c d
    rw [← MemLp.toLp_sub, ← MemLp.toLp_sub]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall fun z => he z.1 z.2
  rw [← hnorm f hf hf₂, ← hnorm g hg hg₂, ← hnorm u hu hu₂, ← hnorm v hv hv₂]
  change |‖a‖ - ‖b‖| ≤ ‖c‖ + ‖d‖
  exact (abs_norm_sub_norm_le a b).trans (hab ▸ norm_sub_le c d)

end MO98887
