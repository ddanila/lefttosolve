import Mathlib

namespace MO473603

open MeasureTheory

theorem strict_radial {M : Type*} [MetricSpace M] (o : M) (g : ℝ → ℝ)
    (hg : ∀ a b, a ≠ b → |g a - g b| < |a - b|) :
    ∀ x y, x ≠ y → |g (dist x o) - g (dist y o)| < dist x y := by
  intro x y hxy
  by_cases h : dist x o = dist y o
  · rw [h, sub_self, abs_zero]
    exact dist_pos.mpr hxy
  · exact (hg _ _ h).trans_le (abs_dist_sub_le x y o)

theorem ae_translate {M : Type*} [MeasurableSpace M] (μ : Measure M) [SFinite μ]
    (r : M → ℝ) (hr : Measurable r) (S : Set ℝ)
    (hS : MeasurableSet S) (h : ∀ᵐ t ∂volume, t ∈ S) :
    ∀ᵐ t : ℝ ∂volume, ∀ᵐ x ∂μ, t + r x ∈ S := by
  have hm : MeasurableSet {z : M × ℝ | z.2 + r z.1 ∈ S} :=
    hS.preimage (measurable_snd.add (hr.comp measurable_fst))
  apply (Measure.ae_ae_comm hm).mp
  filter_upwards with x
  exact (measurePreserving_add_right volume (r x)).quasiMeasurePreserving.ae h

theorem exists_translate {M : Type*} [MeasurableSpace M] (μ ν : Measure M) [SFinite ν]
    (hμ : μ ≪ ν) (r : M → ℝ) (hr : Measurable r) (S : Set ℝ)
    (hS : MeasurableSet S) (h : ∀ᵐ t ∂volume, t ∈ S) :
    ∃ t : ℝ, ∀ᵐ x ∂μ, t + r x ∈ S := by
  obtain ⟨t, ht⟩ := (ae_translate ν r hr S hS h).exists
  exact ⟨t, hμ.ae_le ht⟩

end MO473603
