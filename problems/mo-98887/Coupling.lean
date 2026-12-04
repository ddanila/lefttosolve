import Mathlib.Probability.Kernel.CondDistrib

namespace MO98887

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private theorem comap_comp_measure {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (κ : Kernel B C) (μ : Measure A) (f : A → B) (hf : Measurable f) :
    κ.comap f hf ∘ₘ μ = κ ∘ₘ μ.map f := by
  rw [← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
    Measure.deterministic_comp_eq_map]

theorem liftCoupling {A B I J : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace I] [MeasurableSpace J]
    [StandardBorelSpace A] [StandardBorelSpace B] [StandardBorelSpace I] [StandardBorelSpace J]
    [Nonempty A] [Nonempty B] [Nonempty I] [Nonempty J]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : A → I) (g : B → J) (hf : Measurable f) (hg : Measurable g)
    (ρ : Measure (I × J)) [IsProbabilityMeasure ρ]
    (hfst : ρ.map Prod.fst = μ.map f) (hsnd : ρ.map Prod.snd = ν.map g) :
    ∃ γ : Measure (A × B), IsProbabilityMeasure γ ∧
      γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧ γ.map (Prod.map f g) = ρ := by
  let κ := condDistrib id f μ
  let η := condDistrib id g ν
  let K := (κ.comap Prod.fst measurable_fst) ×ₖ (η.comap Prod.snd measurable_snd)
  let γ := K ∘ₘ ρ
  have hκ : κ.map f =ᵐ[μ.map f] Kernel.id :=
    (condDistrib_comp f (Y := id) (μ := μ) measurable_id.aemeasurable hf).symm.trans
      (condDistrib_self f)
  have hη : η.map g =ᵐ[ν.map g] Kernel.id :=
    (condDistrib_comp g (Y := id) (μ := ν) measurable_id.aemeasurable hg).symm.trans
      (condDistrib_self g)
  refine ⟨γ, inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_comp _ _ measurable_fst, ← Kernel.fst_eq]
    rw [show K.fst = κ.comap Prod.fst measurable_fst from Kernel.fst_prod _ _,
      comap_comp_measure, hfst, condDistrib_comp_map hf.aemeasurable measurable_id.aemeasurable,
      Measure.map_id]
  · rw [Measure.map_comp _ _ measurable_snd, ← Kernel.snd_eq]
    rw [show K.snd = η.comap Prod.snd measurable_snd from Kernel.snd_prod _ _,
      comap_comp_measure, hsnd, condDistrib_comp_map hg.aemeasurable measurable_id.aemeasurable,
      Measure.map_id]
  · have hl := (MeasurePreserving.mk measurable_fst hfst).quasiMeasurePreserving.ae hκ
    have hr := (MeasurePreserving.mk measurable_snd hsnd).quasiMeasurePreserving.ae hη
    rw [Measure.map_comp _ _ (hf.prodMap hg)]
    calc
      (K.map (Prod.map f g)) ∘ₘ ρ = Kernel.id ∘ₘ ρ := by
        apply Measure.comp_congr
        filter_upwards [hl, hr] with z hz hw
        unfold K
        rw [← Kernel.map_prod_map _ _ hf hg, Kernel.prod_apply,
          ← Kernel.comap_map_comm κ measurable_fst hf,
          ← Kernel.comap_map_comm η measurable_snd hg,
          Kernel.comap_apply, Kernel.comap_apply, hz, hw]
        simp [Kernel.id_apply, Measure.dirac_prod_dirac]
      _ = ρ := Measure.id_comp

end MO98887
