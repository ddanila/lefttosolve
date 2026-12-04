import OMAStatements.S_mo_98887

namespace MO98887

open MeasureTheory OMA.S_mo_98887

noncomputable local instance : MeasurableSpace Path := borel Path

local instance : BorelSpace Path := ⟨rfl⟩

theorem standardBorel_path : StandardBorelSpace Path := by
  let : PolishSpace Path := inferInstance
  infer_instance

noncomputable def samplePath (T : ℝ) (n : ℕ) (f : Path) : Fin n → ℝ :=
  fun i => f ((i.val : ℝ) * T / n)

theorem measurable_samplePath (T : ℝ) (n : ℕ) : Measurable (samplePath T n) := by
  have h : Continuous (samplePath T n) := by
    apply continuous_pi
    intro i
    exact continuous_eval_const ((i.val : ℝ) * T / n)
  exact h.measurable

theorem gridLaw_eq_map (T : ℝ) (n : ℕ) (μ : Measure Path) :
    gridLaw T n μ = μ.map (samplePath T n) := rfl

theorem measurable_pathCost {T : ℝ} (hT : 0 ≤ T) : Measurable (pathCost T) := by
  have hc : Continuous (fun z : (Path × Path) × ℝ => (z.1.1 z.2 - z.1.2 z.2)^2) := by
    fun_prop
  have hm := hc.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Set.Ioc 0 T))
  have he : pathCost T = fun z : Path × Path =>
      ∫ t in Set.Ioc 0 T, (z.1 t - z.2 t)^2 := by
    funext z
    exact intervalIntegral.integral_of_le hT
  rw [he]
  exact hm.measurable

theorem pathCost_nonneg {T : ℝ} (hT : 0 ≤ T) (z : Path × Path) :
    0 ≤ pathCost T z :=
  intervalIntegral.integral_nonneg hT fun _ _ => sq_nonneg _

theorem measurable_constantPath (x b σ : ℝ) :
    Measurable (fun f : Path => (⟨fun t => x + b * t + σ * f t, by fun_prop⟩ : Path)) := by
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Path × ℝ => x + b * p.2 + σ * p.1 p.2)
  fun_prop

theorem liftGridCoupling (T : ℝ) (n : ℕ) (μ ν : Measure Path)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ρ : Measure ((Fin n → ℝ) × (Fin n → ℝ))) [IsProbabilityMeasure ρ]
    (hfst : ρ.map Prod.fst = gridLaw T n μ) (hsnd : ρ.map Prod.snd = gridLaw T n ν) :
    ∃ γ : Measure (Path × Path), IsProbabilityMeasure γ ∧
      γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
      γ.map (Prod.map (samplePath T n) (samplePath T n)) = ρ := by
  let : StandardBorelSpace Path := standardBorel_path
  exact liftCoupling μ ν _ _ (measurable_samplePath T n) (measurable_samplePath T n)
    ρ hfst hsnd

end MO98887
