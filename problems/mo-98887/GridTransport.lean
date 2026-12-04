import OMAStatements.S_mo_98887

namespace MO98887

open MeasureTheory OMA.S_mo_98887

noncomputable local instance : MeasurableSpace Path := borel Path

local instance : BorelSpace Path := ⟨rfl⟩

def couplingCosts {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    (cost : X × X → ℝ) : Set ℝ :=
  {c | ∃ γ : Measure (X × X), IsProbabilityMeasure γ ∧
    γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
    Integrable cost γ ∧ c = ∫ z, cost z ∂γ}

theorem couplingCosts_nonneg {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {cost : X × X → ℝ} (h : ∀ z, 0 ≤ cost z) {c : ℝ} (hc : c ∈ couplingCosts μ ν cost) :
    0 ≤ c := by
  obtain ⟨γ, _, _, _, _, rfl⟩ := hc
  exact integral_nonneg h

private theorem le_sqrt_sInf_add {A : Set ℝ} (hne : A.Nonempty)
    (hn : ∀ r ∈ A, 0 ≤ r) {x δ : ℝ} (h : ∀ r ∈ A, x ≤ Real.sqrt r + δ) :
    x ≤ Real.sqrt (sInf A) + δ := by
  by_cases hx : x ≤ δ
  · linarith [Real.sqrt_nonneg (sInf A)]
  have hp : 0 ≤ x - δ := by linarith
  have hh : (x-δ)^2 ≤ sInf A := by
    apply le_csInf hne
    intro r hr
    calc
      (x-δ)^2 ≤ (Real.sqrt r)^2 := by
        have := h r hr
        exact pow_le_pow_left₀ hp (by linarith) 2
      _ = r := Real.sq_sqrt (hn r hr)
  have := Real.sqrt_le_sqrt hh
  rw [Real.sqrt_sq hp] at this
  linarith

theorem grid_transport_error {T C D : ℝ} (μ ν : Measure Path)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hT : 0 < T) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hμ : IncrementBound T C μ) (hν : IncrementBound T D ν)
    (n : ℕ) (hn : 0 < n) :
    |transport μ ν (pathCost T) -
      transport (gridLaw T n μ) (gridLaw T n ν) (gridCost T n)| ≤
        (Real.sqrt C + Real.sqrt D) * T / Real.sqrt (2*(n : ℝ)) := by
  let A := couplingCosts μ ν (pathCost T)
  let B := couplingCosts (gridLaw T n μ) (gridLaw T n ν) (gridCost T n)
  let ε := (Real.sqrt C + Real.sqrt D) * T / Real.sqrt (2*(n : ℝ))
  let p := Prod.map (samplePath T n) (samplePath T n)
  have hp : Measurable p := (measurable_samplePath T n).prodMap (measurable_samplePath T n)
  have hc : Continuous (gridCost T n) := by unfold gridCost; fun_prop
  have hA (r : ℝ) (hr : r ∈ A) : 0 ≤ r := couplingCosts_nonneg (pathCost_nonneg hT.le) hr
  have hB (r : ℝ) (hr : r ∈ B) : 0 ≤ r := by
    apply couplingCosts_nonneg _ hr
    intro z
    unfold gridCost
    positivity
  have hnA : A.Nonempty := by
    have hl : (μ.prod ν).map Prod.fst = μ := by simp
    have hr : (μ.prod ν).map Prod.snd = ν := by simp
    exact ⟨_, μ.prod ν, inferInstance, hl, hr,
      (path_cost_integral_prod hμ hν hT.le hC hD _ hl hr).2.1, rfl⟩
  have transfer (γ : Measure (Path × Path)) [IsProbabilityMeasure γ]
      (hl : γ.map Prod.fst = μ) (hr : γ.map Prod.snd = ν) :
      (∫ z, gridCost T n z ∂γ.map p) ∈ B ∧
      |Real.sqrt (∫ z, pathCost T z ∂γ) -
        Real.sqrt (∫ z, gridCost T n z ∂γ.map p)| ≤ ε := by
    obtain ⟨hi, hcmp⟩ := coupling_cost_comparison hμ hν hT.le hC hD hn γ hl hr
    have : IsProbabilityMeasure (γ.map p) := Measure.isProbabilityMeasure_map hp.aemeasurable
    have hfst : (γ.map p).map Prod.fst = gridLaw T n μ := by
      rw [Measure.map_map measurable_fst hp, gridLaw_eq_map, ← hl,
        Measure.map_map (measurable_samplePath T n) measurable_fst]
      rfl
    have hsnd : (γ.map p).map Prod.snd = gridLaw T n ν := by
      rw [Measure.map_map measurable_snd hp, gridLaw_eq_map, ← hr,
        Measure.map_map (measurable_samplePath T n) measurable_snd]
      rfl
    refine ⟨⟨_, inferInstance, hfst, hsnd,
      (integrable_map_measure hc.aestronglyMeasurable hp.aemeasurable).mpr hi, rfl⟩, ?_⟩
    rw [integral_map hp.aemeasurable hc.aestronglyMeasurable]
    exact hcmp
  have hnB : B.Nonempty := by
    obtain ⟨_, γ, hγ, hl, hr, _, _⟩ := hnA
    exact ⟨_, (transfer γ hl hr).1⟩
  change |Real.sqrt (sInf A) - Real.sqrt (sInf B)| ≤ ε
  rw [abs_sub_le_iff]
  constructor
  · apply sub_le_iff_le_add.mpr
    rw [add_comm ε]
    apply le_sqrt_sInf_add hnB hB
    intro r hr
    obtain ⟨ρ, hρ, hl, hh, _, rfl⟩ := hr
    obtain ⟨γ, hγ, hleft, hright, hgrid⟩ := liftGridCoupling T n μ ν ρ hl hh
    have ha : (∫ z, pathCost T z ∂γ) ∈ A :=
      ⟨γ, hγ, hleft, hright, (path_cost_integral_prod hμ hν hT.le hC hD γ hleft hright).2.1, rfl⟩
    have hc' := (transfer γ hleft hright).2
    change γ.map p = ρ at hgrid
    rw [hgrid] at hc'
    exact (Real.sqrt_le_sqrt (csInf_le ⟨0, hA⟩ ha)).trans
      (by linarith [(abs_sub_le_iff.mp hc').1])
  · apply sub_le_iff_le_add.mpr
    rw [add_comm ε]
    apply le_sqrt_sInf_add hnA hA
    intro r hr
    obtain ⟨γ, hγ, hl, hh, _, rfl⟩ := hr
    obtain ⟨hb, hc'⟩ := transfer γ hl hh
    exact (Real.sqrt_le_sqrt (csInf_le ⟨0, hB⟩ hb)).trans
      (by linarith [(abs_sub_le_iff.mp hc').2])

end MO98887
