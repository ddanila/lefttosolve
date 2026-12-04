import OMAStatements.S_mo_98887

namespace MO98887

open MeasureTheory OMA.S_mo_98887
open scoped ENNReal

noncomputable local instance : MeasurableSpace Path := borel Path

local instance : BorelSpace Path := ⟨rfl⟩

private theorem shifted_sq {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsProbabilityMeasure μ] {f : A → ℝ} (hf : MemLp f 2 μ)
    (hz : ∫ a, f a ∂μ = 0) (m : ℝ) :
    Integrable (fun a => (m + f a)^2) μ ∧
      (∫ a, (m + f a)^2 ∂μ) = m^2 + ∫ a, (f a)^2 ∂μ := by
  have h₁ := hf.integrable (by norm_num)
  have h₂ := hf.integrable_sq
  have he : (fun a => (m + f a)^2) = fun a => m^2 + 2*m*f a + (f a)^2 := by
    funext a
    ring
  rw [he]
  have hl : Integrable (fun a => m^2 + 2*m*f a) μ :=
    (integrable_const _).add (h₁.const_mul _)
  have hc : Integrable (fun a => (2*m)*f a) μ := h₁.const_mul _
  refine ⟨hl.add h₂, ?_⟩
  rw [integral_add hl h₂, integral_add (f := fun _ => m^2) (integrable_const _) hc,
    integral_const_mul, hz]
  simp

private theorem centered_difference_bounds {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsProbabilityMeasure μ] {u v : A → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (hu₀ : ∫ z, u z ∂μ = 0) (hv₀ : ∫ z, v z ∂μ = 0)
    {t σ τ : ℝ} (ht : 0 ≤ t) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    (hu₂ : (∫ z, (u z)^2 ∂μ) = σ^2*t) (hv₂ : (∫ z, (v z)^2 ∂μ) = τ^2*t)
    (m : ℝ) :
    Integrable (fun z => (m + (u z - v z))^2) μ ∧
      m^2+(σ-τ)^2*t ≤ (∫ z, (m + (u z - v z))^2 ∂μ) ∧
      (∫ z, (m + (u z - v z))^2 ∂μ) ≤ m^2+(σ+τ)^2*t := by
  have hz : (∫ z, (u-v) z ∂μ) = 0 := by
    change (∫ z, u z - v z ∂μ) = 0
    rw [integral_sub (hu.integrable (by norm_num)) (hv.integrable (by norm_num)), hu₀,hv₀, sub_zero]
  let U := hu.toLp u
  let V := hv.toLp v
  have hU : ‖U‖ = σ * Real.sqrt t := by
    rw [norm_toLp_two hu, hu₂, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hσ]
  have hV : ‖V‖ = τ * Real.sqrt t := by
    rw [norm_toLp_two hv, hv₂, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hτ]
  have hdiff : ‖U-V‖^2 = ∫ z, (u z - v z)^2 ∂μ := by
    rw [← MemLp.toLp_sub, norm_toLp_two, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]
    rfl
  have hlo : |σ-τ| * Real.sqrt t ≤ ‖U-V‖ := by
    have hh := abs_norm_sub_norm_le U V
    rw [hU, hV, ← sub_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hh
    exact hh
  have hhi : ‖U-V‖ ≤ (σ+τ) * Real.sqrt t := by
    have hh := norm_sub_le U V
    rw [hU,hV, ← add_mul] at hh
    exact hh
  obtain ⟨hi, he⟩ := shifted_sq (hu.sub hv) hz m
  simp only [Pi.sub_apply] at he
  refine ⟨hi, ?_, ?_⟩
  · rw [he, ← hdiff]
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ |σ-τ| * Real.sqrt t) hlo 2
    rw [mul_pow, sq_abs, Real.sq_sqrt ht] at hh
    linarith
  · rw [he, ← hdiff]
    have hh := pow_le_pow_left₀ (norm_nonneg _) hhi 2
    rw [mul_pow, Real.sq_sqrt ht] at hh
    linarith

private noncomputable def affinePath (x b σ : ℝ) (f : Path) : Path :=
  ⟨fun t => x + b*t + σ*f t, by fun_prop⟩

private theorem centered_eval_moments {A : Type*} [MeasurableSpace A]
    (γ : Measure A) (W : Measure Path) (p : A → Path) (hp : Measurable p)
    (x b σ t : ℝ) (hmap : γ.map p = constantLaw W x b σ)
    (hi : Integrable (fun f : Path => (f t)^2) W)
    (hmean : (∫ f : Path, f t ∂W) = 0)
    (hsq : (∫ f : Path, (f t)^2 ∂W) = t) :
    let u := fun z => p z t - (x+b*t)
    MemLp u 2 γ ∧ (∫ z, u z ∂γ) = 0 ∧ (∫ z, (u z)^2 ∂γ) = σ^2*t := by
  intro u
  let e (f : Path) := f t - (x+b*t)
  have he : Measurable e := (continuous_eval_const t).measurable.sub_const _
  have hu : Measurable u := he.comp hp
  have ha : Measurable (affinePath x b σ) := measurable_constantPath _ _ _
  have heq : e ∘ affinePath x b σ = fun f : Path => σ * f t := by
    funext f
    dsimp [e, affinePath]
    ring
  have hpush : γ.map u = W.map (fun f : Path => σ*f t) := by
    change γ.map (e ∘ p) = _
    rw [← Measure.map_map he hp, hmap]
    change (W.map (affinePath x b σ)).map e = _
    rw [Measure.map_map he ha, heq]
  have hscale : Measurable (fun f : Path => σ*f t) :=
    measurable_const.mul (continuous_eval_const t).measurable
  have hsq' : Integrable (fun f : Path => (σ*f t)^2) W := by
    simpa only [mul_pow] using hi.const_mul (σ^2)
  have hid : MemLp (id : ℝ → ℝ) 2 (γ.map u) := by
    rw [hpush]
    apply (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    exact (integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable
      hscale.aemeasurable).mpr hsq'
  refine ⟨hid.comp_of_map hu.aemeasurable, ?_, ?_⟩
  · change (∫ z, id (u z) ∂γ) = 0
    rw [← integral_map hu.aemeasurable measurable_id.aestronglyMeasurable, hpush,
      integral_map hscale.aemeasurable measurable_id.aestronglyMeasurable]
    change (∫ f : Path, σ*f t ∂W) = 0
    rw [integral_const_mul, hmean, mul_zero]
  · have hm : Measurable (fun r : ℝ => r^2) := measurable_id.pow_const 2
    rw [← integral_map hu.aemeasurable hm.aestronglyMeasurable, hpush,
      integral_map hscale.aemeasurable hm.aestronglyMeasurable]
    simp only [mul_pow, integral_const_mul, hsq]

theorem constant_transport_formula (T : ℝ) (W : Measure Path) [IsProbabilityMeasure W]
    (hT : 0 < T)
    (hW : ∀ t ∈ Set.Icc 0 T, Integrable (fun f : Path => (f t)^2) W ∧
      (∫ f : Path, f t ∂W) = 0 ∧ (∫ f : Path, (f t)^2 ∂W) = t)
    (x y b c σ τ : ℝ) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) :
    transport (constantLaw W x b σ) (constantLaw W y c τ) (pathCost T) =
      Real.sqrt (∫ t in (0 : ℝ)..T, ((x-y)+(b-c)*t)^2 + (σ-τ)^2*t) := by
  let μ := constantLaw W x b σ
  let ν := constantLaw W y c τ
  let m := fun t => (x-y)+(b-c)*t
  let L := fun t => (m t)^2 + (σ-τ)^2*t
  let M := fun t => (m t)^2 + (σ+τ)^2*t
  let ω := volume.restrict (Set.Ioc 0 T)
  let F : (Path × Path) × ℝ → ℝ := fun z => (z.1.1 z.2 - z.1.2 z.2)^2
  have hcF : Continuous F := by dsimp [F]; fun_prop
  have hcL : Continuous L := by dsimp [L,m]; fun_prop
  have hcM : Continuous M := by dsimp [M,m]; fun_prop
  have hγcost (γ : Measure (Path × Path)) [IsProbabilityMeasure γ]
      (hl : γ.map Prod.fst = μ) (hr : γ.map Prod.snd = ν) :
      Integrable (pathCost T) γ ∧
        (∫ z, pathCost T z ∂γ) = ∫ t, ∫ z, F (z,t) ∂γ ∂ω ∧
        (∫ t, L t ∂ω) ≤ ∫ z, pathCost T z ∂γ := by
    have hpoint (t : ℝ) (ht : t ∈ Set.Ioc 0 T) :
        Integrable (fun z => F (z,t)) γ ∧ L t ≤ (∫ z, F (z,t) ∂γ) ∧
          (∫ z, F (z,t) ∂γ) ≤ M t := by
      obtain ⟨hi, hm, hs⟩ := hW t ⟨ht.1.le, ht.2⟩
      obtain ⟨hu, hu₀, hu₂⟩ := centered_eval_moments γ W Prod.fst measurable_fst
        x b σ t hl hi hm hs
      obtain ⟨hv, hv₀, hv₂⟩ := centered_eval_moments γ W Prod.snd measurable_snd
        y c τ t hr hi hm hs
      let u := fun z : Path × Path => z.1 t - (x+b*t)
      let v := fun z : Path × Path => z.2 t - (y+c*t)
      have hh := centered_difference_bounds (u := u) (v := v) hu hv hu₀ hv₀
        ht.1.le hσ hτ hu₂ hv₂ (m t)
      have he : (fun z => (m t + (u z - v z))^2) = fun z => F (z,t) := by
        funext z
        dsimp [m,u,v,F]
        ring
      rw [he] at hh
      exact hh
    have hI : Integrable F (γ.prod ω) :=
      product_integrable_of_bound γ 0 T F M hcF.measurable (fun _ => sq_nonneg _)
        hcM.integrableOn_Ioc (fun t ht => (hpoint t ht).1) (fun t ht => (hpoint t ht).2.2)
    have hcost : pathCost T = fun z => ∫ t, F (z,t) ∂ω := by
      funext z
      exact intervalIntegral.integral_of_le hT.le
    have hformula : (∫ z, pathCost T z ∂γ) = ∫ t, ∫ z, F (z,t) ∂γ ∂ω := by
      rw [hcost, ← integral_prod F hI, integral_prod_symm F hI]
    refine ⟨hcost.symm ▸ hI.integral_prod_left, hformula, ?_⟩
    rw [hformula]
    apply integral_mono_ae hcL.integrableOn_Ioc hI.integral_prod_right
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact (hpoint t ht).2.1
  let P := fun f : Path => (affinePath x b σ f, affinePath y c τ f)
  have hP : Measurable P := (measurable_constantPath x b σ).prodMk (measurable_constantPath y c τ)
  let γ := W.map P
  have : IsProbabilityMeasure γ := Measure.isProbabilityMeasure_map hP.aemeasurable
  have hl : γ.map Prod.fst = μ := by
    rw [Measure.map_map measurable_fst hP]
    rfl
  have hr : γ.map Prod.snd = ν := by
    rw [Measure.map_map measurable_snd hP]
    rfl
  have hsync : (∫ z, pathCost T z ∂γ) = ∫ t, L t ∂ω := by
    rw [(hγcost γ hl hr).2.1]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    obtain ⟨hi, hmean, hsq⟩ := hW t ⟨ht.1.le, ht.2⟩
    have hft : Continuous (fun z : Path × Path => F (z,t)) := hcF.comp (continuous_id.prodMk continuous_const)
    rw [integral_map hP.aemeasurable hft.aestronglyMeasurable]
    let q := fun f : Path => (σ-τ)*f t
    have hq : Measurable q := measurable_const.mul (continuous_eval_const t).measurable
    have hq₂ : Integrable (fun f => (q f)^2) W := by
      simpa only [q, mul_pow] using hi.const_mul ((σ-τ)^2)
    have hq₀ : (∫ f, q f ∂W) = 0 := by
      change (∫ f : Path, (σ-τ)*f t ∂W) = 0
      rw [integral_const_mul, hmean, mul_zero]
    have he : (fun f => F (P f,t)) = fun f => (m t + q f)^2 := by
      funext f
      dsimp [P, F, affinePath, m, q]
      ring
    rw [he, (shifted_sq ((memLp_two_iff_integrable_sq hq.aestronglyMeasurable).mpr hq₂)
      hq₀ (m t)).2]
    simp only [q, mul_pow, integral_const_mul, hsq, L]
  let S := couplingCosts μ ν (pathCost T)
  have hS : (∫ t, L t ∂ω) ∈ S :=
    ⟨γ, inferInstance, hl, hr, (hγcost γ hl hr).1, hsync.symm⟩
  have hlow : ∀ r ∈ S, (∫ t, L t ∂ω) ≤ r := by
    intro r hr
    obtain ⟨η, hη, hleft, hright, _, rfl⟩ := hr
    exact (hγcost η hleft hright).2.2
  have he : sInf S = ∫ t, L t ∂ω :=
    le_antisymm (csInf_le ⟨_, hlow⟩ hS) (le_csInf ⟨_, hS⟩ hlow)
  change Real.sqrt (sInf S) = Real.sqrt (∫ t in (0 : ℝ)..T, L t)
  rw [he, intervalIntegral.integral_of_le hT.le]

end MO98887

theorem OMA.solution : type_of% @OMA.S_mo_98887.main :=
  ⟨fun _ _ _ μ ν _ _ hT hC hD hμ hν n hn =>
      MO98887.grid_transport_error μ ν hT hC hD hμ hν n hn,
    fun T W _ hT hW => MO98887.constant_transport_formula T W hT hW⟩
