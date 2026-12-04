import OMAStatements.S_mo_98887

namespace MO98887

open MeasureTheory OMA.S_mo_98887

noncomputable local instance : MeasurableSpace Path := borel Path

local instance : BorelSpace Path := ⟨rfl⟩

private theorem product_integrable_of_bound {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [SFinite μ] (a b : ℝ)
    (F : A × ℝ → ℝ) (M : ℝ → ℝ) (hF : Measurable F) (hn : ∀ z, 0 ≤ F z)
    (hM : IntegrableOn M (Set.Ioc a b))
    (hf : ∀ t ∈ Set.Ioc a b, Integrable (fun x => F (x,t)) μ)
    (hb : ∀ t ∈ Set.Ioc a b, (∫ x, F (x,t) ∂μ) ≤ M t) :
    Integrable F (μ.prod (volume.restrict (Set.Ioc a b))) := by
  refine (integrable_prod_iff' hF.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact hf t ht
  · have hm := hF.stronglyMeasurable.norm.integral_prod_left' (μ := μ)
    apply Integrable.mono' hM hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    have hpos : 0 ≤ ∫ x, F (x,t) ∂μ := integral_nonneg (fun x => hn (x,t))
    change ‖∫ x, ‖F (x,t)‖ ∂μ‖ ≤ M t
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hn (_,t))]
    rw [abs_of_nonneg hpos]
    exact hb t ht

theorem path_eval_sq_integrable {T C : ℝ} {μ : Measure Path}
    (h : IncrementBound T C μ) (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Integrable (fun f : Path => (f t)^2) μ := by
  have hinc := (h.2 t ht 0 ⟨le_rfl, hT⟩).1
  have hd := (hinc.add h.1).const_mul 2
  apply Integrable.mono' hd
  · exact ((continuous_eval_const t).pow 2).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun f => by
      change ‖(f t)^2‖ ≤ 2 * ((f t - f 0)^2 + (f 0)^2)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f t))]
      nlinarith [sq_nonneg (f t - 2 * f 0)]

theorem path_eval_sq_bound {T C : ℝ} {μ : Measure Path}
    (h : IncrementBound T C μ) (hT : 0 ≤ T) (hC : 0 ≤ C) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    (∫ f : Path, (f t)^2 ∂μ) ≤ 2 * (C*T + ∫ f : Path, (f 0)^2 ∂μ) := by
  obtain ⟨hi, hbound⟩ := h.2 t ht 0 ⟨le_rfl, hT⟩
  have hd := (hi.add h.1).const_mul 2
  calc
    (∫ f : Path, (f t)^2 ∂μ) ≤ ∫ f : Path, 2 * ((f t - f 0)^2 + (f 0)^2) ∂μ := by
      apply integral_mono (path_eval_sq_integrable h hT ht) hd
      intro f
      change (f t)^2 ≤ 2 * ((f t - f 0)^2 + (f 0)^2)
      nlinarith [sq_nonneg (f t - 2 * f 0)]
    _ = 2 * ((∫ f : Path, (f t - f 0)^2 ∂μ) + ∫ f : Path, (f 0)^2 ∂μ) := by
      rw [integral_const_mul, integral_add hi h.1]
    _ ≤ _ := by
      rw [sub_zero, abs_of_nonneg ht.1] at hbound
      gcongr
      exact hbound.trans (mul_le_mul_of_nonneg_left ht.2 hC)

theorem path_eval_time_integrable {T C : ℝ} {μ : Measure Path} [IsProbabilityMeasure μ]
    (h : IncrementBound T C μ) (hT : 0 ≤ T) (hC : 0 ≤ C) :
    Integrable (fun z : Path × ℝ => (z.1 z.2)^2)
      (μ.prod (volume.restrict (Set.Ioc 0 T))) := by
  let M := fun _ : ℝ => 2 * (C*T + ∫ f : Path, (f 0)^2 ∂μ)
  have hc : Continuous (fun z : Path × ℝ => (z.1 z.2)^2) := by fun_prop
  refine product_integrable_of_bound μ 0 T _ M hc.measurable (fun _ => sq_nonneg _)
    continuous_const.integrableOn_Ioc (fun t ht => ?_) (fun t ht => ?_)
  · exact path_eval_sq_integrable h hT ⟨ht.1.le, ht.2⟩
  · exact path_eval_sq_bound h hT hC ⟨ht.1.le, ht.2⟩

theorem path_cost_integral_prod {T C D : ℝ} {μ ν : Measure Path}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IncrementBound T C μ) (hν : IncrementBound T D ν)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (γ : Measure (Path × Path))
    (hfst : γ.map Prod.fst = μ) (hsnd : γ.map Prod.snd = ν) :
    let ω := volume.restrict (Set.Ioc 0 T)
    let F (z : (Path × Path) × ℝ) := (z.1.1 z.2 - z.1.2 z.2)^2
    Integrable F (γ.prod ω) ∧ Integrable (pathCost T) γ ∧
      (∫ z, pathCost T z ∂γ) = ∫ z, F z ∂γ.prod ω := by
  intro ω F
  have : IsProbabilityMeasure γ := by
    constructor
    have hg := congrArg (fun m : Measure Path => m Set.univ) hfst
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
      measure_univ] using hg
  have hleft : Integrable (fun z : (Path × Path) × ℝ => (z.1.1 z.2)^2) (γ.prod ω) := by
    let map := Prod.map (Prod.fst : Path × Path → Path) (id : ℝ → ℝ)
    have hm : Measurable map := measurable_fst.prodMap measurable_id
    have he : (γ.prod ω).map map = μ.prod ω := by
      rw [← Measure.map_prod_map γ ω measurable_fst measurable_id, hfst, Measure.map_id]
    have hi : Integrable (fun z : Path × ℝ => (z.1 z.2)^2) ((γ.prod ω).map map) := by
      rw [he]
      exact path_eval_time_integrable hμ hT hC
    exact hi.comp_measurable hm
  have hright : Integrable (fun z : (Path × Path) × ℝ => (z.1.2 z.2)^2) (γ.prod ω) := by
    let map := Prod.map (Prod.snd : Path × Path → Path) (id : ℝ → ℝ)
    have hm : Measurable map := measurable_snd.prodMap measurable_id
    have he : (γ.prod ω).map map = ν.prod ω := by
      rw [← Measure.map_prod_map γ ω measurable_snd measurable_id, hsnd, Measure.map_id]
    have hi : Integrable (fun z : Path × ℝ => (z.1 z.2)^2) ((γ.prod ω).map map) := by
      rw [he]
      exact path_eval_time_integrable hν hT hD
    exact hi.comp_measurable hm
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hI : Integrable F (γ.prod ω) := by
    apply Integrable.mono' ((hleft.add hright).const_mul 2) hF.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => by
      change ‖(z.1.1 z.2 - z.1.2 z.2)^2‖ ≤ 2 * ((z.1.1 z.2)^2 + (z.1.2 z.2)^2)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (z.1.1 z.2 + z.1.2 z.2)]
  have he : (pathCost T) = fun z => ∫ t, F (z,t) ∂ω := by
    funext z
    exact intervalIntegral.integral_of_le hT
  rw [he]
  exact ⟨hI, hI.integral_prod_left, (integral_prod F hI).symm⟩

theorem cell_error {T C a b : ℝ} {μ : Measure Path} [IsProbabilityMeasure μ]
    (h : IncrementBound T C μ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    let F := fun z : Path × ℝ => (z.1 z.2 - z.1 a)^2
    let ω := volume.restrict (Set.Ioc a b)
    Integrable F (μ.prod ω) ∧ (∫ z, F z ∂μ.prod ω) ≤ C * (b-a)^2 / 2 := by
  intro F ω
  let M := fun t => C * (t-a)
  have hc : Continuous F := by dsimp [F]; fun_prop
  have hm : Continuous M := by dsimp [M]; fun_prop
  have hM : Integrable M ω := hm.integrableOn_Ioc
  have hi (t : ℝ) (ht : t ∈ Set.Ioc a b) :
      Integrable (fun f => F (f,t)) μ ∧ (∫ f, F (f,t) ∂μ) ≤ M t := by
    have hh := h.2 t ⟨ha.trans ht.1.le, ht.2.trans hb⟩ a ⟨ha, hab.trans hb⟩
    simpa only [F, M, abs_of_nonneg (sub_nonneg.mpr ht.1.le)] using hh
  have hI : Integrable F (μ.prod ω) :=
    product_integrable_of_bound μ a b F M hc.measurable (fun _ => sq_nonneg _) hM
      (fun t ht => (hi t ht).1) (fun t ht => (hi t ht).2)
  refine ⟨hI, ?_⟩
  rw [integral_prod_symm F hI]
  calc
    (∫ t, ∫ f, F (f,t) ∂μ ∂ω) ≤ ∫ t, M t ∂ω := by
      apply integral_mono_ae (hI.integral_prod_right) hM
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      exact (hi t ht).2
    _ = _ := by
      change (∫ t in Set.Ioc a b, C * (t-a)) = _
      rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (f := fun t : ℝ => t) (g := fun _ => a)
          (continuous_id.intervalIntegrable a b) (continuous_const.intervalIntegrable a b),
        integral_id, intervalIntegral.integral_const]
      ring

noncomputable def gridTime (T : ℝ) (n i : ℕ) : ℝ := (i : ℝ) * T / n

theorem grid_error {T C : ℝ} {μ : Measure Path} [IsProbabilityMeasure μ]
    (h : IncrementBound T C μ) (hT : 0 ≤ T) {n : ℕ} (hn : 0 < n) :
    let a := gridTime T n
    let F (i : Fin n) (z : Path × ℝ) := (z.1 z.2 - z.1 (a i))^2
    let ω (i : Fin n) := volume.restrict (Set.Ioc (a i) (a (i.val+1)))
    (∀ i, Integrable (F i) (μ.prod (ω i))) ∧
      (∑ i, ∫ z, F i z ∂μ.prod (ω i)) ≤ C*T^2/(2*(n : ℝ)) := by
  intro a F ω
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ha (i : Fin n) : 0 ≤ a i := by
    change 0 ≤ (i.val : ℝ) * T / n
    positivity
  have hstep (i : Fin n) : a (i.val+1) - a i = T/n := by
    simp only [a, gridTime, Nat.cast_add, Nat.cast_one, add_mul, add_div]
    ring
  have hab (i : Fin n) : a i ≤ a (i.val+1) := by
    apply sub_nonneg.mp
    rw [hstep]
    positivity
  have hb (i : Fin n) : a (i.val+1) ≤ T := by
    change ((i.val+1 : ℕ) : ℝ) * T / n ≤ T
    rw [div_le_iff₀ hn']
    have hi : ((i.val+1 : ℕ) : ℝ) ≤ n := by exact_mod_cast i.isLt
    simpa only [mul_comm T (n : ℝ)] using mul_le_mul_of_nonneg_right hi hT
  have hh (i : Fin n) : Integrable (F i) (μ.prod (ω i)) ∧
      (∫ z, F i z ∂μ.prod (ω i)) ≤ C * (T/n)^2 / 2 := by
    simpa only [hstep i] using cell_error h (ha i) (hab i) (hb i)
  refine ⟨fun i => (hh i).1, ?_⟩
  calc
    (∑ i, ∫ z, F i z ∂μ.prod (ω i)) ≤ ∑ _ : Fin n, C * (T/n)^2 / 2 :=
      Finset.sum_le_sum fun i _ => (hh i).2
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

end MO98887
