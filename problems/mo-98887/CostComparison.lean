import OMAStatements.S_mo_98887

namespace MO98887

open MeasureTheory OMA.S_mo_98887
open scoped ENNReal

noncomputable local instance : MeasurableSpace Path := borel Path

local instance : BorelSpace Path := ⟨rfl⟩

private noncomputable def gridCell (T : ℝ) (n i : ℕ) : Measure ℝ :=
  volume.restrict (Set.Ioc (gridTime T n i) (gridTime T n (i+1)))

private theorem gridTime_mono {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    Monotone (gridTime T n) := by
  intro i j hij
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hT) (Nat.cast_nonneg n)

private theorem gridTime_mem {T : ℝ} (hT : 0 ≤ T) {n : ℕ} (hn : 0 < n)
    {i : ℕ} (hi : i ≤ n) : gridTime T n i ∈ Set.Icc 0 T := by
  have hz : gridTime T n 0 = 0 := by simp [gridTime]
  have he : gridTime T n n = T := by
    unfold gridTime
    field_simp
  exact ⟨by simpa only [hz] using gridTime_mono hT n (Nat.zero_le i),
    by simpa only [he] using gridTime_mono hT n hi⟩

private theorem gridCell_mass {T : ℝ} (hT : 0 ≤ T) {n : ℕ} (i : ℕ) :
    (gridCell T n i).real Set.univ = T/n := by
  have ht : gridTime T n (i+1) - gridTime T n i = T/n := by
    simp only [gridTime, Nat.cast_add, Nat.cast_one, add_mul, add_div]
    ring
  simp [gridCell, Measure.real, Real.volume_Ioc, ht, div_nonneg hT (Nat.cast_nonneg n)]

private theorem sum_gridCell_integral {T : ℝ} (hT : 0 ≤ T) {n : ℕ} (hn : 0 < n)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∑ i : Fin n, ∫ t, f t ∂gridCell T n i) = ∫ t in (0 : ℝ)..T, f t := by
  have hj (i : ℕ) : gridTime T n i ≤ gridTime T n (i+1) :=
    gridTime_mono hT n (Nat.le_succ i)
  have he : gridTime T n n = T := by
    unfold gridTime
    field_simp
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := gridTime T n) (n := n) (μ := volume)
    (fun k _ => hf.intervalIntegrable (gridTime T n k) (gridTime T n (k+1)))
  simp only [intervalIntegral.integral_of_le (hj _)] at hsum
  rw [← Fin.sum_univ_eq_sum_range] at hsum
  simpa only [gridCell, he, show gridTime T n 0 = 0 by simp [gridTime],
    ← intervalIntegral.integral_of_le hT] using hsum

private theorem marginal_time_map {a b : ℝ}
    (γ : Measure (Path × Path)) [SFinite γ] (μ : Measure Path) (p : Path × Path → Path)
    (hp : Measurable p) (hmap : γ.map p = μ) :
    (γ.prod (volume.restrict (Set.Ioc a b))).map (Prod.map p id) =
      μ.prod (volume.restrict (Set.Ioc a b)) := by
  rw [← Measure.map_prod_map _ _ hp measurable_id, hmap, Measure.map_id]

private theorem integrable_sq_sub {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {f g : A → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₂ : Integrable (fun x => (f x)^2) μ) (hg₂ : Integrable (fun x => (g x)^2) μ) :
    Integrable (fun x => (f x - g x)^2) μ :=
  ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hf₂).sub
    ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hg₂) |>.integrable_sq

theorem coupling_cost_comparison {T C D : ℝ} {μ ν : Measure Path}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IncrementBound T C μ) (hν : IncrementBound T D ν)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hD : 0 ≤ D) {n : ℕ} (hn : 0 < n)
    (γ : Measure (Path × Path)) [IsProbabilityMeasure γ]
    (hfst : γ.map Prod.fst = μ) (hsnd : γ.map Prod.snd = ν) :
    let G := fun z : Path × Path => gridCost T n (samplePath T n z.1, samplePath T n z.2)
    Integrable G γ ∧
      |Real.sqrt (∫ z, pathCost T z ∂γ) - Real.sqrt (∫ z, G z ∂γ)| ≤
        (Real.sqrt C + Real.sqrt D) * T / Real.sqrt (2*(n : ℝ)) := by
  intro G
  let a := gridTime T n
  let ω (i : Fin n) := gridCell T n i
  let F : Fin n → (Path × Path) × ℝ → ℝ := fun _ z => z.1.1 z.2 - z.1.2 z.2
  let H : Fin n → (Path × Path) × ℝ → ℝ := fun i z => z.1.1 (a i) - z.1.2 (a i)
  let U : Fin n → (Path × Path) × ℝ → ℝ := fun i z => z.1.1 z.2 - z.1.1 (a i)
  let V : Fin n → (Path × Path) × ℝ → ℝ := fun i z => z.1.2 z.2 - z.1.2 (a i)
  let W (i : Fin n) := γ.prod (ω i)
  have hcF (i : Fin n) : Continuous (F i) := by dsimp [F]; fun_prop
  have hcH (i : Fin n) : Continuous (H i) := by dsimp [H]; fun_prop
  have hcU (i : Fin n) : Continuous (U i) := by dsimp [U]; fun_prop
  have hcV (i : Fin n) : Continuous (V i) := by dsimp [V]; fun_prop
  have hF (i : Fin n) : Integrable (fun z => (F i z)^2) (W i) := by
    refine (path_cost_integral_prod hμ hν hT hC hD γ hfst hsnd).1.mono_measure ?_
    apply Measure.prod_mono le_rfl
    apply Measure.restrict_mono
    · exact Set.Ioc_subset_Ioc
        (gridTime_mem hT hn i.isLt.le).1
        (gridTime_mem hT hn (Nat.succ_le_of_lt i.isLt)).2
    · exact le_rfl
  have eval_map (η : Measure Path) (p : Path × Path → Path) (hp : Measurable p)
      (hm : γ.map p = η) {t : ℝ} (hi : Integrable (fun f : Path => (f t)^2) η) :
      Integrable (fun z => ((p z) t)^2) γ :=
    (hm.symm ▸ hi).comp_measurable hp
  have hsample (i : Fin n) : Integrable (fun z : Path × Path =>
      (z.1 (a i) - z.2 (a i))^2) γ := by
    have ht := gridTime_mem hT hn i.isLt.le
    apply integrable_sq_sub
    · exact (continuous_eval_const (a i)).measurable.comp measurable_fst
    · exact (continuous_eval_const (a i)).measurable.comp measurable_snd
    · exact eval_map μ Prod.fst measurable_fst hfst (path_eval_sq_integrable hμ hT ht)
    · exact eval_map ν Prod.snd measurable_snd hsnd (path_eval_sq_integrable hν hT ht)
  have hH (i : Fin n) : Integrable (fun z => (H i z)^2) (W i) := by
    have : IsFiniteMeasure (ω i) := by
      unfold ω gridCell
      infer_instance
    exact (hsample i).comp_fst (ω i)
  have hG : Integrable G γ := by
    exact (integrable_finsetSum _ (fun i _ => hsample i)).const_mul (T/n)
  refine ⟨hG, ?_⟩
  have hU (i : Fin n) : Integrable (fun z => (U i z)^2) (W i) := by
    let P := Prod.map (Prod.fst : Path × Path → Path) (id : ℝ → ℝ)
    have hmap : (W i).map P = μ.prod (ω i) := marginal_time_map γ μ _ measurable_fst hfst
    have hi : Integrable (fun z : Path × ℝ => (z.1 z.2 - z.1 (a i))^2) ((W i).map P) := by
      rw [hmap]
      exact (grid_error hμ hT hn).1 i
    exact hi.comp_measurable (measurable_fst.prodMap measurable_id)
  have hV (i : Fin n) : Integrable (fun z => (V i z)^2) (W i) := by
    let P := Prod.map (Prod.snd : Path × Path → Path) (id : ℝ → ℝ)
    have hmap : (W i).map P = ν.prod (ω i) := marginal_time_map γ ν _ measurable_snd hsnd
    have hi : Integrable (fun z : Path × ℝ => (z.1 z.2 - z.1 (a i))^2) ((W i).map P) := by
      rw [hmap]
      exact (grid_error hν hT hn).1 i
    exact hi.comp_measurable (measurable_snd.prodMap measurable_id)
  have hcmp := cellNorm_compare W F H U V (fun i => (hcF i).measurable)
    (fun i => (hcH i).measurable) (fun i => (hcU i).measurable) (fun i => (hcV i).measurable)
    hF hH hU hV (by intro i z; dsimp [F,H,U,V]; ring)
  have hfub (J : Fin n → (Path × Path) × ℝ → ℝ)
      (hJ : ∀ i, Integrable (fun z => (J i z)^2) (W i)) (i : Fin n) :
      (∫ z, (J i z)^2 ∂W i) = ∫ z, ∫ t, (J i (z,t))^2 ∂ω i ∂γ := by
    have : SFinite (ω i) := by unfold ω gridCell; infer_instance
    exact integral_prod _ (hJ i)
  have hFn : cellNorm W F = Real.sqrt (∫ z, pathCost T z ∂γ) := by
    unfold cellNorm
    congr 1
    simp_rw [hfub F hF]
    rw [← integral_finsetSum]
    · apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z =>
        sum_gridCell_integral hT hn
          (f := fun t => (z.1 t - z.2 t)^2) (by fun_prop)
    · intro i _
      have : SFinite (ω i) := by unfold ω gridCell; infer_instance
      exact (hF i).integral_prod_left
  have hHn : cellNorm W H = Real.sqrt (∫ z, G z ∂γ) := by
    unfold cellNorm
    congr 1
    simp_rw [hfub H hH]
    have hcell (i : Fin n) (z : Path × Path) :
        (∫ t, (H i (z,t))^2 ∂ω i) = (T/n) * (z.1 (a i) - z.2 (a i))^2 := by
      change (∫ _t, (z.1 (a i) - z.2 (a i))^2 ∂ω i) = _
      rw [integral_const, smul_eq_mul, gridCell_mass hT]
    simp_rw [hcell, integral_const_mul, ← Finset.mul_sum]
    rw [← integral_finsetSum _ (fun i _ => hsample i), ← integral_const_mul]
    rfl
  have hUn : cellNorm W U ≤ Real.sqrt (C*T^2/(2*(n : ℝ))) := by
    apply Real.sqrt_le_sqrt
    have hh := (grid_error hμ hT hn).2
    refine le_trans (le_of_eq ?_) hh
    apply Finset.sum_congr rfl
    intro i _
    rw [← marginal_time_map γ μ _ measurable_fst hfst, integral_map
      (measurable_fst.prodMap measurable_id).aemeasurable]
    · rfl
    · exact (by fun_prop : Continuous
        (fun z : Path × ℝ => (z.1 z.2 - z.1 (a i))^2)).aestronglyMeasurable
  have hVn : cellNorm W V ≤ Real.sqrt (D*T^2/(2*(n : ℝ))) := by
    apply Real.sqrt_le_sqrt
    have hh := (grid_error hν hT hn).2
    refine le_trans (le_of_eq ?_) hh
    apply Finset.sum_congr rfl
    intro i _
    rw [← marginal_time_map γ ν _ measurable_snd hsnd, integral_map
      (measurable_snd.prodMap measurable_id).aemeasurable]
    · rfl
    · exact (by fun_prop : Continuous
        (fun z : Path × ℝ => (z.1 z.2 - z.1 (a i))^2)).aestronglyMeasurable
  rw [hFn, hHn] at hcmp
  refine hcmp.trans ((add_le_add hUn hVn).trans_eq ?_)
  rw [Real.sqrt_div (by positivity : 0 ≤ C*T^2), Real.sqrt_div (by positivity : 0 ≤ D*T^2),
    Real.sqrt_mul hC, Real.sqrt_mul hD, Real.sqrt_sq hT, ← add_div, ← add_mul]

end MO98887
