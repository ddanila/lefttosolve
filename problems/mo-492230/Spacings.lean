import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.BigOperators.Group.Finset.Interval

namespace MO492230

open MeasureTheory Set Finset
open scoped ENNReal

private def prefixMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => if j ≤ i then 1 else 0

private theorem det_prefixMatrix (d : ℕ) : (prefixMatrix d).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [prefixMatrix]
  · intro i j hij
    change i < j at hij
    simp [prefixMatrix, not_le.mpr hij]

private noncomputable def prefixEquiv (d : ℕ) : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
  (prefixMatrix d).toLinearEquiv' (Matrix.invertibleOfIsUnitDet (prefixMatrix d) (by rw [det_prefixMatrix]; exact isUnit_one))

theorem prefixEquiv_apply {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    prefixEquiv d x i = ∑ j ∈ univ.filter (fun j => j ≤ i), x j := by
  change ((prefixMatrix d).mulVec x) i = _
  rw [Matrix.mulVec, dotProduct, sum_filter]
  apply sum_congr rfl
  intro j _
  by_cases hj : j ≤ i <;> simp [prefixMatrix, hj]

private theorem prefixEquiv_zero {m : ℕ} (x : Fin (m+1) → ℝ) :
    prefixEquiv (m+1) x 0 = x 0 := by
  rw [prefixEquiv_apply]
  have h : univ.filter (fun j : Fin (m+1) => j ≤ 0) = {0} := by
    ext j
    simp
  rw [h, sum_singleton]

private theorem prefixEquiv_last {m : ℕ} (x : Fin (m+1) → ℝ) :
    prefixEquiv (m+1) x (Fin.last m) = ∑ j, x j := by
  simp [prefixEquiv_apply, Fin.le_last]

private theorem prefixEquiv_step {m : ℕ} (x : Fin (m+1) → ℝ) (i : Fin m) :
    prefixEquiv (m+1) x i.succ = prefixEquiv (m+1) x i.castSucc + x i.succ := by
  rw [prefixEquiv_apply, prefixEquiv_apply]
  have he : univ.filter (fun j : Fin (m+1) => j ≤ i.succ) =
      insert i.succ (univ.filter (fun j => j ≤ i.castSucc)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hj
      by_cases he : j = i.succ
      · exact Or.inl he
      · right
        have hlt : j < i.succ := lt_of_le_of_ne hj he
        change j.val ≤ i.val
        change j.val < i.val + 1 at hlt
        omega
    · rintro (rfl | h)
      · exact le_rfl
      · exact h.trans (by change i.val ≤ i.val + 1; omega)
  rw [he, sum_insert]
  · exact add_comm _ _
  · simp

private def positiveEnergies (m : ℕ) : Set (Fin (m+1) → ℝ) :=
  {x | ∀ i, 0 < x i}

private def cumulativeCone (m : ℕ) : Set (Fin (m+1) → ℝ) :=
  {y | 0 < y 0 ∧ StrictMono y}

theorem prefixEquiv_image_positive (m : ℕ) :
    prefixEquiv (m+1) '' positiveEnergies m = cumulativeCone m := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨by rw [prefixEquiv_zero]; exact hx 0, ?_⟩
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    rw [prefixEquiv_step]
    exact lt_add_of_pos_right _ (hx i.succ)
  · intro hy
    let x := (prefixEquiv (m+1)).symm y
    have he : prefixEquiv (m+1) x = y := (prefixEquiv (m+1)).apply_symm_apply _
    refine ⟨x, ?_, he⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h := (congrFun he 0)
      rw [prefixEquiv_zero] at h
      rw [h]
      exact hy.1
    · have h := prefixEquiv_step x j
      rw [he] at h
      have hh := hy.2 (show j.castSucc < j.succ by change j.val < j.val+1; omega)
      linarith

private theorem measurableSet_positiveEnergies (m : ℕ) : MeasurableSet (positiveEnergies m) := by
  have he : positiveEnergies m = ⋂ i : Fin (m+1),
      (fun x : Fin (m+1) → ℝ => x i) ⁻¹' Ioi 0 := by
    ext x
    simp [positiveEnergies]
  rw [he]
  exact MeasurableSet.iInter fun i => measurable_pi_apply i measurableSet_Ioi

theorem lintegral_cumulativeCone (m : ℕ) (f : (Fin (m+1) → ℝ) → ℝ≥0∞) :
    (∫⁻ y in cumulativeCone m, f y) =
      ∫⁻ x in positiveEnergies m, f (prefixEquiv (m+1) x) := by
  let L : (Fin (m+1) → ℝ) →L[ℝ] (Fin (m+1) → ℝ) :=
    (prefixEquiv (m+1)).toLinearMap.toContinuousLinearMap
  have hder (x : Fin (m+1) → ℝ) (hx : x ∈ positiveEnergies m) :
      HasFDerivWithinAt (prefixEquiv (m+1)) L (positiveEnergies m) x :=
    L.hasFDerivAt.hasFDerivWithinAt
  have hd : L.det = 1 := by
    change LinearMap.det (prefixMatrix (m+1)).toLin' = 1
    rw [LinearMap.det_toLin', det_prefixMatrix]
  rw [← prefixEquiv_image_positive,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_positiveEnergies m) hder
      (prefixEquiv (m+1)).injective.injOn]
  simp [hd]

/-- The order chamber, before adjoining the fixed boundary cuts. -/
def cutChamber (m : ℕ) (r : ℝ) : Set (Fin m → ℝ) :=
  {u | (∀ i, u i ∈ Ioo 0 r) ∧ StrictMono u}

theorem measurableSet_cutChamber (m : ℕ) (r : ℝ) : MeasurableSet (cutChamber m r) := by
  have he : cutChamber m r =
      (⋂ i : Fin m, (fun u : Fin m → ℝ => u i) ⁻¹' Ioo 0 r) ∩
        (⋂ i : Fin m, ⋂ j : Fin m, ⋂ _ : i < j, {u | u i < u j}) := by
    ext u
    simp [cutChamber, StrictMono]
  rw [he]
  refine (MeasurableSet.iInter fun i => measurable_pi_apply i measurableSet_Ioo).inter ?_
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

theorem snoc_mem_cumulativeCone {m : ℕ} (u : Fin m → ℝ) (r : ℝ) :
    Fin.snoc u r ∈ cumulativeCone m ↔ 0 < r ∧ u ∈ cutChamber m r := by
  constructor
  · intro h
    obtain ⟨h0, hmono⟩ := h
    have hpos (i : Fin (m+1)) : 0 < (Fin.snoc u r : Fin (m+1) → ℝ) i :=
      h0.trans_le (hmono.monotone (Fin.zero_le _))
    refine ⟨by simpa using hpos (Fin.last m), ⟨fun i => ?_, ?_⟩⟩
    · exact ⟨by simpa using hpos i.castSucc,
        by simpa using hmono (Fin.castSucc_lt_last i)⟩
    · intro i j hij
      simpa using hmono (show i.castSucc < j.castSucc from hij)
  · rintro ⟨hr, hpos, hm⟩
    have hpositive (i : Fin (m+1)) : 0 < (Fin.snoc u r : Fin (m+1) → ℝ) i := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hr
      · simpa using (hpos j).1
    refine ⟨hpositive 0, ?_⟩
    intro i j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · refine Fin.lastCases ?_ (fun l _ => ?_) i
      · exact fun h => (lt_irrefl _ h).elim
      · simpa using (hpos l).2
    · refine Fin.lastCases ?_ (fun l h => ?_) i
      · intro h
        exact (not_lt_of_ge (Fin.le_last _) h).elim
      · simpa using hm (show l < k from h)

private theorem smul_image_cutChamber {m : ℕ} {r : ℝ} (hr : 0 < r) :
    (fun u : Fin m → ℝ => r • u) '' cutChamber m 1 = cutChamber m r := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨hpos, hmono⟩ := hu
    refine ⟨fun i => ⟨mul_pos hr (hpos i).1, ?_⟩, ?_⟩
    · simpa only [Pi.smul_apply, smul_eq_mul, mul_one] using
        mul_lt_mul_of_pos_left (hpos i).2 hr
    · intro i j hij
      exact mul_lt_mul_of_pos_left (hmono hij) hr
  · rintro ⟨hpos, hmono⟩
    refine ⟨r⁻¹ • y, ⟨fun i => ⟨mul_pos (inv_pos.mpr hr) (hpos i).1, ?_⟩, ?_⟩, ?_⟩
    · simpa only [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hr.ne'] using
        mul_lt_mul_of_pos_left (hpos i).2 (inv_pos.mpr hr)
    · intro i j hij
      exact mul_lt_mul_of_pos_left (hmono hij) (inv_pos.mpr hr)
    · change r • (r⁻¹ • y) = y
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

/-- At fixed total energy r, the m internal cumulative energies scale by r,
with Jacobian factor r^m. -/
theorem lintegral_cutChamber_scale {m : ℕ} {r : ℝ} (hr : 0 < r)
    (f : (Fin m → ℝ) → ℝ≥0∞) :
    (∫⁻ y in cutChamber m r, f y) =
      ∫⁻ u in cutChamber m 1, ENNReal.ofReal (r^m) * f (r • u) := by
  let L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := r • ContinuousLinearMap.id ℝ _
  have hder (x : Fin m → ℝ) (hx : x ∈ cutChamber m 1) :
      HasFDerivWithinAt (fun u : Fin m → ℝ => r • u) L (cutChamber m 1) x :=
    L.hasFDerivAt.hasFDerivWithinAt
  have hinj : Function.Injective (fun u : Fin m → ℝ => r • u) :=
    smul_right_injective (Fin m → ℝ) hr.ne'
  have hd : L.det = r^m := by
    change LinearMap.det (r • (LinearMap.id : (Fin m → ℝ) →ₗ[ℝ] _)) = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    simp
  rw [← smul_image_cutChamber hr,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_cutChamber m 1)
      hder hinj.injOn]
  simp [hd, abs_of_nonneg (pow_nonneg hr.le _)]

private theorem measurableSet_cumulativeCone (m : ℕ) : MeasurableSet (cumulativeCone m) := by
  have he : cumulativeCone m = ((fun y : Fin (m+1) → ℝ => y 0) ⁻¹' Ioi 0) ∩
      (⋂ i : Fin (m+1), ⋂ j : Fin (m+1), ⋂ _ : i < j, {y | y i < y j}) := by
    ext z
    simp [cumulativeCone, StrictMono]
  rw [he]
  refine (measurable_pi_apply 0 measurableSet_Ioi).inter ?_
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

private theorem lintegral_cumulativeCone_slices (m : ℕ)
    (f : (Fin (m+1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y in cumulativeCone m, f y) =
      ∫⁻ r in Ioi 0, ∫⁻ u in cutChamber m r, f (Fin.snoc u r) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) (Fin.last m)).symm
  have he : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) (Fin.last m)).symm _
  have hes (p : ℝ × (Fin m → ℝ)) : e p = Fin.snoc p.2 p.1 := by
    simp [e, Fin.insertNthEquiv]
  let g := (cumulativeCone m).indicator f
  have hg : Measurable g := hf.indicator (measurableSet_cumulativeCone m)
  rw [← lintegral_indicator (measurableSet_cumulativeCone m), ← he.lintegral_comp hg]
  rw [lintegral_prod (fun p => g (e p)) (hg.comp he.measurable).aemeasurable]
  rw [← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro r
  by_cases hr : 0 < r
  · rw [indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr), ← lintegral_indicator (measurableSet_cutChamber m r)]
    apply lintegral_congr
    intro u
    rw [hes]
    change (cumulativeCone m).indicator f (Fin.snoc u r) = _
    by_cases hu : u ∈ cutChamber m r
    · rw [indicator_of_mem ((snoc_mem_cumulativeCone u r).mpr ⟨hr, hu⟩),
        indicator_of_mem hu]
    · rw [indicator_of_notMem (fun h => hu ((snoc_mem_cumulativeCone u r).mp h).2),
        indicator_of_notMem hu]
  · rw [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr)]
    calc
      _ = ∫⁻ _ : Fin m → ℝ, (0 : ℝ≥0∞) := by
        apply lintegral_congr
        intro u
        rw [hes]
        exact indicator_of_notMem (fun h => hr ((snoc_mem_cumulativeCone u r).mp h).1) _
      _ = _ := lintegral_zero

private noncomputable def relativeCuts {m : ℕ} (y : Fin (m+1) → ℝ) : Fin m → ℝ :=
  fun i => y i.castSucc / y (Fin.last m)

/-- The normalized cumulative cuts have constant density on the order chamber
for any density in the original positive orthant depending only on the total. -/
theorem lintegral_relativeCuts (m : ℕ) (w : ℝ → ℝ≥0∞) (hw : Measurable w)
    (f : (Fin m → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in positiveEnergies m, w (∑ j, x j) * f (relativeCuts (prefixEquiv (m+1) x))) =
      (∫⁻ r in Ioi 0, ENNReal.ofReal (r^m) * w r) *
        (∫⁻ u in cutChamber m 1, f u) := by
  let g := fun y : Fin (m+1) → ℝ => w (y (Fin.last m)) * f (relativeCuts y)
  have hg : Measurable g := by
    apply (hw.comp (measurable_pi_apply _)).mul
    exact hf.comp (measurable_pi_lambda _ fun i =>
      (measurable_pi_apply i.castSucc).div (measurable_pi_apply (Fin.last m)))
  calc
    _ = ∫⁻ y in cumulativeCone m, g y := by
      rw [lintegral_cumulativeCone]
      apply setLIntegral_congr_fun (measurableSet_positiveEnergies m)
      intro x _
      dsimp only [g]
      rw [prefixEquiv_last]
    _ = ∫⁻ r in Ioi 0, ∫⁻ u in cutChamber m r, g (Fin.snoc u r) :=
      lintegral_cumulativeCone_slices m g hg
    _ = ∫⁻ r in Ioi 0, (ENNReal.ofReal (r^m) * w r) *
          (∫⁻ u in cutChamber m 1, f u) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro r hr
      have hr' : 0 < r := hr
      dsimp only
      rw [lintegral_cutChamber_scale hr']
      rw [← lintegral_const_mul _ hf]
      apply lintegral_congr
      intro u
      dsimp only [g]
      rw [Fin.snoc_last, mul_assoc]
      have he : relativeCuts (Fin.snoc (r • u) r) = u := by
        funext i
        simp [relativeCuts, mul_div_cancel_left₀ _ hr'.ne']
      rw [he]
    _ = _ := lintegral_mul_const _
      (show Measurable (fun r : ℝ => ENNReal.ofReal (r^m) * w r) from
        ((measurable_id.pow_const _).ennreal_ofReal).mul hw)

/-- Product integrals for a finite collection of nonnegative measurable functions. -/
private theorem lintegral_piFactors {m : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (f : Fin m → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i, f i (x i) ∂Measure.pi (fun _ : Fin m => μ)) =
      ∏ i, ∫⁻ t, f i t ∂μ := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0).symm
    have he : MeasurePreserving e (μ.prod (Measure.pi fun _ : Fin m => μ))
        (Measure.pi fun _ : Fin (m+1) => μ) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => μ) 0).symm _
    rw [← he.lintegral_comp_emb e.measurableEmbedding (fun x => ∏ i, f i (x i))]
    have hs (p : ℝ × (Fin m → ℝ)) :
        (∏ i, f i (e p i)) = f 0 p.1 * ∏ i : Fin m, f i.succ (p.2 i) := by
      rw [Fin.prod_univ_succ]
      simp [e, Fin.insertNthEquiv]
    simp_rw [hs]
    have hprod : Measurable (fun x : Fin m → ℝ => ∏ i : Fin m, f i.succ (x i)) :=
      Finset.measurable_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)
    have hF : Measurable (fun p : ℝ × (Fin m → ℝ) => f 0 p.1 * ∏ i, f i.succ (p.2 i)) :=
      ((hf 0).comp measurable_fst).mul (hprod.comp measurable_snd)
    rw [lintegral_prod _ hF.aemeasurable]
    simp_rw [lintegral_const_mul _ hprod, ih (fun i => f i.succ) (fun i => hf i.succ)]
    rw [lintegral_mul_const _ (hf 0), Fin.prod_univ_succ]

/-- The product density of a finite sample from a common scalar measure. -/
theorem pi_withDensity_fin (m : ℕ) (μ : Measure ℝ) [SigmaFinite μ]
    (w : ℝ → ℝ≥0∞) (hw : Measurable w) [SigmaFinite (μ.withDensity w)] :
    (Measure.pi fun _ : Fin m => μ.withDensity w) =
      (Measure.pi fun _ : Fin m => μ).withDensity (fun x => ∏ i, w (x i)) := by
  apply Measure.pi_eq
  intro s hs
  have he (x : Fin m → ℝ) : (Set.univ.pi s).indicator (fun y => ∏ i, w (y i)) x =
      ∏ i, (s i).indicator w (x i) := by
    by_cases h : x ∈ Set.univ.pi s
    · rw [indicator_of_mem h]
      apply Finset.prod_congr rfl
      intro i _
      rw [indicator_of_mem (Set.mem_univ_pi.mp h i)]
    · rw [indicator_of_notMem h]
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by
        simpa only [Set.mem_univ_pi, not_forall] using h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)]
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [he, lintegral_piFactors μ _ (fun i => hw.indicator (hs i)),
    lintegral_indicator (hs _), ← withDensity_apply _ (hs _)]

open ProbabilityTheory

noncomputable def normalizedExpCuts {m : ℕ} (x : Fin (m+1) → ℝ) : Fin m → ℝ :=
  relativeCuts (prefixEquiv (m+1) x)

theorem measurable_normalizedExpCuts {m : ℕ} : Measurable (@normalizedExpCuts m) := by
  let L : (Fin (m+1) → ℝ) →L[ℝ] (Fin (m+1) → ℝ) :=
    (prefixEquiv (m+1)).toLinearMap.toContinuousLinearMap
  apply measurable_pi_lambda
  intro i
  exact ((measurable_pi_apply i.castSucc).comp L.continuous.measurable).div
    ((measurable_pi_apply (Fin.last m)).comp L.continuous.measurable)

private theorem exp_product_density (m : ℕ) :
    (Measure.pi fun _ : Fin (m+1) => expMeasure 1) =
      (volume.restrict (positiveEnergies m)).withDensity
        (fun x => ENNReal.ofReal (Real.exp (-(∑ j, x j)))) := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let w := fun r : ℝ => ENNReal.ofReal (Real.exp (-r))
  have hw : Measurable w := by unfold w; fun_prop
  have : SigmaFinite (ν.withDensity w) := SigmaFinite.withDensity_of_ne_top'
    (fun _ => ENNReal.ofReal_ne_top)
  have he : expMeasure 1 = ν.withDensity w := exp_one_density_positive
  simp_rw [he]
  rw [pi_withDensity_fin _ ν w hw]
  have hν : (Measure.pi fun _ : Fin (m+1) => ν) = volume.restrict (positiveEnergies m) := by
    change (Measure.pi fun _ : Fin (m+1) => volume.restrict (Ioi 0)) = _
    rw [← Measure.restrict_pi_pi (fun _ : Fin (m+1) => (volume : Measure ℝ))]
    congr 1
    ext x
    simp [positiveEnergies]
  rw [hν]
  congr 1
  funext x
  change (∏ j, ENNReal.ofReal (Real.exp (-x j))) = _
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
    Finset.sum_neg_distrib]

private theorem radial_factor (m : ℕ) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r^m) * ENNReal.ofReal (Real.exp (-r))) =
      (m.factorial : ℝ≥0∞) := by
  have hi : IntegrableOn (fun r : ℝ => r^m * Real.exp (-r)) (Ioi 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := (m : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) m])
        zero_lt_one)
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun r => r^m * Real.exp (-r)) :=
    (ae_restrict_mem measurableSet_Ioi).mono (fun r hr =>
      mul_nonneg (pow_nonneg (le_of_lt hr) _) (Real.exp_pos _).le)
  calc
    _ = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r^m * Real.exp (-r)) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro r hr
      exact (ENNReal.ofReal_mul (pow_nonneg (le_of_lt hr) _) ).symm
    _ = ENNReal.ofReal (∫ r in Ioi (0 : ℝ), r^m * Real.exp (-r)) :=
      (ofReal_integral_eq_lintegral_ofReal hi hnonneg).symm
    _ = _ := by
      have hh := Real.integral_rpow_mul_exp_neg_mul_Ioi
        (a := (m : ℝ)+1) (r := 1) (by positivity) zero_lt_one
      simp only [add_sub_cancel_right, Real.rpow_natCast, one_mul, div_one, Real.one_rpow, one_mul,
        Real.Gamma_nat_eq_factorial] at hh
      rw [hh, ENNReal.ofReal_natCast]

/-- Normalized cumulative exponential cuts have factorial times Lebesgue
measure on the strict ordering chamber. -/
theorem normalizedExpCuts_law (m : ℕ) :
    (Measure.pi fun _ : Fin (m+1) => expMeasure 1).map normalizedExpCuts =
      (m.factorial : ℝ≥0∞) • volume.restrict (cutChamber m 1) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hg : Measurable (fun x : Fin (m+1) → ℝ => f (normalizedExpCuts x)) :=
    hf.comp measurable_normalizedExpCuts
  have hd : Measurable (fun x : Fin (m+1) → ℝ =>
      ENNReal.ofReal (Real.exp (-(∑ j, x j)))) := by fun_prop
  rw [lintegral_map hf measurable_normalizedExpCuts, exp_product_density,
    lintegral_withDensity_eq_lintegral_mul _ hd hg, lintegral_smul_measure]
  change (∫⁻ x in positiveEnergies m, ENNReal.ofReal (Real.exp (-(∑ j, x j))) *
      f (relativeCuts (prefixEquiv (m+1) x))) = _
  rw [lintegral_relativeCuts m (fun r => ENNReal.ofReal (Real.exp (-r))) (by fun_prop) f hf,
    radial_factor]
  rfl

end MO492230
