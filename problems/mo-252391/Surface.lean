import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Complex.Basic

open Function
open scoped NNReal

namespace Mo252391

/-- A smooth bump on the complex chart has a global Lipschitz bound. -/
theorem bump_lipschitz {c : ℂ} (b : ContDiffBump c) :
    ∃ C : ℝ≥0, LipschitzWith C (b : ℂ → ℝ) := by
  have hc : Continuous (fderiv ℝ (b : ℂ → ℝ)) :=
    (b.contDiff (n := 2)).continuous_fderiv (by simp)
  have hk : HasCompactSupport (fderiv ℝ (b : ℂ → ℝ)) :=
    b.hasCompactSupport.mono' (support_fderiv_subset ℝ)
  obtain ⟨C, hC⟩ := bddAbove_def.mp (hk.bddAbove_image hc.norm.continuousOn)
  refine ⟨⟨max C 0, le_max_right _ _⟩, lipschitzWith_of_nnnorm_fderiv_le
    ((b.contDiff (n := 2)).differentiable (by decide)) ?_⟩
  intro x
  change ‖fderiv ℝ (b : ℂ → ℝ) x‖ ≤ max C 0
  by_cases hx : x ∈ tsupport (fderiv ℝ (b : ℂ → ℝ))
  · exact (hC _ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right _ _

/-- A displacement of the center with support inside the bump ball. -/
theorem exists_chart_homeomorph {c : ℂ} (b : ContDiffBump c) :
    ∃ e : ℂ ≃ₜ ℂ, ContDiff ℝ (↑(⊤ : ℕ∞)) (e : ℂ → ℂ) ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) (e.symm : ℂ → ℂ) ∧ e c ≠ c ∧ ∀ x ∉ Metric.ball c b.rOut, e x = x := by
  obtain ⟨C, hC⟩ := bump_lipschitz b
  let t : ℝ := (2 * ((C : ℝ) + 1))⁻¹
  have ht : 0 < t := by dsimp [t]; positivity
  have htC : t * (C : ℝ) ≤ (1 / 2 : ℝ) := by
    have hpos : 0 < 2 * ((C : ℝ) + 1) := by positivity
    change (2 * ((C : ℝ) + 1))⁻¹ * (C : ℝ) ≤ _
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ hpos).2 (by linarith)
  let f (z : ℂ) : ℂ := z + (↑(t * b z) : ℂ)
  have hApprox : ApproximatesLinearOn f (ContinuousLinearEquiv.refl ℝ ℂ : ℂ →L[ℝ] ℂ)
      Set.univ (1 / 2) := by
    intro x _ y _
    have hnorm := (lipschitzWith_iff_norm_sub_le.mp hC) x y
    change ‖f x - f y - (x - y)‖ ≤ ((1 / 2 : ℝ≥0) : ℝ) * ‖x - y‖
    have heq : f x - f y - (x - y) = (↑(t * (b x - b y)) : ℂ) := by
      simp only [f, mul_sub, Complex.ofReal_sub]
      abel
    rw [heq, Complex.norm_real, norm_mul, Real.norm_eq_abs, abs_of_pos ht]
    push_cast
    calc
      t * |b x - b y| ≤ t * ((C : ℝ) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left hnorm ht.le
      _ = (t * (C : ℝ)) * ‖x - y‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right htC (norm_nonneg _)
  let e := hApprox.toHomeomorph f (by right; norm_num)
  let g (z : ℂ) : ℂ := ↑(t * b z)
  have hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul b.contDiff)
  have hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f := contDiff_id.add hg
  have hgLip : LipschitzWith (1 / 2) g := by
    rw [show g = f - ⇑(ContinuousLinearEquiv.refl ℝ ℂ : ℂ →L[ℝ] ℂ) by
      funext z
      change g z = (z + g z) - z
      abel]
    simpa only [lipschitzOnWith_univ] using hApprox.lipschitzOnWith
  refine ⟨e, hf, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    let x := e.symm y
    have hdg : HasFDerivAt g (fderiv ℝ g x) x :=
      (hg.differentiable (by simp) x).hasFDerivAt
    have hSmall : ‖-(fderiv ℝ g x)‖ < 1 := by
      rw [norm_neg]
      have h := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hgLip
      exact h.trans_lt (by norm_num)
    let L := ContinuousLinearEquiv.ofUnit (Units.oneSub (-(fderiv ℝ g x)) hSmall)
    have hL : (L : ℂ →L[ℝ] ℂ) = ContinuousLinearMap.id ℝ ℂ + fderiv ℝ g x := by
      change 1 - (-(fderiv ℝ g x)) = _
      rw [sub_neg_eq_add]
      rfl
    have hdf : HasFDerivAt f (L : ℂ →L[ℝ] ℂ) x := by
      rw [hL]
      exact (hasFDerivAt_id x).add hdg
    exact e.toOpenPartialHomeomorph.contDiffAt_symm (by simp) hdf hf.contDiffAt
  · change c + (↑(t * b c) : ℂ) ≠ c
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), mul_one]
    simpa using ht.ne'
  · intro x hx
    change x + (↑(t * b x) : ℂ) = x
    have hb : b x = 0 := by
      apply notMem_support.mp
      rwa [b.support_eq]
    simp [hb]

end Mo252391

open Set Filter
open scoped Manifold Topology ContDiff

namespace Mo252391

/-- A permutation fixing the complement of a set preserves every larger set. -/
theorem mapsTo_of_fixed_off {X : Type*} (e : Equiv.Perm X) {K U : Set X}
    (hKU : K ⊆ U) (hfix : ∀ x ∉ K, e x = x) : MapsTo e U U := by
  intro x hx
  by_contra hy
  exact hy ((e.injective (hfix (e x) (fun h => hy (hKU h)))).symm ▸ hx)

/-- The inverse fixes the same exterior points. -/
theorem inverse_fixed_off {X : Type*} (e : Equiv.Perm X) {K : Set X}
    (hfix : ∀ x ∉ K, e x = x) : ∀ x ∉ K, e.symm x = x := by
  intro x hx
  exact e.injective (by rw [e.apply_symm_apply, hfix x hx])

/-- Conjugate on the chart source and act by the identity on its complement. -/
noncomputable def chartPerm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (q : OpenPartialHomeomorph X Y) (e : Equiv.Perm Y) (he : MapsTo e q.target q.target)
    (hei : MapsTo e.symm q.target q.target) : Equiv.Perm X := by
  classical
  refine ⟨q.source.piecewise (fun x => q.symm (e (q x))) id,
    q.source.piecewise (fun x => q.symm (e.symm (q x))) id, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ q.source
    · have h := he (q.mapsTo hx)
      have hs := q.map_target h
      rw [piecewise_eq_of_mem _ _ _ hx, piecewise_eq_of_mem _ _ _ hs,
        q.right_inv h, e.symm_apply_apply, q.left_inv hx]
    · rw [piecewise_eq_of_notMem _ _ _ hx, id, piecewise_eq_of_notMem _ _ _ hx, id]
  · intro x
    by_cases hx : x ∈ q.source
    · have h := hei (q.mapsTo hx)
      have hs := q.map_target h
      rw [piecewise_eq_of_mem _ _ _ hx, piecewise_eq_of_mem _ _ _ hs,
        q.right_inv h, e.apply_symm_apply, q.left_inv hx]
    · rw [piecewise_eq_of_notMem _ _ _ hx, id, piecewise_eq_of_notMem _ _ _ hx, id]

/-- Glue a smooth chart displacement to the identity outside a compact chart subset. -/
theorem smooth_chart_glue
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞}
    (q : OpenPartialHomeomorph M E) (e : E ≃ₜ E) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ q.target) (hfix : ∀ x ∉ K, e x = x)
    (hq : ContMDiffOn I 𝓘(ℝ, E) n q q.source)
    (hqinv : ContMDiffOn 𝓘(ℝ, E) I n q.symm q.target)
    (he : ContDiff ℝ n (e : E → E)) :
    ContMDiff I I n (by classical exact q.source.piecewise (fun x => q.symm (e (q x))) id) := by
  classical
  let f := q.source.piecewise (fun x => q.symm (e (q x))) id
  have hpres : MapsTo e q.target q.target :=
    mapsTo_of_fixed_off e.toEquiv hKt hfix
  have hinside : ContMDiffOn I I n (fun x => q.symm (e (q x))) q.source := by
    refine hqinv.comp (he.contMDiff.comp_contMDiffOn hq) ?_
    exact hpres.comp q.mapsTo
  have hclosed : IsClosed (q.symm '' K) :=
    (hK.image_of_continuousOn (q.continuousOn_symm.mono hKt)).isClosed
  intro x
  by_cases hx : x ∈ q.source
  · refine (hinside x hx).contMDiffAt (q.open_source.mem_nhds hx) |>.congr_of_eventuallyEq ?_
    filter_upwards [q.open_source.mem_nhds hx] with y hy
    exact piecewise_eq_of_mem _ _ _ hy
  · have hxK : x ∈ (q.symm '' K)ᶜ := by
      rintro ⟨z, hz, rfl⟩
      exact hx (q.map_target (hKt hz))
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hclosed.isOpen_compl.mem_nhds hxK] with y hy
    change f y = y
    by_cases hys : y ∈ q.source
    · have hnot : q y ∉ K := fun h => hy ⟨q y, h, q.left_inv hys⟩
      rw [show f y = q.symm (e (q y)) from piecewise_eq_of_mem _ _ _ hys,
        hfix _ hnot, q.left_inv hys]
    · exact piecewise_eq_of_notMem _ _ _ hys

/-- A chart displacement is a smooth permutation on the modeled manifold. -/
theorem exists_smooth_chart_perm
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞}
    (q : OpenPartialHomeomorph M E) (e : E ≃ₜ E) {K : Set E} {x : M}
    (hx : x ∈ q.source) (hmove : e (q x) ≠ q x)
    (hK : IsCompact K) (hKt : K ⊆ q.target) (hfix : ∀ z ∉ K, e z = z)
    (hq : ContMDiffOn I 𝓘(ℝ, E) n q q.source)
    (hqinv : ContMDiffOn 𝓘(ℝ, E) I n q.symm q.target)
    (he : ContDiff ℝ n (e : E → E)) (hei : ContDiff ℝ n (e.symm : E → E)) :
    ∃ a : Equiv.Perm M, ContMDiff I I n a ∧ ContMDiff I I n a.symm ∧
      a x ≠ x ∧ ∀ y ∉ q.symm '' K, a y = y := by
  classical
  have ht := mapsTo_of_fixed_off e.toEquiv hKt hfix
  have hfixi := inverse_fixed_off e.toEquiv hfix
  have hti := mapsTo_of_fixed_off e.symm.toEquiv hKt hfixi
  let a := chartPerm q e.toEquiv ht hti
  refine ⟨a, smooth_chart_glue q e hK hKt hfix hq hqinv he,
    smooth_chart_glue q e.symm hK hKt hfixi hq hqinv hei, ?_, ?_⟩
  · intro hm
    change q.source.piecewise (fun z => q.symm (e (q z))) id x = x at hm
    rw [piecewise_eq_of_mem _ _ _ hx] at hm
    have htarget : e (q x) ∈ q.target := ht (q.mapsTo hx)
    exact hmove ((q.right_inv htarget).symm.trans (congrArg q hm))
  · intro y hy
    change q.source.piecewise (fun z => q.symm (e (q z))) id y = y
    by_cases hys : y ∈ q.source
    · have hnot : q y ∉ K := fun h => hy ⟨q y, h, q.left_inv hys⟩
      rw [piecewise_eq_of_mem _ _ _ hys, hfix _ hnot, q.left_inv hys]
    · exact piecewise_eq_of_notMem _ _ _ hys

end Mo252391

namespace Mo252391

/-- Each surface point is moved by a smooth permutation supported in a chart. -/
theorem exists_surface_displacement
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ, ℂ) ∞ M] (x : M) :
    ∃ (K : Set M) (a : Equiv.Perm M), IsCompact K ∧ K ⊆ (chartAt ℂ x).source ∧
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ a ∧ ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ a.symm ∧
      a x ≠ x ∧ ∀ y ∉ K, a y = y := by
  let q := chartAt ℂ x
  have hx : x ∈ q.source := mem_chart_source ℂ x
  have hc : q x ∈ q.target := q.mapsTo hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp q.open_target (q x) hc
  let b : ContDiffBump (q x) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let K := Metric.closedBall (q x) (r / 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKt : K ⊆ q.target := (Metric.closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨e, he, hei, hmove, hfix⟩ := exists_chart_homeomorph b
  have hfix' : ∀ z ∉ K, e z = z := fun z hz =>
    hfix z (fun h => hz (Metric.ball_subset_closedBall h))
  obtain ⟨a, ha, hai, ham, haf⟩ := exists_smooth_chart_perm q e hx hmove hK hKt hfix'
    (contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := x))
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := x)) he hei
  exact ⟨q.symm '' K, a, hK.image_of_continuousOn (q.continuousOn_symm.mono hKt),
    fun _ ⟨z, hz, h⟩ => h ▸ q.map_target (hKt hz), ha, hai, ham, haf⟩

end Mo252391
