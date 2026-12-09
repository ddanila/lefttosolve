import OMAStatements.S_mo_252391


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

open scoped Manifold ContDiff

namespace Mo252391

/-- The diagonal factors in the triangular metric coordinates are positive. -/
theorem metric_pivots_pos (a b d : ℝ)
    (h : ∀ x y : ℝ, (x, y) ≠ (0, 0) → 0 < a * x ^ 2 + 2 * b * x * y + d * y ^ 2) :
    0 < a ∧ 0 < d - b ^ 2 / a := by
  have ha : 0 < a := by simpa using h 1 0 (by simp)
  have hp := h (-b / a) 1 (by simp)
  constructor
  · exact ha
  · convert hp using 1
    field_simp [ha.ne']
    ring

/-- The triangular coordinates convert the metric to the Euclidean scalar product. -/
theorem metric_coordinates_inner (a b d x y u v : ℝ)
    (ha : 0 < a) (hd : 0 < d - b ^ 2 / a) :
    (√a * x + b / √a * y) * (√a * u + b / √a * v) +
      (√(d - b ^ 2 / a) * y) * (√(d - b ^ 2 / a) * v) =
      a * x * u + b * x * v + b * y * u + d * y * v := by
  have hs : (√a) ^ 2 = a := Real.sq_sqrt ha.le
  have hs' : (√(d - b ^ 2 / a)) ^ 2 = d - b ^ 2 / a := Real.sq_sqrt hd.le
  have hroot : √a ≠ 0 := (Real.sqrt_pos.2 ha).ne'
  calc
    _ = (√a) ^ 2 * x * u + b * x * v + b * y * u +
        (b ^ 2 / (√a) ^ 2 + (√(d - b ^ 2 / a)) ^ 2) * y * v := by
      field_simp [hroot]
      ring
    _ = _ := by rw [hs, hs']; ring

/-- Triangular coordinates with nonzero diagonal entries form a linear equivalence. -/
noncomputable def triangularCoordinates (a b d : ℝ) (ha : a ≠ 0) (hd : d ≠ 0) :
    (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun z := (a * z.1 + b * z.2, d * z.2)
  invFun z := ((z.1 - b * (z.2 / d)) / a, z.2 / d)
  map_add' x y := by apply Prod.ext <;> simp <;> ring
  map_smul' c z := by apply Prod.ext <;> simp <;> ring
  left_inv z := by
    apply Prod.ext
    · dsimp
      field_simp [ha, hd]
      ring
    · dsimp
      field_simp [hd]
  right_inv z := by
    apply Prod.ext
    · dsimp
      field_simp [ha, hd]
      ring
    · dsimp
      field_simp [hd]

/-- Smooth inputs give smooth forward and inverse triangular coordinate formulas. -/
theorem triangular_coordinates_smooth
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞} {s : Set M} {a b d x y : M → ℝ}
    (ha : ContMDiffOn I 𝓘(ℝ, ℝ) n a s) (hb : ContMDiffOn I 𝓘(ℝ, ℝ) n b s) (hd : ContMDiffOn I 𝓘(ℝ, ℝ) n d s)
    (hx : ContMDiffOn I 𝓘(ℝ, ℝ) n x s) (hy : ContMDiffOn I 𝓘(ℝ, ℝ) n y s)
    (han : ∀ z ∈ s, a z ≠ 0) (hdn : ∀ z ∈ s, d z ≠ 0) :
    ContMDiffOn I 𝓘(ℝ, ℝ × ℝ) n (fun z => (a z * x z + b z * y z, d z * y z)) s ∧
    ContMDiffOn I 𝓘(ℝ, ℝ × ℝ) n (fun z => ((x z - b z * (y z / d z)) / a z, y z / d z)) s := by
  have hdiv := hy.div₀ hd hdn
  exact ⟨((ha.mul hx).add (hb.mul hy)).prodMk_space (hd.mul hy),
    ((hx.sub (hb.mul hdiv)).div₀ ha han).prodMk_space hdiv⟩

/-- Smooth positive metrics have smooth triangular factors. -/
theorem metric_factors_smooth
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞} {s : Set M} {a b d : M → ℝ}
    (ha : ContMDiffOn I 𝓘(ℝ, ℝ) n a s) (hb : ContMDiffOn I 𝓘(ℝ, ℝ) n b s) (hd : ContMDiffOn I 𝓘(ℝ, ℝ) n d s)
    (hap : ∀ z ∈ s, 0 < a z) (hdp : ∀ z ∈ s, 0 < d z - b z ^ 2 / a z) :
    ContMDiffOn I 𝓘(ℝ, ℝ) n (fun z => √(a z)) s ∧
    ContMDiffOn I 𝓘(ℝ, ℝ) n (fun z => b z / √(a z)) s ∧
    ContMDiffOn I 𝓘(ℝ, ℝ) n (fun z => √(d z - b z ^ 2 / a z)) s := by
  have hsqrt : ContMDiffOn I 𝓘(ℝ, ℝ) n (fun z => √(a z)) s := by
    intro z hz
    exact (Real.contDiffAt_sqrt (hap z hz).ne').contMDiffAt.comp_contMDiffWithinAt z (ha z hz)
  have hpivot := hd.sub ((hb.pow 2).div₀ ha (fun z hz => (hap z hz).ne'))
  refine ⟨hsqrt, hb.div₀ hsqrt (fun z hz => (Real.sqrt_pos.2 (hap z hz)).ne'), ?_⟩
  intro z hz
  exact (Real.contDiffAt_sqrt (hdp z hz).ne').contMDiffAt.comp_contMDiffWithinAt z (hpivot z hz)

/-- Coefficients of a positive definite symmetric form in a real two-dimensional frame. -/
structure MetricCoefficients where
  a : ℝ
  b : ℝ
  d : ℝ
  a_pos : 0 < a
  pivot_pos : 0 < d - b ^ 2 / a

namespace MetricCoefficients

def inner (m : MetricCoefficients) (v w : ℝ × ℝ) : ℝ :=
  m.a * v.1 * w.1 + m.b * v.1 * w.2 + m.b * v.2 * w.1 + m.d * v.2 * w.2

noncomputable def coordinates (m : MetricCoefficients) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
  triangularCoordinates (√m.a) (m.b / √m.a) (√(m.d - m.b ^ 2 / m.a))
    (Real.sqrt_pos.2 m.a_pos).ne' (Real.sqrt_pos.2 m.pivot_pos).ne'

theorem coordinates_inner (m : MetricCoefficients) (v w : ℝ × ℝ) :
    (m.coordinates v).1 * (m.coordinates w).1 + (m.coordinates v).2 * (m.coordinates w).2 =
      m.inner v w :=
  metric_coordinates_inner m.a m.b m.d v.1 v.2 w.1 w.2 m.a_pos m.pivot_pos

/-- Transport the same Euclidean coordinates from the source metric to the target metric. -/
noncomputable def transport (source target : MetricCoefficients) :
    (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
  source.coordinates.trans target.coordinates.symm

@[simp] theorem transport_self (m : MetricCoefficients) (v : ℝ × ℝ) :
    transport m m v = v := by simp [transport]

theorem transport_inner (source target : MetricCoefficients) (v w : ℝ × ℝ) :
    target.inner (transport source target v) (transport source target w) = source.inner v w := by
  rw [← target.coordinates_inner, ← source.coordinates_inner]
  simp [transport]

/-- Metric-preserving transport varies smoothly with the two sets of coefficients and the vector. -/
theorem transport_smooth
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞} {s : Set M} {source target : M → MetricCoefficients}
    {v : M → ℝ × ℝ}
    (hsa : ContMDiffOn I 𝓘(ℝ, ℝ) n (fun z => (source z).a) s)
    (hsb : ContMDiffOn I 𝓘(ℝ, ℝ) n (fun z => (source z).b) s)
    (hsd : ContMDiffOn I 𝓘(ℝ, ℝ) n (fun z => (source z).d) s)
    (hta : ContMDiffOn I 𝓘(ℝ, ℝ) n (fun z => (target z).a) s)
    (htb : ContMDiffOn I 𝓘(ℝ, ℝ) n (fun z => (target z).b) s)
    (htd : ContMDiffOn I 𝓘(ℝ, ℝ) n (fun z => (target z).d) s)
    (hv : ContMDiffOn I 𝓘(ℝ, ℝ × ℝ) n v s) :
    ContMDiffOn I 𝓘(ℝ, ℝ × ℝ) n (fun z => transport (source z) (target z) (v z)) s := by
  obtain ⟨hsa', hsb', hsd'⟩ :=
    metric_factors_smooth hsa hsb hsd (fun z _ => (source z).a_pos)
      (fun z _ => (source z).pivot_pos)
  obtain ⟨hta', htb', htd'⟩ :=
    metric_factors_smooth hta htb htd (fun z _ => (target z).a_pos)
      (fun z _ => (target z).pivot_pos)
  have hforward : ContMDiffOn I 𝓘(ℝ, ℝ × ℝ) n (fun z => (source z).coordinates (v z)) s :=
    (triangular_coordinates_smooth hsa' hsb' hsd' ((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contMDiff.comp_contMDiffOn hv)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contMDiff.comp_contMDiffOn hv)
      (fun z _ => (Real.sqrt_pos.2 (source z).a_pos).ne')
      (fun z _ => (Real.sqrt_pos.2 (source z).pivot_pos).ne')).1
  exact (triangular_coordinates_smooth hta' htb' htd' ((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contMDiff.comp_contMDiffOn hforward)
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contMDiff.comp_contMDiffOn hforward)
    (fun z _ => (Real.sqrt_pos.2 (target z).a_pos).ne')
    (fun z _ => (Real.sqrt_pos.2 (target z).pivot_pos).ne')).2

end MetricCoefficients

section Bilinear

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- Pull a symmetric bilinear metric back to its three entries in a two-vector frame. -/
theorem inner_in_frame (g : V →L[ℝ] V →L[ℝ] ℝ)
    (hs : ∀ v w, g v w = g w v) (F : (ℝ × ℝ) ≃ₗ[ℝ] V) (x y u v : ℝ) :
    g (F (x, y)) (F (u, v)) =
      g (F (1, 0)) (F (1, 0)) * x * u + g (F (1, 0)) (F (0, 1)) * x * v +
      g (F (1, 0)) (F (0, 1)) * y * u + g (F (0, 1)) (F (0, 1)) * y * v := by
  have split (p q : ℝ) : F (p, q) = p • F (1, 0) + q • F (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  rw [split x y, split u v]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, hs (F (0, 1)) (F (1, 0))]
  ring

/-- Extract the positive metric coefficients in a frame. -/
noncomputable def frameCoefficients (g : V →L[ℝ] V →L[ℝ] ℝ)
    (hs : ∀ v w, g v w = g w v) (hp : ∀ v ≠ 0, 0 < g v v)
    (F : (ℝ × ℝ) ≃ₗ[ℝ] V) :
    MetricCoefficients := by
  let a := g (F (1, 0)) (F (1, 0))
  let b := g (F (1, 0)) (F (0, 1))
  let d := g (F (0, 1)) (F (0, 1))
  have hpos := metric_pivots_pos a b d (by
    intro x y hxy
    have hne : F (x, y) ≠ 0 := fun h => hxy (F.injective (h.trans F.map_zero.symm))
    have h := hp (F (x, y)) hne
    rw [inner_in_frame g hs F] at h
    convert h using 1
    dsimp [a, b, d]
    ring)
  exact ⟨a, b, d, hpos.1, hpos.2⟩

theorem frameCoefficients_inner (g : V →L[ℝ] V →L[ℝ] ℝ)
    (hs : ∀ v w, g v w = g w v) (hp : ∀ v ≠ 0, 0 < g v v)
    (F : (ℝ × ℝ) ≃ₗ[ℝ] V) (v w : ℝ × ℝ) :
    (frameCoefficients g hs hp F).inner v w = g (F v) (F w) := by
  revert v w
  rintro ⟨x, y⟩ ⟨u, v⟩
  exact (inner_in_frame g hs F x y u v).symm

end Bilinear

end Mo252391

open Bundle
open scoped Manifold ContDiff

namespace Mo252391

noncomputable abbrev model : ModelWithCorners ℝ ℂ ℂ := 𝓘(ℝ, ℂ)

section TangentFrame

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold model ∞ M]

/-- The two real coordinates in the tangent-bundle trivialization centered at `c`. -/
noncomputable def tangentFrame (c x : M)
    (hx : x ∈ (trivializationAt ℂ (TangentSpace model) c).baseSet) :
    (ℝ × ℝ) ≃ₗ[ℝ] TangentSpace model x :=
  Complex.equivRealProdCLM.symm.toLinearEquiv.trans
    ((trivializationAt ℂ (TangentSpace model) c).linearEquivAt ℝ x hx).symm

variable (g : ContMDiffRiemannianMetric model ∞ ℂ (TangentSpace model : M → Type))

/-- Transport via the metric coordinates of one tangent-bundle trivialization. -/
noncomputable def tangentTransport (c x y : M)
    (hx : x ∈ (trivializationAt ℂ (TangentSpace model) c).baseSet)
    (hy : y ∈ (trivializationAt ℂ (TangentSpace model) c).baseSet) :
    TangentSpace model x ≃ₗ[ℝ] TangentSpace model y :=
  let Fx := tangentFrame c x hx
  let Fy := tangentFrame c y hy
  let mx := frameCoefficients (g.inner x) (g.symm x) (g.pos x) Fx
  let my := frameCoefficients (g.inner y) (g.symm y) (g.pos y) Fy
  Fx.symm.trans ((mx.transport my).trans Fy)

theorem tangentTransport_inner (c x y : M)
    (hx : x ∈ (trivializationAt ℂ (TangentSpace model) c).baseSet)
    (hy : y ∈ (trivializationAt ℂ (TangentSpace model) c).baseSet)
    (v w : TangentSpace model x) :
    g.inner y (tangentTransport g c x y hx hy v) (tangentTransport g c x y hx hy w) =
      g.inner x v w := by
  let Fx := tangentFrame c x hx
  let Fy := tangentFrame c y hy
  let mx := frameCoefficients (g.inner x) (g.symm x) (g.pos x) Fx
  let my := frameCoefficients (g.inner y) (g.symm y) (g.pos y) Fy
  change g.inner y (Fy (mx.transport my (Fx.symm v))) (Fy (mx.transport my (Fx.symm w))) = _
  rw [← frameCoefficients_inner (g.inner y) (g.symm y) (g.pos y) Fy]
  change my.inner _ _ = _
  rw [MetricCoefficients.transport_inner, frameCoefficients_inner]
  simp

@[simp] theorem tangentTransport_self (c x : M)
    (hx : x ∈ (trivializationAt ℂ (TangentSpace model) c).baseSet)
    (v : TangentSpace model x) :
    tangentTransport g c x x hx hx v = v := by
  simp [tangentTransport]

theorem tangentTransport_reverse (c x y : M)
    (hx : x ∈ (trivializationAt ℂ (TangentSpace model) c).baseSet)
    (hy : y ∈ (trivializationAt ℂ (TangentSpace model) c).baseSet)
    (v : TangentSpace model x) :
    tangentTransport g c y x hy hx (tangentTransport g c x y hx hy v) = v := by
  simp [tangentTransport, MetricCoefficients.transport]

/-- The metric evaluated on two constant chart vectors is smooth on the chart. -/
theorem tangent_metric_entry_smooth (c : M) (u v : ℂ) :
    let e := trivializationAt ℂ (TangentSpace model) c
    ContMDiffOn model 𝓘(ℝ, ℝ) ∞
      (fun x => g.inner x (e.symm x u) (e.symm x v)) e.baseSet := by
  let e := trivializationAt ℂ (TangentSpace model) c
  let : RiemannianBundle (TangentSpace model : M → Type) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle model ∞ ℂ (TangentSpace model : M → Type) :=
    inferInstanceAs (let : RiemannianBundle (TangentSpace model : M → Type) :=
      ⟨g.toRiemannianMetric⟩; IsContMDiffRiemannianBundle model ∞ ℂ (TangentSpace model : M → Type))
  have hsection (w : ℂ) : ContMDiffOn model (model.prod 𝓘(ℝ, ℂ)) ∞
      (fun x => (⟨x, e.symm x w⟩ : TangentBundle model M)) e.baseSet := by
    apply (e.contMDiffOn_section_baseSet_iff).mpr
    apply (contMDiffOn_const (c := w)).congr
    intro x hx
    exact congrArg Prod.snd (e.apply_mk_symm hx w)
  exact (hsection u).inner_bundle (hsection v)

/-- Use the chart metric inside the trivialization, with the Euclidean metric outside. -/
noncomputable def chartMetric (c x : M) : MetricCoefficients := by
  classical
  exact if hx : x ∈ (trivializationAt ℂ (TangentSpace model) c).baseSet then
    frameCoefficients (g.inner x) (g.symm x) (g.pos x) (tangentFrame c x hx)
  else ⟨1, 0, 1, by norm_num, by norm_num⟩

theorem chartMetric_smooth (c : M) :
    let U := (trivializationAt ℂ (TangentSpace model) c).baseSet
    ContMDiffOn model 𝓘(ℝ, ℝ) ∞ (fun x => (chartMetric g c x).a) U ∧
    ContMDiffOn model 𝓘(ℝ, ℝ) ∞ (fun x => (chartMetric g c x).b) U ∧
    ContMDiffOn model 𝓘(ℝ, ℝ) ∞ (fun x => (chartMetric g c x).d) U := by
  let u := Complex.equivRealProdCLM.symm (1, 0)
  let v := Complex.equivRealProdCLM.symm (0, 1)
  refine ⟨(tangent_metric_entry_smooth g c u u).congr ?_,
    (tangent_metric_entry_smooth g c u v).congr ?_,
    (tangent_metric_entry_smooth g c v v).congr ?_⟩
  all_goals
    intro x hx
    unfold chartMetric
    rw [dif_pos hx]
    rfl

/-- The lift of a smooth base map is smooth on the tangent trivialization. -/
theorem tangent_chart_lift_smooth (c : M) (f : M → M)
    (hf : ContMDiff model model ∞ f)
    (hmap : Set.MapsTo f (trivializationAt ℂ (TangentSpace model) c).baseSet
      (trivializationAt ℂ (TangentSpace model) c).baseSet) :
    let e := trivializationAt ℂ (TangentSpace model) c
    let r := Complex.equivRealProdCLM
    ContMDiffOn (model.prod model) (model.prod model) ∞
      (fun z : TangentBundle model M => e.toOpenPartialHomeomorph.symm
        (f z.proj, r.symm (MetricCoefficients.transport (chartMetric g c z.proj)
          (chartMetric g c (f z.proj)) (r (e z).2)))) e.source := by
  let e := trivializationAt ℂ (TangentSpace model) c
  let r := Complex.equivRealProdCLM
  have hp : ContMDiffOn (model.prod model) model ∞
      (TotalSpace.proj : TangentBundle model M → M) e.source :=
    contMDiffOn_proj (TangentSpace model)
  have hpm : Set.MapsTo (TotalSpace.proj : TangentBundle model M → M) e.source e.baseSet :=
    fun _ hz => e.mem_source.mp hz
  have hf' := hf.comp_contMDiffOn hp
  have hfm : Set.MapsTo (fun z : TangentBundle model M => f z.proj) e.source e.baseSet :=
    hmap.comp hpm
  have hv : ContMDiffOn (model.prod model) model ∞
      (fun z : TangentBundle model M => (e z).2) e.source :=
    contMDiff_snd.comp_contMDiffOn e.contMDiffOn
  have hv' := r.toContinuousLinearMap.contDiff.contMDiff.comp_contMDiffOn hv
  obtain ⟨ha, hb, hd⟩ := chartMetric_smooth g c
  have htransport := MetricCoefficients.transport_smooth
    (ha.comp hp hpm) (hb.comp hp hpm) (hd.comp hp hpm)
    (ha.comp hf' hfm) (hb.comp hf' hfm) (hd.comp hf' hfm) hv'
  have hpair := hf'.prodMk (r.symm.toContinuousLinearMap.contDiff.contMDiff.comp_contMDiffOn
    htransport)
  exact e.contMDiffOn_symm.comp hpair (fun _ hz => e.mem_target.mpr (hfm hz))

/-- Chart transport above the base map, with the identity outside the chart. -/
noncomputable def gluedTangentMap (c : M) (f : M → M) :
    TangentBundle model M → TangentBundle model M := by
  classical
  let e := trivializationAt ℂ (TangentSpace model) c
  let r := Complex.equivRealProdCLM
  exact e.source.piecewise (fun z => e.toOpenPartialHomeomorph.symm
    (f z.proj, r.symm (MetricCoefficients.transport (chartMetric g c z.proj)
      (chartMetric g c (f z.proj)) (r (e z).2)))) id

theorem gluedTangentMap_fixed (c : M) (f : M → M)
    (z : TangentBundle model M) (hz : f z.proj = z.proj) :
    gluedTangentMap g c f z = z := by
  classical
  let e := trivializationAt ℂ (TangentSpace model) c
  by_cases hs : z ∈ e.source
  · unfold gluedTangentMap
    rw [Set.piecewise_eq_of_mem _ _ _ hs, hz, MetricCoefficients.transport_self]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    have h := e.toOpenPartialHomeomorph.left_inv hs
    rw [← e.mk_proj_snd hs]
    exact h
  · unfold gluedTangentMap
    rw [Set.piecewise_eq_of_notMem _ _ _ hs]
    rfl

/-- A base map fixed off a closed subset of the chart has a globally smooth tangent lift. -/
theorem gluedTangentMap_smooth (c : M) (f : M → M) {K : Set M}
    (hK : IsClosed K)
    (hsub : K ⊆ (trivializationAt ℂ (TangentSpace model) c).baseSet)
    (hfix : ∀ x ∉ K, f x = x) (hf : ContMDiff model model ∞ f)
    (hmap : Set.MapsTo f (trivializationAt ℂ (TangentSpace model) c).baseSet
      (trivializationAt ℂ (TangentSpace model) c).baseSet) :
    ContMDiff (model.prod model) (model.prod model) ∞ (gluedTangentMap g c f) := by
  classical
  let e := trivializationAt ℂ (TangentSpace model) c
  intro z
  by_cases hs : z ∈ e.source
  · have hloc := tangent_chart_lift_smooth g c f hf hmap z hs
    refine (hloc.contMDiffAt (e.open_source.mem_nhds hs)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hs] with w hw
    unfold gluedTangentMap
    rw [Set.piecewise_eq_of_mem _ _ _ hw]
  · have hp : z.proj ∈ Kᶜ := fun h => hs (e.mem_source.mpr (hsub h))
    have hopen : IsOpen ((TotalSpace.proj : TangentBundle model M → M) ⁻¹' Kᶜ) :=
      hK.isOpen_compl.preimage (FiberBundle.continuous_proj ℂ (TangentSpace model))
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hp] with w hw
    exact gluedTangentMap_fixed g c f w (hfix _ hw)

/-- The identity on a fiber, reindexed along an equality of its base point. -/
noncomputable def fiberIdentity {x y : M} (h : x = y) : TangentSpace model x ≃ₗ[ℝ] TangentSpace model y := by
  subst y
  exact LinearEquiv.refl ℝ _

theorem fiberIdentity_inner {x y : M} (h : x = y) (v w : TangentSpace model x) :
    g.inner y (fiberIdentity h v) (fiberIdentity h w) = g.inner x v w := by
  subst y
  rfl

omit [IsManifold model ∞ M] in
theorem fiberIdentity_total {x y : M} (h : x = y) (v : TangentSpace model x) :
    (⟨y, fiberIdentity h v⟩ : TangentBundle model M) = ⟨x, v⟩ := by
  subst y
  rfl

/-- Fiberwise implementation of the glued chart lift. -/
noncomputable def gluedFiber (c : M) (f : M → M)
    (hmap : Set.MapsTo f (trivializationAt ℂ (TangentSpace model) c).baseSet
      (trivializationAt ℂ (TangentSpace model) c).baseSet)
    (hfix : ∀ x ∉ (trivializationAt ℂ (TangentSpace model) c).baseSet, f x = x)
    (x : M) : TangentSpace model x ≃ₗ[ℝ] TangentSpace model (f x) := by
  classical
  exact if hx : x ∈ (trivializationAt ℂ (TangentSpace model) c).baseSet then
    tangentTransport g c x (f x) hx (hmap hx)
  else fiberIdentity (hfix x hx).symm

theorem gluedFiber_inner (c : M) (f : M → M) (hmap hfix)
    (x : M) (v w : TangentSpace model x) :
    g.inner (f x) (gluedFiber g c f hmap hfix x v) (gluedFiber g c f hmap hfix x w) =
      g.inner x v w := by
  classical
  unfold gluedFiber
  split
  · exact tangentTransport_inner g c x (f x) _ _ v w
  · exact fiberIdentity_inner g _ v w

theorem gluedTangentMap_apply (c : M) (f : M → M) (hmap hfix)
    (z : TangentBundle model M) :
    gluedTangentMap g c f z = ⟨f z.proj, gluedFiber g c f hmap hfix z.proj z.2⟩ := by
  classical
  obtain ⟨x, v⟩ := z
  let e := trivializationAt ℂ (TangentSpace model) c
  by_cases hx : x ∈ e.baseSet
  · have hs : (⟨x, v⟩ : TangentBundle model M) ∈ e.source := e.mem_source.mpr hx
    unfold gluedTangentMap gluedFiber chartMetric
    rw [Set.piecewise_eq_of_mem _ _ _ hs, dif_pos hx, dif_pos (hmap hx), dif_pos hx]
    rw [← e.mk_symm (hmap hx)]
    rfl
  · have hs : (⟨x, v⟩ : TangentBundle model M) ∉ e.source := fun h => hx (e.mem_source.mp h)
    unfold gluedTangentMap gluedFiber
    rw [Set.piecewise_eq_of_notMem _ _ _ hs, dif_neg hx]
    exact (fiberIdentity_total (hfix x hx).symm v).symm

/-- A base permutation and dependent fiber equivalences give a total-space permutation. -/
noncomputable def totalPermutation (f : Equiv.Perm M)
    (L : ∀ x, TangentSpace model x ≃ₗ[ℝ] TangentSpace model (f x)) :
    Equiv.Perm (TangentBundle model M) :=
  let t : TangentBundle model M ≃ Σ x : M, TangentSpace model x :=
    ⟨fun z => ⟨z.proj, z.2⟩, fun z => ⟨z.1, z.2⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
  t.trans ((Equiv.sigmaCongr f (fun x => (L x).toEquiv)).trans t.symm)

omit [IsManifold model ∞ M] in
theorem totalPermutation_apply (f : Equiv.Perm M)
    (L : ∀ x, TangentSpace model x ≃ₗ[ℝ] TangentSpace model (f x))
    (z : TangentBundle model M) :
    totalPermutation f L z = ⟨f z.proj, L z.proj z.2⟩ := rfl

end TangentFrame

end Mo252391
namespace Mo252391

section LiftGenerators

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  [IsManifold model ∞ M]
variable (g : ContMDiffRiemannianMetric model ∞ ℂ (TangentSpace model : M → Type))

/-- A smooth pair of permutations compatible with the fiber metric. -/
def GoodLift (a : Equiv.Perm M × Equiv.Perm (TangentBundle model M)) : Prop :=
  ContMDiff model model ∞ a.1 ∧ ContMDiff (model.prod model) (model.prod model) ∞ a.2 ∧
  ∃ L : ∀ x, TangentSpace model x ≃ₗ[ℝ] TangentSpace model (a.1 x),
    (∀ z : TangentBundle model M, a.2 z = ⟨a.1 z.proj, L z.proj z.2⟩) ∧
    ∀ x v w, g.inner (a.1 x) (L x v) (L x w) = g.inner x v w

theorem exists_good_lift (c : M) :
    ∃ a : Equiv.Perm M × Equiv.Perm (TangentBundle model M),
      GoodLift g a ∧ GoodLift g a⁻¹ ∧ a.1 c ≠ c := by
  obtain ⟨K, f, hK, hKU, hf, hfi, hmove, hfix⟩ := exists_surface_displacement c
  let U := (trivializationAt ℂ (TangentSpace model) c).baseSet
  have hsub : K ⊆ U := hKU
  have hfixi := inverse_fixed_off f hfix
  have hm := mapsTo_of_fixed_off f hsub hfix
  have hmi := mapsTo_of_fixed_off f.symm hsub hfixi
  have ho : ∀ x ∉ U, f x = x := fun x hx => hfix x (fun h => hx (hsub h))
  have hoi : ∀ x ∉ U, f.symm x = x := fun x hx => hfixi x (fun h => hx (hsub h))
  let L := gluedFiber g c f hm ho
  let Li := gluedFiber g c f.symm hmi hoi
  let F := totalPermutation f L
  let Fi := totalPermutation f.symm Li
  have hF : (F : TangentBundle model M → TangentBundle model M) = gluedTangentMap g c f := by
    funext z
    exact (gluedTangentMap_apply g c f hm ho z).symm
  have hFi : (Fi : TangentBundle model M → TangentBundle model M) =
      gluedTangentMap g c f.symm := by
    funext z
    exact (gluedTangentMap_apply g c f.symm hmi hoi z).symm
  have hinv : F.symm = Fi := by
    apply Equiv.ext
    intro z
    obtain ⟨⟨x, v⟩, rfl⟩ := F.surjective z
    rw [F.symm_apply_apply]
    by_cases hx : x ∈ U
    · have hfx := hm hx
      change _ = totalPermutation f.symm Li (totalPermutation f L ⟨x, v⟩)
      simp only [totalPermutation_apply]
      change (⟨x, v⟩ : TangentBundle model M) = ⟨f.symm (f x), Li (f x) (L x v)⟩
      change x ∈ (trivializationAt ℂ (TangentSpace model) c).baseSet at hx
      change f x ∈ (trivializationAt ℂ (TangentSpace model) c).baseSet at hfx
      simp only [L, Li, gluedFiber, dif_pos hx, dif_pos hfx]
      have hstep (y : M) (hy : y ∈ U) (hey : y = x) :
          (⟨x, v⟩ : TangentBundle model M) =
            ⟨y, tangentTransport g c (f x) y hfx hy
              (tangentTransport g c x (f x) hx hfx v)⟩ := by
        subst y
        exact congrArg (fun w : TangentSpace model x => (⟨x, w⟩ : TangentBundle model M))
          (tangentTransport_reverse g c x (f x) hx hfx v).symm
      exact hstep _ (hmi hfx) (f.symm_apply_apply x)
    · rw [show (F : TangentBundle model M → TangentBundle model M) = _ from hF,
        gluedTangentMap_fixed g c f _ (ho x hx)]
      rw [show (Fi : TangentBundle model M → TangentBundle model M) = _ from hFi,
        gluedTangentMap_fixed g c f.symm _ (hoi x hx)]
  refine ⟨(f, F), ⟨hf, ?_, L, totalPermutation_apply f L, gluedFiber_inner g c f hm ho⟩,
    ?_, hmove⟩
  · rw [hF]
    exact gluedTangentMap_smooth g c f hK.isClosed hsub hfix hf hm
  · change GoodLift g (f.symm, F.symm)
    rw [hinv]
    refine ⟨hfi, ?_, Li, totalPermutation_apply f.symm Li, gluedFiber_inner g c f.symm hmi hoi⟩
    rw [hFi]
    exact gluedTangentMap_smooth g c f.symm hK.isClosed hsub hfixi hfi hmi

omit [T2Space M] in
theorem goodLift_one : GoodLift g 1 := by
  refine ⟨contMDiff_id, contMDiff_id, fun x => LinearEquiv.refl ℝ _, ?_, ?_⟩
  · intro z
    cases z
    rfl
  · intros
    rfl

omit [T2Space M] in
theorem goodLift_mul {a b : Equiv.Perm M × Equiv.Perm (TangentBundle model M)}
    (ha : GoodLift g a) (hb : GoodLift g b) : GoodLift g (a * b) := by
  obtain ⟨haBase, haTotal, La, haLift, haMetric⟩ := ha
  obtain ⟨hbBase, hbTotal, Lb, hbLift, hbMetric⟩ := hb
  refine ⟨haBase.comp hbBase, haTotal.comp hbTotal,
    fun x => (Lb x).trans (La (b.1 x)), ?_, ?_⟩
  · intro z
    change a.2 (b.2 z) = ⟨a.1 (b.1 z.proj), La (b.1 z.proj) (Lb z.proj z.2)⟩
    rw [hbLift, haLift]
  · intro x v w
    change g.inner (a.1 (b.1 x)) (La (b.1 x) (Lb x v)) (La (b.1 x) (Lb x w)) =
      g.inner x v w
    rw [haMetric, hbMetric]

def liftGroup : Subgroup (Equiv.Perm M × Equiv.Perm (TangentBundle model M)) where
  carrier := {a | GoodLift g a ∧ GoodLift g a⁻¹}
  one_mem' := ⟨goodLift_one g, by simpa using goodLift_one g⟩
  mul_mem' {a b} ha hb := ⟨goodLift_mul g ha.1 hb.1, by
    rw [mul_inv_rev]
    exact goodLift_mul g hb.2 ha.2⟩
  inv_mem' {a} ha := ⟨ha.2, by simpa using ha.1⟩

end LiftGenerators

end Mo252391
open OMA.S_mo_252391 Mo252391
open scoped Manifold ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_252391.main := by
  intro M _ _ _ _ _ _ _ _ _ _ _ g
  let G := liftGroup g × Multiplicative ℤ
  have : Infinite G := Infinite.of_injective
    (fun z : Multiplicative ℤ => ((1 : liftGroup g), z)) (fun _ _ h => congrArg Prod.snd h)
  let base : G →* Equiv.Perm M :=
    { toFun := fun a => a.1.val.1, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let total : G →* Equiv.Perm (TangentBundle realModel M) :=
    { toFun := fun a => a.1.val.2, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hgood (a : G) : GoodLift g a.1.val := a.1.property.1
  choose L hL hMetric using fun a : G => (hgood a).2.2
  let action : OrthogonalTangentAction M g G :=
    ⟨base, total, L, hL, fun a => (hgood a).1, fun a => (hgood a).2.1, hMetric⟩
  refine ⟨G, inferInstance, inferInstance, action, ?_⟩
  intro p
  obtain ⟨a, ha, hai, hmove⟩ := exists_good_lift g p
  exact ⟨(⟨a, ha, hai⟩, 1), hmove⟩
