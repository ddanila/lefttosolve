import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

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
