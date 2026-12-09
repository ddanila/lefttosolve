import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Set Filter
open scoped Manifold Topology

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
