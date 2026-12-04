import Mathlib

namespace MO473603

open Bundle Manifold Set
open scoped ContDiff ENNReal Topology

theorem exists_radial_descent {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
    (o x : M) {h ε : ℝ} (hh : 0 ≤ h) (hr : h ≤ dist x o) (hε : 0 < ε) :
    ∃ y : M, dist x y = h ∧ h - ε < dist x o - dist y o := by
  have hlt : riemannianEDist I x o < ENNReal.ofReal (dist x o + ε) := by
    rw [← IsRiemannianManifold.out (I := I), edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  obtain ⟨γ, h0, h1, hγ, hlength⟩ := exists_lt_of_riemannianEDist_lt hlt
  have hc : ContinuousOn (fun t => dist x (γ t)) (Icc 0 1) :=
    (continuous_const.dist continuous_id).comp_continuousOn hγ.continuousOn
  have hh' : h ∈ Icc (dist x (γ 0)) (dist x (γ 1)) := by
    simpa [h0, h1] using show h ∈ Icc 0 (dist x o) from ⟨hh, hr⟩
  obtain ⟨t, ht, hdist⟩ := intermediate_value_Icc zero_le_one hc hh'
  change dist x (γ t) = h at hdist
  refine ⟨γ t, hdist, ?_⟩
  have hleft := riemannianEDist_le_pathELength
    (I := I) (hγ.mono (Icc_subset_Icc_right ht.2)) h0 (rfl : γ t = γ t) ht.1
  have hright := riemannianEDist_le_pathELength
    (I := I) (hγ.mono (Icc_subset_Icc_left ht.1)) (rfl : γ t = γ t) h1 ht.2
  rw [← IsRiemannianManifold.out (I := I), edist_dist, hdist] at hleft
  rw [← IsRiemannianManifold.out (I := I), edist_dist] at hright
  have hsum : ENNReal.ofReal (h + dist (γ t) o) < ENNReal.ofReal (dist x o + ε) := by
    rw [ENNReal.ofReal_add hh dist_nonneg]
    exact (add_le_add hleft hright).trans_lt ((pathELength_add ht.1 ht.2).trans_lt hlength)
  have := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hsum
  linarith

theorem one_le_radial_local_bound {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
    {o x : M} (hxo : x ≠ o) {C : ℝ}
    (hC : ∀ᶠ y in 𝓝 x, dist x o - dist y o ≤ C * dist x y) :
    1 ≤ C := by
  by_contra! h
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hC
  let r := min (δ / 2) (dist x o)
  have hr : 0 < r := lt_min (by positivity) (dist_pos.mpr hxo)
  have hrδ : r < δ := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨y, hy, hdrop⟩ :=
    exists_radial_descent (I := I) o x hr.le (min_le_right _ _) (mul_pos (sub_pos.mpr h) hr)
  have hb : y ∈ Metric.ball x δ := by
    simpa [Metric.mem_ball, dist_comm y x, hy] using hrδ
  have hbound := hball hb
  change dist x o - dist y o ≤ C * dist x y at hbound
  rw [hy] at hbound
  nlinarith

end MO473603
