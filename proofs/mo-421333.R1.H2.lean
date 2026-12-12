import OMAReductions.R_mo_421333_R1

/-!
Compare two unions indexed by the same finite set of centres. The cells
cover the smaller disk and the essentially disjoint tiles fit in the
larger disk. A fixed loss in radius disappears in the density limit.
-/
open Set MeasureTheory Filter Metric OMA.S_mo_421333
open scoped ENNReal Topology

private theorem translatedArea (S : Set Plane) (u : Plane) :
    volume ((fun y => y + u) '' S) = volume S := by
  simp_rw [add_comm _ u]
  exact measure_vadd volume u S

private theorem diskLimit (P : Set (Set Plane)) (σ : ℝ≥0∞) (M : ℝ)
    (h : ∀ r : ℝ, σ * volume (ball (0 : Plane) (r - M)) ≤
      volume ((⋃₀ P) ∩ ball (0 : Plane) r)) : σ ≤ upperDensity P := by
  let d := Module.finrank ℝ Plane
  have t : Tendsto (fun r : ℝ => 1 - M / r) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := M)).div_atTop (show Tendsto (fun r : ℝ => r) atTop atTop from tendsto_id))
  have lim : Tendsto (fun r : ℝ => σ * ENNReal.ofReal ((1 - M / r)^d)) atTop (𝓝 σ) := by
    have e := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (t.pow d)
    simpa [Function.comp_def] using ENNReal.Tendsto.const_mul (a := σ) e (.inl (by simp))
  refine lim.limsup_eq.ge.trans (limsup_le_limsup ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ), t.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with r hr hs
  have pos := isOpen_ball.measure_pos volume (nonempty_ball.mpr hr : (ball (0 : Plane) r).Nonempty)
  apply (ENNReal.le_div_iff_mul_le (.inl pos.ne') (.inl measure_ball_lt_top.ne)).mpr
  rw [mul_assoc, ← Measure.addHaar_ball_mul_of_pos volume (0 : Plane)
    (show 0 < 1 - M / r from hs), sub_mul, one_mul, div_mul_cancel₀ _ hr.ne']
  exact h r

set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_mo_421333_R1.H2 := by
  intro L K W σ hL hK hW _ harea cover separate
  obtain ⟨a, ha⟩ := hK.isBounded.subset_ball 0
  obtain ⟨b, hb⟩ := hW.subset_ball 0
  apply diskLimit _ _ (a + b)
  intro r
  let I := {u : Plane | u ∈ L ∧ ‖u‖ ≤ r - a}
  let _ : Finite I := (hL (r - a)).to_subtype
  let cells (i : I) := (fun y => y + i.val) '' W
  let tiles (i : I) := (fun y => y + i.val) '' K
  have small : ball (0 : Plane) (r - (a + b)) ⊆ ⋃ i, cells i := by
    intro x hx
    obtain ⟨u, hu, y, hy, rfl⟩ := cover x
    have by' := hb hy
    simp only [mem_ball, dist_zero_right] at hx by'
    have uh : ‖u‖ ≤ r - a := by
      have hh := norm_sub_le (y + u) y
      rw [add_sub_cancel_left] at hh
      linarith
    exact mem_iUnion.mpr ⟨⟨u, hu, uh⟩, y, hy, rfl⟩
  have big : (⋃ i, tiles i) ⊆
      (⋃₀ {A | ∃ u ∈ L, A = ((fun y => y + u) '' K)}) ∩ ball (0 : Plane) r := by
    intro x hx
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hx
    refine ⟨mem_sUnion.mpr ⟨tiles i, ⟨_, i.property.1, rfl⟩, y, hy, rfl⟩, ?_⟩
    have ay := ha hy
    simp only [mem_ball, dist_zero_right] at ay ⊢
    exact (norm_add_le _ _).trans_lt (by linarith [i.property.2])
  have disj : Pairwise (Function.onFun (AEDisjoint volume) tiles) := by
    intro i j hij
    exact (separate _ i.property.1 _ j.property.1
      (fun eq => hij (Subtype.ext eq))).measure_zero volume
  refine le_trans (b := volume (⋃ i, tiles i)) ?_ (measure_mono big)
  rw [measure_iUnion₀ disj (fun i =>
    (hK.image (continuous_id.add (continuous_const (y := i.val)))).measurableSet.nullMeasurableSet)]
  refine le_trans (mul_le_mul_right (measure_mono small |>.trans (measure_iUnion_le cells)) σ) ?_
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  unfold cells tiles
  rwa [translatedArea, translatedArea]
