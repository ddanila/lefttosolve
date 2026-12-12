import Mathlib

namespace Erdos99Local

open Set

/-- A path crossing from one side of a track with strictly monotone first
coordinate to the other side meets that track. The second path must stay
within the projection of the track. -/
theorem monotone_track_meets {a b c d : ℝ}
    (track : Icc a b → ℝ × ℝ) (path : Icc c d → ℝ × ℝ)
    (ht : Continuous track) (hp : Continuous path)
    (hmono : StrictMono fun s => (track s).1)
    (hrange : ∀ t, ∃ s, (track s).1 = (path t).1)
    {slo shi : Icc a b} {tlo thi : Icc c d}
    (hxlo : (track slo).1 = (path tlo).1)
    (hxhi : (track shi).1 = (path thi).1)
    (hylo : (track slo).2 ≤ (path tlo).2)
    (hyhi : (path thi).2 ≤ (track shi).2) :
    ∃ s t, track s = path t := by
  let project : Icc a b → ℝ := fun s => (track s).1
  let e := Equiv.ofInjective project hmono.injective
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have he : Continuous e := ht.fst.subtype_mk _
  let home := he.homeoOfEquivCompactToT2
  let lift (t : Icc c d) : range project := ⟨(path t).1, hrange t⟩
  have hlift : Continuous lift := hp.fst.subtype_mk _
  have hproj (t : Icc c d) : (track (home.symm (lift t))).1 = (path t).1 := by
    exact congrArg Subtype.val (home.apply_symm_apply (lift t))
  let gap (t : Icc c d) := (track (home.symm (lift t))).2 - (path t).2
  have hgap : Continuous gap := (ht.snd.comp (home.symm.continuous.comp hlift)).sub hp.snd
  have hlo : gap tlo ≤ 0 := by
    have hs : home.symm (lift tlo) = slo := hmono.injective ((hproj tlo).trans hxlo.symm)
    dsimp [gap]
    rw [hs]
    linarith
  have hhi : 0 ≤ gap thi := by
    have hs : home.symm (lift thi) = shi := hmono.injective ((hproj thi).trans hxhi.symm)
    dsimp [gap]
    rw [hs]
    linarith
  let : PreconnectedSpace (Icc c d) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  obtain ⟨t, _, hz⟩ := isPreconnected_univ.intermediate_value
    (mem_univ tlo) (mem_univ thi) hgap.continuousOn ⟨hlo, hhi⟩
  exact ⟨home.symm (lift t), t, Prod.ext (hproj t) (sub_eq_zero.mp hz)⟩

private theorem track_projection_covers {a b : ℝ} (hab : a ≤ b)
    (track : Icc a b → ℝ × ℝ) (ht : Continuous track) {x : ℝ}
    (hx : (track ⟨a, left_mem_Icc.mpr hab⟩).1 ≤ x ∧
      x ≤ (track ⟨b, right_mem_Icc.mpr hab⟩).1) :
    ∃ s, (track s).1 = x := by
  let : PreconnectedSpace (Icc a b) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  obtain ⟨s, _, hs⟩ := isPreconnected_univ.intermediate_value
    (mem_univ (⟨a, left_mem_Icc.mpr hab⟩ : Icc a b))
    (mem_univ (⟨b, right_mem_Icc.mpr hab⟩ : Icc a b))
    ht.fst.continuousOn hx
  exact ⟨s, hs⟩

/-- The projection condition follows from bounds by the two ends of the track. -/
theorem monotone_track_meets_of_bounds {a b c d : ℝ} (hab : a ≤ b)
    (track : Icc a b → ℝ × ℝ) (path : Icc c d → ℝ × ℝ)
    (ht : Continuous track) (hp : Continuous path)
    (hmono : StrictMono fun s => (track s).1)
    (hbounds : ∀ t,
      (track ⟨a, left_mem_Icc.mpr hab⟩).1 ≤ (path t).1 ∧
        (path t).1 ≤ (track ⟨b, right_mem_Icc.mpr hab⟩).1)
    {slo shi : Icc a b} {tlo thi : Icc c d}
    (hxlo : (track slo).1 = (path tlo).1)
    (hxhi : (track shi).1 = (path thi).1)
    (hylo : (track slo).2 ≤ (path tlo).2)
    (hyhi : (path thi).2 ≤ (track shi).2) :
    ∃ s t, track s = path t := by
  exact monotone_track_meets track path ht hp hmono
    (fun t => track_projection_covers hab track ht (hbounds t)) hxlo hxhi hylo hyhi

/-- Supporting lines with opposite vertical normal components give the
two height comparisons needed for a track intersection. -/
theorem monotone_track_meets_of_support {a b c d : ℝ} (hab : a ≤ b)
    (track : Icc a b → ℝ × ℝ) (path : Icc c d → ℝ × ℝ)
    (ht : Continuous track) (hp : Continuous path)
    (hmono : StrictMono fun s => (track s).1)
    (hbounds : ∀ t,
      (track ⟨a, left_mem_Icc.mpr hab⟩).1 ≤ (path t).1 ∧
        (path t).1 ≤ (track ⟨b, right_mem_Icc.mpr hab⟩).1)
    {tlo thi : Icc c d} {u v w z : ℝ} (hv : 0 < v) (hz : z < 0)
    (hsup₁ : ∀ s, u * (track s).1 + v * (track s).2 ≤
      u * (path tlo).1 + v * (path tlo).2)
    (hsup₂ : ∀ s, w * (track s).1 + z * (track s).2 ≤
      w * (path thi).1 + z * (path thi).2) :
    ∃ s t, track s = path t := by
  have project (t : Icc c d) : ∃ s, (track s).1 = (path t).1 :=
    track_projection_covers hab track ht (hbounds t)
  obtain ⟨slo, hlo⟩ := project tlo
  obtain ⟨shi, hhi⟩ := project thi
  refine monotone_track_meets track path ht hp hmono project hlo hhi ?_ ?_
  · have hs := hsup₁ slo
    rw [hlo, add_le_add_iff_left] at hs
    exact (mul_le_mul_iff_right₀ hv).mp hs
  · have hs := hsup₂ shi
    rw [hhi, add_le_add_iff_left] at hs
    exact (mul_le_mul_iff_right₀ (neg_pos.mpr hz)).mp (by linarith only [hs])

/-- The two ends of a second track can be specified by one linear
functional, minimized at one end and maximized at the other. The
nonzero vertical coefficient means its support lines are transverse
to the vertical support lines of the first track. -/
theorem monotone_track_meets_of_opposite_supports {a b c d : ℝ} (hab : a ≤ b)
    (track : Icc a b → ℝ × ℝ) (path : Icc c d → ℝ × ℝ)
    (ht : Continuous track) (hp : Continuous path)
    (hmono : StrictMono fun s => (track s).1)
    (hbounds : ∀ t,
      (track ⟨a, left_mem_Icc.mpr hab⟩).1 ≤ (path t).1 ∧
        (path t).1 ≤ (track ⟨b, right_mem_Icc.mpr hab⟩).1)
    {tmin tmax : Icc c d} {u v : ℝ} (hv : v ≠ 0)
    (hsupport : ∀ s,
      u * (path tmin).1 + v * (path tmin).2 ≤ u * (track s).1 + v * (track s).2 ∧
      u * (track s).1 + v * (track s).2 ≤ u * (path tmax).1 + v * (path tmax).2) :
    ∃ s t, track s = path t := by
  rcases lt_or_gt_of_ne hv with hneg | hpos
  · exact monotone_track_meets_of_support hab track path ht hp hmono hbounds
      (neg_pos.mpr hneg) hneg
      (fun s => show -u * (track s).1 + -v * (track s).2 ≤
        -u * (path tmin).1 + -v * (path tmin).2 by linarith only [(hsupport s).1])
      (fun s => (hsupport s).2)
  · exact monotone_track_meets_of_support hab track path ht hp hmono hbounds
      hpos (neg_neg_of_pos hpos)
      (fun s => (hsupport s).2)
      (fun s => show -u * (track s).1 + -v * (track s).2 ≤
        -u * (path tmin).1 + -v * (path tmin).2 by linarith only [(hsupport s).1])

#print axioms monotone_track_meets_of_opposite_supports
#print axioms monotone_track_meets_of_support
#print axioms monotone_track_meets_of_bounds
#print axioms monotone_track_meets

end Erdos99Local
