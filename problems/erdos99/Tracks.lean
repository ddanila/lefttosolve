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
    (hylo : (track slo).2 < (path tlo).2)
    (hyhi : (path thi).2 < (track shi).2) :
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
    (hylo : (track slo).2 < (path tlo).2)
    (hyhi : (path thi).2 < (track shi).2) :
    ∃ s t, track s = path t := by
  refine monotone_track_meets track path ht hp hmono ?_ hxlo hxhi hylo hyhi
  intro t
  let : PreconnectedSpace (Icc a b) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  obtain ⟨s, _, hs⟩ := isPreconnected_univ.intermediate_value
    (mem_univ (⟨a, left_mem_Icc.mpr hab⟩ : Icc a b))
    (mem_univ (⟨b, right_mem_Icc.mpr hab⟩ : Icc a b))
    ht.fst.continuousOn (hbounds t)
  exact ⟨s, hs⟩

#print axioms monotone_track_meets_of_bounds
#print axioms monotone_track_meets

end Erdos99Local
