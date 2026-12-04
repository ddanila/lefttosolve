import Mathlib
-- This fragment follows Radial.lean in the combined checker input.

namespace MO473603

open MeasureTheory Set
open scoped ENNReal

noncomputable def signOn (S : Set ℝ) : ℝ → ℝ := by
  classical
  exact S.piecewise (fun _ => 1) (fun _ => -1)

theorem scalar_of_split (S : Set ℝ) (hS : MeasurableSet S)
    (hs : ∀ a b : ℝ, a < b → volume (Ioc a b ∩ S) ≠ 0 ∧ volume (Ioc a b ∩ Sᶜ) ≠ 0) :
    ∃ f : ℝ → ℝ,
      (∀ a b, a ≠ b → |f a - f b| < |a - b|) ∧
      ∀ᵐ x ∂volume, ∃ d : ℝ, HasDerivAt f d x ∧ |d| = 1 := by
  classical
  let g := signOn S
  let f (x : ℝ) := ∫ t in (0 : ℝ)..x, g t
  have hm : Measurable g := measurable_const.piecewise hS measurable_const
  have hn (x : ℝ) : |g x| = 1 := by
    change |signOn S x| = 1
    by_cases hx : x ∈ S <;> simp [signOn, hx]
  have hg : LocallyIntegrable g volume :=
    (locallyIntegrable_const (1 : ℝ)).mono hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using (hn x).le)
  have hi (a b : ℝ) : IntervalIntegrable g volume a b := by
    exact intervalIntegrable_iff.mpr ((hg.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hforward (a b : ℝ) (hab : a < b) : |f b - f a| < b - a := by
    have hf : f b - f a = ∫ x in a..b, g x := by
      exact intervalIntegral.integral_interval_sub_left (hi 0 b) (hi 0 a)
    have h₁ : (∫ x in a..b, g x) < ∫ _ in a..b, (1 : ℝ) := by
      refine intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero
        hab.le (hi a b) intervalIntegrable_const
        (Filter.Eventually.of_forall fun x => (abs_le.mp (hn x).le).2) ?_
      rw [Measure.restrict_apply (measurableSet_lt hm measurable_const)]
      exact mt (measure_mono_null (by
        intro x hx
        refine ⟨?_, hx.1⟩
        change signOn S x < 1
        have hxS : x ∉ S := hx.2
        simp [signOn, hxS])) (hs a b hab).2
    have h₂ : (∫ _ in a..b, (-1 : ℝ)) < ∫ x in a..b, g x := by
      refine intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero
        hab.le intervalIntegrable_const (hi a b)
        (Filter.Eventually.of_forall fun x => (abs_le.mp (hn x).le).1) ?_
      rw [Measure.restrict_apply (measurableSet_lt measurable_const hm)]
      exact mt (measure_mono_null (by
        intro x hx
        refine ⟨?_, hx.1⟩
        change -1 < signOn S x
        simp [signOn, hx.2])) (hs a b hab).1
    rw [hf, abs_lt]
    simpa using And.intro h₂ h₁
  refine ⟨f, ?_, ?_⟩
  · intro a b hab
    rcases lt_or_gt_of_ne hab with h | h
    · rw [abs_sub_comm (f a), abs_sub_comm a, abs_of_nonneg (sub_nonneg.mpr h.le)]
      exact hforward a b h
    · rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
      exact hforward b a h
  · filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hg] with x hx
    exact ⟨g x, hx 0, hn x⟩

theorem compact_positive_nowhereDense {U : Set ℝ} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ K ⊆ U, IsCompact K ∧ Disjoint K (range ((↑) : ℚ → ℝ)) ∧ 0 < volume K := by
  let Q : Set ℝ := range ((↑) : ℚ → ℝ)
  have hc : Q.Countable := countable_range _
  have hp : 0 < volume (U \ Q) := by
    rw [measure_sdiff_null (hc.measure_zero volume)]
    exact hU.measure_pos volume hne
  obtain ⟨K, hKU, hK, hpos⟩ :=
    (hU.measurableSet.diff hc.measurableSet).exists_lt_isCompact (μ := volume) hp
  exact ⟨K, hKU.trans sdiff_subset, hK, disjoint_left.mpr fun _ hx => (hKU hx).2, hpos⟩

theorem exists_split_set :
    ∃ S : Set ℝ, MeasurableSet S ∧
      ∀ a b : ℝ, a < b → volume (Ioc a b ∩ S) ≠ 0 ∧ volume (Ioc a b ∩ Sᶜ) ≠ 0 := by
  classical
  let Q : Set ℝ := range ((↑) : ℚ → ℝ)
  let R := {ab : ℚ × ℚ // ab.1 < ab.2}
  let _ : Nonempty R := ⟨⟨(0, 1), by norm_num⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat R
  let U (i : ℕ) : Set ℝ := Ioo ((e i).val.1 : ℝ) ((e i).val.2 : ℝ)
  have hopen (i : ℕ) : IsOpen (U i) := isOpen_Ioo
  have hne (i : ℕ) : (U i).Nonempty := nonempty_Ioo.mpr (by exact_mod_cast (e i).property)
  let C := {K : Set ℝ // IsCompact K ∧ Disjoint K Q}
  have hchoose (n : ℕ) (W : C) :
      ∃ K : C, K.val ⊆ U (n / 2) \ W.val ∧ 0 < volume K.val := by
    have hW : IsClosed W.val := W.property.1.isClosed
    obtain ⟨x, hx, hxQ⟩ := Rat.denseRange_cast.inter_open_nonempty _ (hopen (n / 2)) (hne (n / 2))
    have hxW : x ∉ W.val := fun h => (disjoint_left.mp W.property.2 h hxQ)
    obtain ⟨K, hK, hc, hd, hp⟩ :=
      compact_positive_nowhereDense ((hopen (n / 2)).sdiff hW) ⟨x, hx, hxW⟩
    exact ⟨⟨K, hc, hd⟩, hK, hp⟩
  choose pick hsub hpos using hchoose
  let W : ℕ → C := Nat.rec ⟨∅, isCompact_empty, empty_disjoint _⟩ fun n w =>
    ⟨w.val ∪ (pick n w).val, w.property.1.union (pick n w).property.1,
      disjoint_union_left.mpr ⟨w.property.2, (pick n w).property.2⟩⟩
  let K (i : ℕ) : Set ℝ := (pick i (W i)).val
  have hW (i : ℕ) : (W (i+1)).val = (W i).val ∪ K i := rfl
  have hmono : Monotone (fun i => (W i).val) :=
    monotone_nat_of_le_succ (fun i => (hW i).symm ▸ subset_union_left)
  have hK (i : ℕ) : K i ⊆ U (i / 2) \ (W i).val := hsub i (W i)
  have hd {i j : ℕ} (h : i < j) : Disjoint (K i) (K j) := by
    apply disjoint_left.mpr
    intro x hxi hxj
    have hmem : x ∈ (W (i+1)).val := by rw [hW]; exact Or.inr hxi
    exact (hK j hxj).2 (hmono h hmem)
  let S := ⋃ i : ℕ, K (2*i)
  refine ⟨S, MeasurableSet.iUnion (fun i => (pick (2*i) (W (2*i))).property.1.isClosed.measurableSet), ?_⟩
  intro a b hab
  obtain ⟨r, har, hrb⟩ := exists_rat_btwn hab
  obtain ⟨s, hrs, hsb⟩ := exists_rat_btwn hrb
  have hrs' : r < s := by exact_mod_cast hrs
  obtain ⟨i, hi⟩ := he ⟨(r,s), hrs'⟩
  have hui : U i ⊆ Ioc a b := by
    unfold U
    rw [hi]
    exact fun x hx => ⟨har.trans hx.1, hx.2.le.trans hsb.le⟩
  have hKi : K (2*i) ⊆ U i := by
    have hz := (hK (2*i)).trans sdiff_subset
    rwa [show 2*i/2 = i by omega] at hz
  have hKj : K (2*i+1) ⊆ U i := by
    have hz := (hK (2*i+1)).trans sdiff_subset
    rwa [show (2*i+1)/2 = i by omega] at hz
  constructor
  · exact ((hpos (2*i) (W (2*i))).trans_le
      (measure_mono (subset_inter (hKi.trans hui) (subset_iUnion (fun j => K (2*j)) i)))).ne'
  · have hcompl : K (2*i+1) ⊆ Sᶜ := by
      intro x hx hxS
      obtain ⟨j, hj⟩ := mem_iUnion.mp hxS
      rcases lt_or_gt_of_ne (show 2*i+1 ≠ 2*j by omega) with h | h
      · exact disjoint_left.mp (hd h) hx hj
      · exact disjoint_left.mp (hd h) hj hx
    exact ((hpos (2*i+1) (W (2*i+1))).trans_le
      (measure_mono (subset_inter (hKj.trans hui) hcompl))).ne'

theorem exists_scalar :
    ∃ f : ℝ → ℝ,
      (∀ a b, a ≠ b → |f a - f b| < |a - b|) ∧
      ∀ᵐ x ∂volume, ∃ d : ℝ, HasDerivAt f d x ∧ |d| = 1 := by
  obtain ⟨S, hm, hs⟩ := exists_split_set
  exact scalar_of_split S hm hs

theorem exists_shifted_scalar {M : Type*} [MeasurableSpace M] (μ ν : Measure M)
    [SFinite ν] (hμ : μ ≪ ν) (r : M → ℝ) (hr : Measurable r) :
    ∃ (f : ℝ → ℝ) (t : ℝ),
      (∀ a b, a ≠ b → |f a - f b| < |a - b|) ∧
      ∀ᵐ x ∂μ, ∃ d : ℝ, HasDerivAt f d (t + r x) ∧ |d| = 1 := by
  obtain ⟨f, hstrict, hderiv⟩ := exists_scalar
  let G : Set ℝ := {x | ∃ d : ℝ, HasDerivAt f d x ∧ |d| = 1}
  have hnull : volume Gᶜ = 0 := ae_iff.mp hderiv
  obtain ⟨N, hN, hm, hz⟩ := exists_measurable_superset_of_null hnull
  have hgood : ∀ᵐ t ∂volume, t ∈ Nᶜ := ae_iff.mpr (by simpa using hz)
  obtain ⟨t, ht⟩ := exists_translate μ ν hμ r hr Nᶜ hm.compl hgood
  refine ⟨f, t, hstrict, ?_⟩
  filter_upwards [ht] with x hx
  by_contra hn
  exact hx (hN hn)

end MO473603
