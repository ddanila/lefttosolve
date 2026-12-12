import Mathlib

namespace Erdos99Local

open Set Order AffineMap

/-- The union of the consecutive midpoint segments is a continuous graph
over the interval of their strictly ordered projections. The final index
contributes a singleton, so this also handles a sequence of one point. -/
theorem interpolate_track {n : ℕ} (p : Fin (n + 1) → ℝ × ℝ)
    (hp : StrictMono fun i => (p i).1) :
    ∃ track : Icc (p 0).1 (p (Fin.last n)).1 → ℝ × ℝ,
      Continuous track ∧ (∀ t, (track t).1 = t.val) ∧
        range track = ⋃ i, segment ℝ (p i) (p (succ i)) := by
  let piece (i : Fin (n + 1)) := segment ℝ (p i) (p (succ i))
  let chain := ⋃ i, piece i
  have hc : IsCompact chain := by
    apply isCompact_iUnion
    intro i
    change IsCompact (segment ℝ (p i) (p (succ i)))
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (by rw [coe_lineMap]; fun_prop)
  have hconn : IsPreconnected chain := IsPreconnected.iUnion_of_chain
    (fun i => (show Convex ℝ (piece i) from convex_segment (p i) (p (succ i))).isPreconnected)
    (fun i => ⟨p (succ i), right_mem_segment _ _ _, left_mem_segment _ _ _⟩)
  have project {i} {q : ℝ × ℝ} (hq : q ∈ piece i) :
      (p i).1 ≤ q.1 ∧ q.1 ≤ (p (succ i)).1 := by
    obtain ⟨t, ht, rfl⟩ := (segment_eq_image_lineMap ℝ _ _).subset hq
    rw [fst_lineMap, lineMap_apply_ring']
    have h := hp.monotone (le_succ i)
    constructor <;> nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr h),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h)]
  have uniqueOn {i} {q r : ℝ × ℝ} (hq : q ∈ piece i) (hr : r ∈ piece i)
      (heq : q.1 = r.1) : q = r := by
    obtain ⟨s, _, rfl⟩ := (segment_eq_image_lineMap ℝ _ _).subset hq
    obtain ⟨t, _, rfl⟩ := (segment_eq_image_lineMap ℝ _ _).subset hr
    simp only [fst_lineMap, lineMap_apply_ring'] at heq
    have h : (s - t) * ((p (succ i)).1 - (p i).1) = 0 := by linarith
    rcases mul_eq_zero.mp h with h | h
    · rw [sub_eq_zero.mp h]
    · have hidx := hp.injective (sub_eq_zero.mp h)
      simp [hidx]
  have projectInjective : InjOn Prod.fst chain := by
    intro q hq r hr heq
    obtain ⟨i, hi⟩ := mem_iUnion.mp hq
    obtain ⟨j, hj⟩ := mem_iUnion.mp hr
    have ordered {i j} {q r : ℝ × ℝ} (hi : q ∈ piece i) (hj : r ∈ piece j)
        (heq : q.1 = r.1) (hij : i ≤ j) : q = r := by
      rcases hij.eq_or_lt with rfl | hij
      · exact uniqueOn hi hj heq
      have h := hp.monotone (succ_le_of_lt hij)
      have hq := (project hi).2
      have hr := (project hj).1
      have hs : succ i = j := hp.injective (by linarith)
      have e₁ := uniqueOn hi (right_mem_segment ℝ (p i) (p (succ i))) (by linarith)
      have e₂ := uniqueOn hj (left_mem_segment ℝ (p j) (p (succ j))) (by linarith)
      exact e₁.trans ((congrArg p hs).trans e₂.symm)
    rcases le_total i j with hij | hji
    · exact ordered hi hj heq hij
    · exact (ordered hj hi heq.symm hji).symm
  have point (i : Fin (n + 1)) : p i ∈ chain :=
    mem_iUnion.mpr ⟨i, left_mem_segment ℝ _ _⟩
  have image_eq : Prod.fst '' chain = Icc (p 0).1 (p (Fin.last n)).1 := by
    apply Subset.antisymm
    · rintro x ⟨q, hq, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hq
      exact ⟨(hp.monotone (Fin.zero_le i)).trans (project hi).1,
        (project hi).2.trans (hp.monotone (Fin.le_last _))⟩
    · exact hconn.intermediate_value (point 0) (point (Fin.last n))
        continuous_fst.continuousOn
  let forward : chain → Icc (p 0).1 (p (Fin.last n)).1 :=
    fun q => ⟨q.val.1, image_eq.subset (mem_image_of_mem _ q.property)⟩
  have hf : Function.Bijective forward := by
    constructor
    · intro q r h
      exact Subtype.ext (projectInjective q.property r.property (congrArg Subtype.val h))
    · intro x
      obtain ⟨q, hq, hx⟩ := image_eq.superset x.property
      exact ⟨⟨q, hq⟩, Subtype.ext hx⟩
  let e := Equiv.ofBijective forward hf
  let : CompactSpace chain := isCompact_iff_compactSpace.mp hc
  have he : Continuous e := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  let home := he.homeoOfEquivCompactToT2
  refine ⟨fun x => (home.symm x).val, continuous_subtype_val.comp home.symm.continuous, ?_, ?_⟩
  · intro x
    exact congrArg Subtype.val (home.apply_symm_apply x)
  · ext q
    constructor
    · rintro ⟨x, rfl⟩
      exact (home.symm x).property
    · intro hq
      exact ⟨home ⟨q, hq⟩, congrArg Subtype.val (home.symm_apply_apply ⟨q, hq⟩)⟩

#print axioms interpolate_track

end Erdos99Local
