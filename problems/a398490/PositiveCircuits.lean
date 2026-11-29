import Mathlib

namespace A398490

/-- A finite support and its coefficients form a positive dependence that
has positive total gain. -/
def DenseRelation {ι τ : Type*} (v : ι → τ → ℝ) (gain : ι → ℝ)
    (s : Finset ι) (w : ι → ℝ) : Prop :=
  (∀ i ∈ s, 0 < w i) ∧ (∀ c, ∑ i ∈ s, w i * v i c = 0) ∧
    0 < ∑ i ∈ s, w i * gain i

/-- A positive dependence of positive gain contains one whose support
cannot be reduced while retaining positive gain. -/
theorem exists_minimal_dense_relation {ι τ : Type*} (v : ι → τ → ℝ) (gain : ι → ℝ)
    (s : Finset ι) (w : ι → ℝ) (hw : DenseRelation v gain s w) :
    ∃ t ⊆ s, ∃ u : ι → ℝ, DenseRelation v gain t u ∧
      ∀ l ⊂ t, ¬ ∃ z : ι → ℝ, DenseRelation v gain l z := by
  classical
  induction s using Finset.strongInduction generalizing w with
  | H s ih =>
    by_cases h : ∃ t ⊂ s, ∃ u : ι → ℝ, DenseRelation v gain t u
    · obtain ⟨t, ht, u, hu⟩ := h
      obtain ⟨l, hlt, z, hz, hmin⟩ := ih t ht u hu
      exact ⟨l, hlt.trans ht.le, z, hz, hmin⟩
    · exact ⟨s, Finset.Subset.refl _, w, hw, fun t ht hu => h ⟨t, ht, hu⟩⟩

/-- Moving along a balanced direction of nonnegative gain until a first
coefficient vanishes preserves the relation and its positive gain. -/
theorem shorten_dense_relation {ι τ : Type*} (v : ι → τ → ℝ) (gain : ι → ℝ)
    (s : Finset ι) (w z : ι → ℝ) (hw : DenseRelation v gain s w)
    (hz : ∀ c, ∑ i ∈ s, z i * v i c = 0)
    (hgain : 0 ≤ ∑ i ∈ s, z i * gain i)
    (hnegative : ∃ j ∈ s, z j < 0) :
    ∃ t ⊂ s, ∃ u : ι → ℝ, DenseRelation v gain t u := by
  classical
  let negative := s.filter (fun i => z i < 0)
  have hne : negative.Nonempty := by
    obtain ⟨j, hj, hn⟩ := hnegative
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hn⟩⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image negative (fun i => w i / (-z i)) hne
  have hj' := Finset.mem_filter.mp hj
  let step := w j / (-z j)
  have hstep : 0 < step := div_pos (hw.1 j hj'.1) (neg_pos.mpr hj'.2)
  let u : ι → ℝ := fun i => w i + step * z i
  have hu (i : ι) (hi : i ∈ s) : 0 ≤ u i := by
    by_cases hneg : z i < 0
    · have hle := hmin i (Finset.mem_filter.mpr ⟨hi, hneg⟩)
      have hs := (le_div_iff₀ (neg_pos.mpr hneg)).mp hle
      change step * (-z i) ≤ w i at hs
      change 0 ≤ w i + step * z i
      linarith
    · exact add_nonneg (hw.1 i hi).le (mul_nonneg hstep.le (le_of_not_gt hneg))
  have hjzero : u j = 0 := by
    have hne' : -z j ≠ 0 := (neg_pos.mpr hj'.2).ne'
    have he : step * (-z j) = w j := div_mul_cancel₀ _ hne'
    change w j + step * z j = 0
    linarith
  let t := s.filter (fun i => 0 < u i)
  have hts : t ⊂ s := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
    intro h
    have hjt : j ∈ t := h.symm ▸ hj'.1
    exact (ne_of_gt (Finset.mem_filter.mp hjt).2) hjzero
  have hsum (f : ι → ℝ) :
      ∑ i ∈ t, u i * f i = (∑ i ∈ s, w i * f i) + step * (∑ i ∈ s, z i * f i) := by
    rw [Finset.sum_filter]
    calc
      _ = ∑ i ∈ s, u i * f i := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases hp : 0 < u i
        · rw [if_pos hp]
        · have hz' : u i = 0 := le_antisymm (le_of_not_gt hp) (hu i hi)
          simp [hz']
      _ = _ := by
        simp only [u, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  refine ⟨t, hts, u, fun i hi => (Finset.mem_filter.mp hi).2, fun c => ?_, ?_⟩
  · rw [hsum, hw.2.1 c, hz c]
    simp
  · rw [hsum]
    exact add_pos_of_pos_of_nonneg hw.2.2 (mul_nonneg hstep.le hgain)

private theorem negative_of_nonzero_zero_sum {ι : Type*} (s : Finset ι)
    (z : ι → ℝ) (hmass : ∑ i ∈ s, z i = 0) (hnz : ∃ i ∈ s, z i ≠ 0) :
    ∃ j ∈ s, z j < 0 := by
  by_contra! hn
  obtain ⟨i, hi, hne⟩ := hnz
  exact hne ((Finset.sum_eq_zero_iff_of_nonneg hn).mp hmass i hi)

/-- A minimal positive relation admits no nonzero balanced variation
that preserves its total mass. -/
theorem minimal_dense_relation_mass_unique {ι τ : Type*} (v : ι → τ → ℝ) (gain : ι → ℝ)
    (s : Finset ι) (w : ι → ℝ) (hw : DenseRelation v gain s w)
    (hmin : ∀ t ⊂ s, ¬ ∃ u : ι → ℝ, DenseRelation v gain t u)
    (z : ι → ℝ) (hz : ∀ c, ∑ i ∈ s, z i * v i c = 0)
    (hmass : ∑ i ∈ s, z i = 0) : ∀ i ∈ s, z i = 0 := by
  by_contra! hne
  suffices hbad : ∃ t ⊂ s, ∃ u : ι → ℝ, DenseRelation v gain t u by
    obtain ⟨t, ht, hu⟩ := hbad
    exact hmin t ht hu
  by_cases hgain : 0 ≤ ∑ i ∈ s, z i * gain i
  · exact shorten_dense_relation v gain s w z hw hz hgain
      (negative_of_nonzero_zero_sum s z hmass hne)
  · have hm : ∑ i ∈ s, (-z i) = 0 := by simp [hmass]
    apply shorten_dense_relation v gain s w (fun i => -z i) hw
    · intro c
      simp only [neg_mul, Finset.sum_neg_distrib, hz c, neg_zero]
    · simp only [neg_mul, Finset.sum_neg_distrib, neg_nonneg]
      exact le_of_not_ge hgain
    · apply negative_of_nonzero_zero_sum s _ hm
      simpa only [neg_ne_zero] using hne

/-- Every balanced vector on a minimal dense support is a scalar
multiple of its positive coefficients. -/
theorem minimal_dense_relation_proportional {ι τ : Type*} (v : ι → τ → ℝ) (gain : ι → ℝ)
    (s : Finset ι) (w : ι → ℝ) (hw : DenseRelation v gain s w)
    (hmin : ∀ t ⊂ s, ¬ ∃ u : ι → ℝ, DenseRelation v gain t u)
    (z : ι → ℝ) (hz : ∀ c, ∑ i ∈ s, z i * v i c = 0) :
    ∃ q : ℝ, ∀ i ∈ s, z i = q*w i := by
  have hnonempty : s.Nonempty := by
    by_contra! h
    have he := hw.2.2
    simp [h] at he
  have hmass : 0 < ∑ i ∈ s, w i := Finset.sum_pos hw.1 hnonempty
  let q := (∑ i ∈ s, z i) / (∑ i ∈ s, w i)
  let g := fun i => z i - q*w i
  have hg (c : τ) : ∑ i ∈ s, g i * v i c = 0 := by
    simp only [g, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, hz c, hw.2.1 c,
      mul_zero, sub_zero]
  have hg0 : ∑ i ∈ s, g i = 0 := by
    simp only [g, Finset.sum_sub_distrib, ← Finset.mul_sum, q,
      div_mul_cancel₀ _ hmass.ne', sub_self]
  refine ⟨q, fun i hi => ?_⟩
  exact sub_eq_zero.mp (minimal_dense_relation_mass_unique v gain s w hw hmin g hg hg0 i hi)

/-- There are at most one more supported coefficients than ambient
coordinates in a minimal positive relation. -/
theorem minimal_dense_relation_card {ι : Type*} {n : ℕ}
    (v : ι → Fin n → ℝ) (gain : ι → ℝ) (s : Finset ι) (w : ι → ℝ)
    (hw : DenseRelation v gain s w)
    (hmin : ∀ t ⊂ s, ¬ ∃ u : ι → ℝ, DenseRelation v gain t u) :
    s.card ≤ n+1 := by
  classical
  let lifted : s → (Fin n → ℝ) × ℝ := fun i => (v i, 1)
  have hind : LinearIndependent ℝ lifted := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    let z : ι → ℝ := fun j => if h : j ∈ s then g ⟨j, h⟩ else 0
    have hz (j : s) : z j = g j := dif_pos j.property
    have hbalance (c : Fin n) : ∑ j ∈ s, z j * v j c = 0 := by
      rw [← Finset.sum_coe_sort s]
      let L : ((Fin n → ℝ) × ℝ) →+ ℝ :=
        { toFun := fun p => p.1 c, map_zero' := rfl, map_add' := fun _ _ => rfl }
      have hc := congrArg L hg
      rw [map_sum, map_zero] at hc
      simpa [L, lifted, hz, smul_eq_mul] using hc
    have hmass : ∑ j ∈ s, z j = 0 := by
      rw [← Finset.sum_coe_sort s]
      have hc := congrArg (AddMonoidHom.snd (Fin n → ℝ) ℝ) hg
      rw [map_sum, map_zero] at hc
      simpa [lifted, hz] using hc
    rw [← hz i]
    exact minimal_dense_relation_mass_unique v gain s w hw hmin z hbalance hmass i i.property
  simpa [Module.finrank_prod, Module.finrank_pi] using hind.fintype_card_le_finrank

end A398490
