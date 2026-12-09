import Mathlib

namespace OMA.AlonTarsi

abbrev Label := ZMod 2 × ZMod 2

private def matrixMap (m : Label × Label) (v : Label) : Label :=
  (m.1.1 * v.1 + m.1.2 * v.2, m.2.1 * v.1 + m.2.2 * v.2)

private def matrixHom (m : Label × Label) : Label →+ Label where
  toFun := matrixMap m
  map_zero' := by simp [matrixMap]
  map_add' x y := by
    ext <;> simp [matrixMap, mul_add] <;> ring

/-- Two nonzero binary flow labels can be aligned without introducing a zero label. -/
theorem align_labels (a b : Label) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ T : Label →+ Label, T b = a ∧ ∀ x : Label, x ≠ 0 → T x ≠ 0 := by
  have table : ∀ a b : Label, a ≠ 0 → b ≠ 0 →
      ∃ m : Label × Label, matrixMap m b = a ∧
        ∀ x : Label, x ≠ 0 → matrixMap m x ≠ 0 := by decide +kernel
  obtain ⟨m, hm, hn⟩ := table a b ha hb
  exact ⟨matrixHom m, hm, hn⟩

private theorem eq_of_sum_zero (a b : Label) (h : a + b = 0) : a = b :=
  (by decide +kernel : ∀ a b : Label, a + b = 0 → a = b) a b h

/-- A two-edge separator can be glued when each original incidence set is retained
on one side and the two local labelings are even on that incidence set. -/
theorem glue_two_edges {E V : Type*} [DecidableEq E]
    (left right : Finset E) (e f : E) (incidence : V → Finset E)
    (overlap : left ∩ right = {e, f})
    (hl : E → Label) (hr : E → Label)
    (hl_ne : ∀ i ∈ left, hl i ≠ 0) (hr_ne : ∀ i ∈ right, hr i ≠ 0)
    (hl_cut : hl e + hl f = 0) (hr_cut : hr e + hr f = 0)
    (localParity : ∀ v, (incidence v ⊆ left ∧ ∑ i ∈ incidence v, hl i = 0) ∨
      (incidence v ⊆ right ∧ ∑ i ∈ incidence v, hr i = 0)) :
    ∃ h : E → Label, (∀ i ∈ left ∪ right, h i ≠ 0) ∧
      ∀ v, ∑ i ∈ incidence v, h i = 0 := by
  have he : e ∈ left ∩ right := by rw [overlap]; simp
  obtain ⟨T, hT, hT_ne⟩ := align_labels (hl e) (hr e)
    (hl_ne e (Finset.mem_inter.mp he).1) (hr_ne e (Finset.mem_inter.mp he).2)
  have agree (i : E) (hi : i ∈ left ∩ right) : hl i = T (hr i) := by
    rw [overlap] at hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hT.symm
    · obtain rfl := Finset.mem_singleton.mp hi
      rw [← eq_of_sum_zero _ _ hl_cut, ← eq_of_sum_zero _ _ hr_cut]
      exact hT.symm
  let h : E → Label := fun i => if i ∈ left then hl i else T (hr i)
  have onLeft (i : E) (hi : i ∈ left) : h i = hl i := by simp [h, hi]
  have onRight (i : E) (hi : i ∈ right) : h i = T (hr i) := by
    by_cases hli : i ∈ left
    · rw [onLeft i hli, agree i (Finset.mem_inter.mpr ⟨hli, hi⟩)]
    · simp [h, hli]
  refine ⟨h, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact onLeft i hi ▸ hl_ne i hi
    · rw [onRight i hi]
      exact hT_ne _ (hr_ne i hi)
  · intro v
    rcases localParity v with ⟨hs, hz⟩ | ⟨hs, hz⟩
    · exact (Finset.sum_congr rfl fun i hi => onLeft i (hs hi)).trans hz
    · calc
        ∑ i ∈ incidence v, h i = ∑ i ∈ incidence v, T (hr i) :=
          Finset.sum_congr rfl fun i hi => onRight i (hs hi)
        _ = 0 := by rw [← map_sum, hz, map_zero]

end OMA.AlonTarsi
