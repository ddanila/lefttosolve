import Classification

open OMA.S_oeis_a389392

namespace A389392

/-- Keep the increasing representative when two alternating tuples
describe the same shape set. -/
def CanonicalSplit (a b c d : ℕ) : Prop :=
  a = c → b = d → a ≤ b

abbrev SplitLengths := ℕ × ℕ × ℕ × ℕ

def splitLengthShapes (p : SplitLengths) : Finset Shape :=
  splitShapes p.1 p.2.1 p.2.2.1 p.2.2.2

noncomputable def splitLengths (n : ℕ) : Finset SplitLengths := by
  classical
  let r := Finset.range (n + 1)
  exact (r ×ˢ r ×ˢ r ×ˢ r).filter fun (a, b, c, d) =>
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a + b + c + d = n ∧
      ¬ degenerate a b c d ∧ CanonicalSplit a b c d

theorem mem_splitLengths {n a b c d : ℕ} :
    (a, b, c, d) ∈ splitLengths n ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a + b + c + d = n ∧
        ¬ degenerate a b c d ∧ CanonicalSplit a b c d := by
  simp only [splitLengths, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact And.right
  · rintro h
    have hn := h.2.2.2.2.1
    exact ⟨⟨by omega, by omega, by omega, by omega⟩, h⟩

private theorem split_shape_injective (n : ℕ) : Set.InjOn splitLengthShapes ↑(splitLengths n) := by
  rintro ⟨a, b, c, d⟩ hp ⟨A, B, C, D⟩ hq h
  obtain ⟨ha, hb, hc, hd, hn, hv, hcan⟩ := mem_splitLengths.mp hp
  obtain ⟨hA, hB, hC, hD, hN, hV, hCan⟩ := mem_splitLengths.mp hq
  rcases split_collision ha hb hc hd hA hB hD hv (hn.trans hN.symm) h with
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨hac, hbd, hAb, hBa, hCb, hDa⟩
  · rfl
  · have hab : a = b := le_antisymm (hcan hac hbd)
      (by simpa [hAb, hBa] using hCan (hAb.trans hCb.symm) (hBa.trans hDa.symm))
    simp [← hac, ← hbd, hAb, hBa, hCb, hDa, hab]

theorem splitShapeSets_eq_image (n : ℕ) :
    splitShapeSets n = (splitLengths n).image splitLengthShapes := by
  classical
  ext s
  rw [Finset.mem_image]
  change s ∈ (((shapesUpTo n).powersetCard 4).filter (SplitFamily n)) ↔ _
  rw [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨_, hc⟩, a, b, c, d, ha, hb, hpos, hd, hn, rfl⟩
    have hv := (split_card_four_iff ha).mp hc
    by_cases hcan : CanonicalSplit a b c d
    · exact ⟨(a, b, c, d), mem_splitLengths.mpr ⟨ha, hb, hpos, hd, hn.symm, hv, hcan⟩, rfl⟩
    · simp only [CanonicalSplit, Classical.not_imp, not_le] at hcan
      obtain ⟨hac, hbd, hba⟩ := hcan
      subst c
      subst d
      have he := split_alternating b a
      have hv' : ¬ degenerate b a b a := (split_card_four_iff hb).mp (by rw [he]; exact hc)
      exact ⟨(b, a, b, a), mem_splitLengths.mpr
        ⟨hb, ha, hb, ha, by omega, hv', fun _ _ => hba.le⟩, he⟩
  · rintro ⟨⟨a, b, c, d⟩, hp, rfl⟩
    obtain ⟨ha, hb, hc, hd, hn, hv, _⟩ := mem_splitLengths.mp hp
    have hcard := (split_card_four_iff ha).mpr hv
    have hf : SplitFamily n (splitLengthShapes (a, b, c, d)) :=
      ⟨a, b, c, d, ha, hb, hc, hd, hn.symm, rfl⟩
    have hmem := (mem_tiling_shapes_iff (n := n)).mpr ⟨hcard, Or.inl hf⟩
    exact ⟨Finset.mem_powersetCard.mp (Finset.mem_filter.mp hmem).1, hf⟩

theorem split_shape_count (n : ℕ) :
    (splitShapeSets n).card = (splitLengths n).card := by
  rw [splitShapeSets_eq_image, Finset.card_image_of_injOn (split_shape_injective n)]

end A389392
