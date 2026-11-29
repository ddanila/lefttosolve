import FaroDecompose

namespace A394819

open OMA.S_oeis_a394819

theorem singleBlock_canonicalFullWords (width : ℕ) :
    List.replicate width 0 ∈ canonicalFullWords 1 width := by
  refine ⟨⟨LabelGenerated.block ⟨0, by decide⟩, ?_⟩, ?_⟩
  · intro i
    simp
  · unfold canonical
    apply List.map_congr_left (g := id) (f := (List.replicate width 0).eraseDups.idxOf) (by
      intro a ha
      obtain ⟨hw, rfl⟩ := List.mem_replicate.mp ha
      cases width with
      | zero => simp at hw
      | succ k => simp [List.replicate_succ, List.eraseDups_cons])
    |>.trans (List.map_id _)

/-- Joining generated canonical words on separate block sets gives full
canonical words on the combined block set. -/
theorem joinPatterns_canonicalFullWords {i j width : ℕ} (hw : 0 < width)
    {left right word : List ℕ} (hl : left ∈ canonicalFullWords i width)
    (hr : right ∈ canonicalFullWords j width) (hm : word ∈ joinPatterns i j left right) :
    word ∈ canonicalFullWords (i+j) width := by
  let shifted := right.map (· + i)
  have hinj : Function.Injective (fun b : ℕ => b+i) := fun _ _ h => Nat.add_right_cancel h
  have hgl : LabelGenerated (i+j) width left := by
    simpa using map_generated_of_bound hw hl.1.1 id (fun a ha =>
      Nat.lt_of_lt_of_le (generated_label_lt hw hl.1.1 ha) (Nat.le_add_right i j))
  have hgr : LabelGenerated (i+j) width shifted :=
    map_generated_of_bound hw hr.1.1 _ (fun a ha => by
      have := generated_label_lt hw hr.1.1 ha
      omega)
  have hshift (a : ℕ) (ha : a ∈ shifted) : i ≤ a := by
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    omega
  have hd : left.Disjoint shifted := List.disjoint_left.mpr (fun a ha hb => by
    have := generated_label_lt hw hl.1.1 ha
    have := hshift a hb
    omega)
  have hcounts (a : Fin (i+j)) : (left ++ shifted).count a.val = width := by
    rw [List.count_append]
    by_cases ha : a.val < i
    · rw [hl.1.2 ⟨a.val, ha⟩, List.count_eq_zero_of_not_mem (fun h => (Nat.not_le_of_lt ha) (hshift _ h)),
        Nat.add_zero]
    · have hs : a.val = (a.val-i)+i := by omega
      have hi : a.val-i < j := by have := a.isLt; omega
      have hc := (List.count_map_of_injective right (· + i) hinj (a.val-i)).trans (hr.1.2 ⟨_, hi⟩)
      change shifted.count ((a.val-i)+i) = width at hc
      rw [← hs] at hc
      rw [List.count_eq_zero_of_not_mem (fun h => ha (generated_label_lt hw hl.1.1 h)), hc,
        Nat.zero_add]
  have hleftSize : left.eraseDups.length = i := by
    apply Nat.eq_of_mul_eq_mul_right hw
    rw [← subword_length hw hl.1.1 (fun a ha => hl.1.2 ⟨a, generated_label_lt hw hl.1.1 ha⟩)]
    exact fullLabelWords_length hw hl.1
  have happ : left ++ shifted ∈ canonicalFullWords (i+j) width := by
    refine ⟨⟨.concat hgl hgr, hcounts⟩, ?_⟩
    rw [canonical_append_disjoint _ _ hd, hl.2, hleftSize]
    change left ++ (canonical (right.map (· + i))).map (· + i) = left ++ shifted
    rw [canonical_map _ hinj, hr.2]
  by_cases hdiv : i ∣ j ∨ j ∣ i
  · simp only [joinPatterns, if_pos hdiv, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact happ
    have hlenl := fullLabelWords_length hw hl.1
    have hlenr : shifted.length = j*width := by
      simpa only [shifted, List.length_map] using fullLabelWords_length hw hr.1
    have hdiv' : left.length ∣ shifted.length ∨ shifted.length ∣ left.length := by
      rwa [hlenl, hlenr, Nat.mul_dvd_mul_iff_right hw, Nat.mul_dvd_mul_iff_right hw]
    have hp := faro_perm _ _ (label_word_length_pos hw hgl) (label_word_length_pos hw hgr) hdiv'
    obtain ⟨hg, hc, hh⟩ := canonical_full hw (.shuffle hgl hgr hdiv')
      (fun a => (hp.count_eq a.val).trans (hcounts a))
    exact ⟨⟨hg, hc⟩, hh⟩
  · simp [joinPatterns, hdiv] at hm
    rw [hm]
    exact happ

end A394819
