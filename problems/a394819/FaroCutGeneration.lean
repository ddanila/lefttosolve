import FaroSingletonCuts

namespace A394819

open OMA.S_oeis_a394819

/-- An aligned cut into generated input slices also gives generated output slices. -/
theorem generated_aligned_faro_cut {n width ratio k : ℕ} (hr : 0 < ratio)
    (shortFirst : Bool) (horder : shortFirst = false → 1 < ratio)
    {short long : List ℕ} (hk : 0 < k) (hk' : k < short.length)
    (hlen : long.length = short.length*ratio)
    (hs₁ : LabelGenerated n width (short.take k))
    (hs₂ : LabelGenerated n width (short.drop k))
    (hl₁ : LabelGenerated n width (long.take (k*ratio)))
    (hl₂ : LabelGenerated n width (long.drop (k*ratio))) :
    let output := if shortFirst then faro short long else faro long short
    LabelGenerated n width (output.take (k*(ratio+1))) ∧
      LabelGenerated n width (output.drop (k*(ratio+1))) := by
  have hle : k*ratio ≤ long.length := by
    rw [hlen]
    exact Nat.mul_le_mul_right _ hk'.le
  have htake : (short.take k).length ∣ (long.take (k*ratio)).length := by
    rw [List.length_take_of_le hk'.le, List.length_take_of_le hle]
    exact dvd_mul_right _ _
  have hdrop : (short.drop k).length ∣ (long.drop (k*ratio)).length := by
    rw [List.length_drop, List.length_drop, hlen, ← Nat.sub_mul]
    exact dvd_mul_right _ _
  obtain ⟨hp, hq, _, _⟩ := faro_aligned_cut_slices hr shortFirst horder hk hk' hlen
  dsimp only at hp hq ⊢
  rw [hp, hq]
  cases shortFirst
  · exact ⟨.shuffle hl₁ hs₁ (Or.inr htake), .shuffle hl₂ hs₂ (Or.inr hdrop)⟩
  · exact ⟨.shuffle hs₁ hl₁ (Or.inl htake), .shuffle hs₂ hl₂ (Or.inl hdrop)⟩

/-- Every proper cut separating all labels has generated slices. -/
def GeneratedCuts (n width : ℕ) (word : List ℕ) : Prop :=
  ∀ k, 0 < k → k < word.length → (word.take k).Disjoint (word.drop k) →
    LabelGenerated n width (word.take k) ∧ LabelGenerated n width (word.drop k)

theorem generatedCuts_block (n width label : ℕ) :
    GeneratedCuts n width (List.replicate width label) := by
  intro k hk hk' hd
  simp only [List.length_replicate] at hk'
  have hfirst : label ∈ (List.replicate width label).take k := by
    rw [List.take_replicate, min_eq_left hk'.le]
    exact List.mem_replicate.mpr ⟨hk.ne', rfl⟩
  have hlast : label ∈ (List.replicate width label).drop k := by
    rw [List.drop_replicate]
    exact List.mem_replicate.mpr ⟨by omega, rfl⟩
  exact (hd hfirst hlast).elim

theorem generatedCuts_concat {n width : ℕ} {left right : List ℕ}
    (hl : LabelGenerated n width left) (hr : LabelGenerated n width right)
    (hlc : GeneratedCuts n width left) (hrc : GeneratedCuts n width right) :
    GeneratedCuts n width (left ++ right) := by
  intro k hk hk' hd
  rcases lt_trichotomy k left.length with hlt | he | hgt
  · rw [List.take_append_of_le_length hlt.le, List.drop_append_of_le_length hlt.le] at hd ⊢
    obtain ⟨ha, hb⟩ := hlc k hk hlt (fun a ha hb => hd ha (List.mem_append_left _ hb))
    exact ⟨ha, .concat hb hr⟩
  · subst k
    rw [List.take_append_length, List.drop_append_length]
    exact ⟨hl, hr⟩
  · have hkr : 0 < k-left.length := by omega
    have hkr' : k-left.length < right.length := by
      simp only [List.length_append] at hk'
      omega
    simp only [List.take_append, List.take_of_length_le hgt.le, List.drop_append,
      List.drop_eq_nil_of_le hgt.le, List.nil_append] at hd ⊢
    obtain ⟨ha, hb⟩ := hrc (k-left.length) hkr hkr'
      (fun a ha hb => hd (List.mem_append_right _ ha) hb)
    exact ⟨.concat hl ha, hb⟩

theorem generatedCuts_at_aligned_shuffle {n width ratio k : ℕ} (hr : 0 < ratio)
    (shortFirst : Bool) (horder : shortFirst = false → 1 < ratio)
    {short long : List ℕ} (hk : 0 < k) (hk' : k < short.length)
    (hlen : long.length = short.length*ratio)
    (hs : GeneratedCuts n width short) (hl : GeneratedCuts n width long) :
    let output := if shortFirst then faro short long else faro long short
    (output.take (k*(ratio+1))).Disjoint (output.drop (k*(ratio+1))) →
      LabelGenerated n width (output.take (k*(ratio+1))) ∧
        LabelGenerated n width (output.drop (k*(ratio+1))) := by
  dsimp only
  intro hd
  have hdisj := (faro_aligned_cut_disjoint hr shortFirst horder hk hk' hlen).mp hd
  have hshort : (short.take k).Disjoint (short.drop k) :=
    fun _ ha hb => hdisj (List.mem_append_left _ ha) (List.mem_append_left _ hb)
  have hlong : (long.take (k*ratio)).Disjoint (long.drop (k*ratio)) :=
    fun _ ha hb => hdisj (List.mem_append_right _ ha) (List.mem_append_right _ hb)
  obtain ⟨hs₁, hs₂⟩ := hs k hk hk' hshort
  have hlt : k*ratio < long.length := by
    rw [hlen]
    exact Nat.mul_lt_mul_of_pos_right hk' hr
  obtain ⟨hl₁, hl₂⟩ := hl (k*ratio) (Nat.mul_pos hk hr) hlt hlong
  exact generated_aligned_faro_cut hr shortFirst horder hk hk' hlen hs₁ hs₂ hl₁ hl₂

/-- For the balanced roots, the certified mask restriction gives the exact
number of blocks on the short-input side before the cut. -/
theorem balanced_cut_group_count {width blocks ratio cut : ℕ}
    (hw : width = 6 ∨ width = 7) (hn : 2 ≤ blocks) (hr : 0 < ratio)
    (hn' : blocks+blocks*ratio ≤ 9) (hc : 0 < cut) (hc' : cut < blocks+blocks*ratio)
    {short long : List ℕ} (hs : short.length = blocks*width)
    (hl : long.length = (blocks*ratio)*width) (hd : short.Disjoint long)
    (shortFirst : Bool)
    (hword : canonical (if shortFirst then faro short long else faro long short) ∈
      canonicalFullWords (blocks+blocks*ratio) width)
    (hcut :
      let output := if shortFirst then faro short long else faro long short
      (output.take (cut*width)).Disjoint (output.drop (cut*width))) :
    ∃ groups, 0 < groups ∧ groups < blocks ∧ cut = groups*(ratio+1) := by
  let raw := if shortFirst then faro short long else faro long short
  have hwp : 0 < width := by omega
  have hle : blocks ≤ blocks*ratio := Nat.le_mul_of_pos_right _ hr
  have hright : blocks+blocks*ratio-blocks = blocks*ratio := by omega
  have hleft : blocks+blocks*ratio-blocks*ratio = blocks := by omega
  have hgroups : cut % (ratio+1) = 0 := by
    have hmaskConcat := canonical_concatCut_mask hwp hc'.le hword
      ((canonical_cut_disjoint raw (cut*width)).mpr hcut)
    cases shortFirst
    · have hm := canonical_join_rootMask hl hs hd.symm true
      simp only [if_true] at hm
      have h :=
        balancedShuffle_concat_cut (split := blocks*ratio) hw hn' (by omega) (by omega)
          (Or.inr (hleft.symm ▸ dvd_mul_right blocks ratio)) hc hc' hword.1
          (by rw [hleft]; exact hm) hmaskConcat
      simpa only [hleft, max_eq_left hle, min_eq_right hle,
        Nat.mul_div_cancel_left _ (by omega : 0 < blocks)] using h
    · have hm := canonical_join_rootMask hs hl hd true
      simp only [if_true] at hm
      have h :=
        balancedShuffle_concat_cut (split := blocks) hw hn' hn (by omega)
          (Or.inl (hright.symm ▸ dvd_mul_right blocks ratio)) hc hc' hword.1
          (by rw [hright]; exact hm) hmaskConcat
      simpa only [hright, max_eq_right hle, min_eq_left hle,
        Nat.mul_div_cancel_left _ (by omega : 0 < blocks)] using h
  obtain ⟨groups, he⟩ := Nat.dvd_of_mod_eq_zero hgroups
  rw [Nat.mul_comm] at he
  refine ⟨groups, ?_, ?_, he⟩
  · by_contra h
    have : groups = 0 := by omega
    simp [this] at he
    omega
  · apply Nat.lt_of_mul_lt_mul_right (a := ratio+1)
    rw [← he, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    exact hc'

end A394819
