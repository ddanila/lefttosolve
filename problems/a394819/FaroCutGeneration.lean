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

private theorem generatedCuts_oriented_shuffle {n width blocks ratio : ℕ}
    (hw : width = 6 ∨ width = 7) (hb : 0 < blocks) (hr : 0 < ratio)
    (hbound : blocks+blocks*ratio ≤ width)
    (shortFirst : Bool) (horder : shortFirst = false → 1 < ratio)
    {short long : List ℕ} (hs : short.length = blocks*width)
    (hl : long.length = (blocks*ratio)*width) (hd : short.Disjoint long)
    (hshort : GeneratedCuts n width short) (hlong : GeneratedCuts n width long)
    {raw : List ℕ} (hout : raw = (if shortFirst then faro short long else faro long short))
    (hg : LabelGenerated n width raw) (hf : ∀ a ∈ raw, raw.count a = width) :
    GeneratedCuts n width raw := by
  let total := blocks+blocks*ratio
  have hwp : 0 < width := by omega
  have hle : blocks ≤ blocks*ratio := Nat.le_mul_of_pos_right _ hr
  have hshortPos : 0 < short.length := hs ▸ Nat.mul_pos hb hwp
  have hlongPos : 0 < long.length := hl ▸ Nat.mul_pos (Nat.mul_pos hb hr) hwp
  have hdiv : short.length ∣ long.length := by
    rw [hs, hl, Nat.mul_dvd_mul_iff_right hwp]
    exact dvd_mul_right blocks ratio
  have hp : raw.Perm (short ++ long) := by
    rw [hout]
    cases shortFirst
    · exact (faro_perm long short hlongPos hshortPos (Or.inr hdiv)).trans List.perm_append_comm
    · exact faro_perm short long hshortPos hlongPos (Or.inl hdiv)
  have hlen : raw.length = total*width := by
    rw [hp.length_eq, List.length_append, hs, hl, Nat.add_mul]
  have hsize : raw.eraseDups.length = total := by
    apply Nat.eq_of_mul_eq_mul_right hwp
    rw [← subword_length hwp hg hf, hlen]
  have hcanonical : canonical raw ∈ canonicalFullWords total width := by
    rw [← hsize]
    exact canonical_full_subword hwp hg hf
  intro k hk hk' hcut
  let cut := (raw.take k).toFinset.card
  have hcutLen : k = cut*width :=
    (List.length_take_of_le hk'.le).symm.trans
      (length_eq_distinct_count_mul (disjoint_cut_counts hf hcut).1)
  have hc : 0 < cut := by
    by_contra h
    have hz : cut = 0 := by omega
    rw [hz, Nat.zero_mul] at hcutLen
    omega
  have hc' : cut < total := by
    apply Nat.lt_of_mul_lt_mul_right (a := width)
    rwa [← hcutLen, ← hlen]
  rw [hcutLen] at hcut ⊢
  by_cases hone : blocks = 1
  · have hcutMask := canonical_concatCut_mask hwp hc'.le hcanonical
      ((canonical_cut_disjoint raw (cut*width)).mpr hcut)
    have hmask : ∃ tag : ℕ → ℕ, (canonical raw).map tag =
        singletonShuffleMask total width shortFirst := by
      have hshortSize : short.length = 1*width := by simpa only [hone] using hs
      have hlongSize : long.length = (total-1)*width := by
        rw [hl]
        have he : total-1 = blocks*ratio := by dsimp [total]; omega
        rw [he]
      rw [hout]
      cases shortFirst
      · simpa only [singletonShuffleMask, Bool.false_eq_true, if_false, if_true] using
          canonical_join_rootMask hlongSize hshortSize hd.symm true
      · simpa only [singletonShuffleMask, if_true] using
          canonical_join_rootMask hshortSize hlongSize hd true
    have hmax : total ≤ 9 := by omega
    have hmin : 2 ≤ total := by dsimp [total]; omega
    have h := singletonShuffle_concat_cut hw hmin hmax hc hc' shortFirst hcanonical.1 hmask hcutMask
    omega
  · have hword : canonical (if shortFirst then faro short long else faro long short) ∈
        canonicalFullWords total width := hout ▸ hcanonical
    have hcut' :
        let output := if shortFirst then faro short long else faro long short
        (output.take (cut*width)).Disjoint (output.drop (cut*width)) := hout ▸ hcut
    obtain ⟨groups, hgpos, hglt, hcuts⟩ := balanced_cut_group_count hw (by omega) hr
      (by change total ≤ 9; omega) hc hc' hs hl hd shortFirst hword hcut'
    have hgroupLen : cut*width = (groups*width)*(ratio+1) := by rw [hcuts]; ring
    have hproper : groups*width < short.length := by
      rw [hs]
      exact Nat.mul_lt_mul_of_pos_right hglt hwp
    have hl' : long.length = short.length*ratio := by rw [hl, hs]; ring
    rw [hout, hgroupLen] at hcut ⊢
    exact generatedCuts_at_aligned_shuffle hr shortFirst horder
      (Nat.mul_pos hgpos hwp) hproper hl' hshort hlong hcut

/-- At widths six and seven, a generated word with at most one block
per unit of width stays generated on both sides of every disjoint cut. -/
theorem generatedCuts_of_small {n width : ℕ} (hw : width = 6 ∨ width = 7)
    {word : List ℕ} (hg : LabelGenerated n width word)
    (hbound : word.length ≤ width*width) (hf : ∀ a ∈ word, word.count a = width) :
    GeneratedCuts n width word := by
  have hwp : 0 < width := by omega
  induction hg with
  | block label => exact generatedCuts_block n width label.val
  | @concat left right hl hr ihl ihr =>
    obtain ⟨hc, hd, _⟩ := concat_children_once hwp hl hr hf
    rw [List.length_append] at hbound
    exact generatedCuts_concat hl hr (ihl (by omega) hc) (ihr (by omega) hd)
  | @shuffle left right hl hr hdiv ihl ihr =>
    have hposL := label_word_length_pos hwp hl
    have hposR := label_word_length_pos hwp hr
    have hp := faro_perm left right hposL hposR hdiv
    rw [hp.length_eq, List.length_append] at hbound
    obtain ⟨hcl, hcr, hdisj⟩ := faro_children_once hwp hl hr hdiv hf
    let i := left.eraseDups.length
    let j := right.eraseDups.length
    have hleft : left.length = i*width := subword_length hwp hl hcl
    have hright : right.length = j*width := subword_length hwp hr hcr
    have hi : 0 < i := Nat.pos_of_ne_zero fun h => by simp [hleft, h] at hposL
    have hj : 0 < j := Nat.pos_of_ne_zero fun h => by simp [hright, h] at hposR
    have hsum : i+j ≤ width := by
      apply Nat.le_of_mul_le_mul_right _ hwp
      rwa [Nat.add_mul, ← hleft, ← hright]
    have hblocks : i ∣ j ∨ j ∣ i := by
      rwa [hleft, hright, Nat.mul_dvd_mul_iff_right hwp, Nat.mul_dvd_mul_iff_right hwp] at hdiv
    have hcutsL := ihl (by omega) hcl
    have hcutsR := ihr (by omega) hcr
    by_cases hsize : i ≤ j
    · have hmul : i ∣ j := by
        rcases hblocks with h | h
        · exact h
        · rw [le_antisymm hsize (Nat.le_of_dvd hi h)]
      obtain ⟨ratio, he⟩ := hmul
      have hratio : 0 < ratio := Nat.pos_of_ne_zero fun h => by simp [he, h] at hj
      exact generatedCuts_oriented_shuffle hw hi hratio (by rwa [← he]) true (by simp)
        hleft (he ▸ hright) hdisj hcutsL hcutsR rfl (.shuffle hl hr hdiv) hf
    · have hmul : j ∣ i := hblocks.resolve_left (fun h => hsize (Nat.le_of_dvd hj h))
      obtain ⟨ratio, he⟩ := hmul
      have hratio : 1 < ratio := by
        by_contra h
        have hcases : ratio = 0 ∨ ratio = 1 := by omega
        rcases hcases with h | h
        · simp [he, h] at hi
        · simp [he, h] at hsize
      exact generatedCuts_oriented_shuffle hw hj (by omega) (by rwa [← he, Nat.add_comm])
        false (fun _ => hratio) hright (he ▸ hleft) hdisj.symm hcutsR hcutsL
        rfl (.shuffle hl hr hdiv) hf

theorem canonicalFullWords_small_cut {n width cut : ℕ}
    (hw : width = 6 ∨ width = 7) (hn : n ≤ width)
    (hc : 0 < cut) (hc' : cut < n) {word : List ℕ}
    (hword : word ∈ canonicalFullWords n width)
    (hcut : (word.take (cut*width)).Disjoint (word.drop (cut*width))) :
    canonical (word.take (cut*width)) ∈ canonicalFullWords cut width ∧
      canonical (word.drop (cut*width)) ∈ canonicalFullWords (n-cut) width := by
  have hwp : 0 < width := by omega
  have hlen := fullLabelWords_length hwp hword.1
  have hbound : word.length ≤ width*width := hlen ▸ Nat.mul_le_mul_right width hn
  have hfull (a : ℕ) (ha : a ∈ word) : word.count a = width :=
    hword.1.2 ⟨a, generated_label_lt hwp hword.1.1 ha⟩
  have hproper : cut*width < word.length := by
    rw [hlen]
    exact Nat.mul_lt_mul_of_pos_right hc' hwp
  obtain ⟨hleft, hright⟩ := generatedCuts_of_small hw hword.1.1 hbound hfull
    (cut*width) (Nat.mul_pos hc hwp) hproper hcut
  obtain ⟨hc₁, hc₂⟩ := disjoint_cut_counts hfull hcut
  have hsize₁ : (word.take (cut*width)).eraseDups.length = cut := by
    apply Nat.eq_of_mul_eq_mul_right hwp
    rw [← subword_length hwp hleft hc₁, List.length_take_of_le hproper.le]
  have hsize₂ : (word.drop (cut*width)).eraseDups.length = n-cut := by
    apply Nat.eq_of_mul_eq_mul_right hwp
    rw [← subword_length hwp hright hc₂, List.length_drop, hlen, Nat.sub_mul]
  have h₁ := canonical_full_subword hwp hleft hc₁
  have h₂ := canonical_full_subword hwp hright hc₂
  rw [hsize₁] at h₁
  rw [hsize₂] at h₂
  exact ⟨h₁, h₂⟩

end A394819
