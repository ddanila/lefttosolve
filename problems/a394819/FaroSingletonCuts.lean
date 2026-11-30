import FaroRoot

namespace A394819

open scoped BigOperators
open OMA.S_oeis_a394819

/-- Root positions of a shuffle between one block and all remaining blocks. -/
def singletonShuffleMask (n width : ℕ) (shortFirst : Bool) : List ℕ :=
  if shortFirst then rootMask 1 (n-1) width true else rootMask (n-1) 1 width true

private def cutOverlap (n width cut : ℕ) (shortFirst : Bool) : ℕ :=
  (List.zipWith (fun x y => x == 0 && y == 0)
    (singletonShuffleMask n width shortFirst) (rootMask cut (n-cut) width false)).count true

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem singletonCut_mask_check :
    ∀ (widthIndex : Fin 2) (n cut : Fin 10) (shortFirst : Bool),
      2 ≤ n.val → 0 < cut.val → cut.val < n.val →
      cutOverlap n.val (widthIndex.val+6) cut.val shortFirst % (widthIndex.val+6) = 0 →
      widthIndex.val+6 < n.val ∧ cut.val = (if shortFirst then n.val-1 else 1) := by
  decide +kernel

/-- At the two widths in question, a concatenation cut compatible with
a singleton shuffle can only isolate one block at the long-input end. -/
theorem singletonShuffle_concat_cut {n width cut : ℕ}
    (hw : width = 6 ∨ width = 7) (hn : 2 ≤ n) (hn' : n ≤ 9)
    (hc : 0 < cut) (hc' : cut < n) (shortFirst : Bool) {word : List ℕ}
    (hword : word ∈ fullLabelWords n width)
    (hshuffle : ∃ tag : ℕ → ℕ, word.map tag = singletonShuffleMask n width shortFirst)
    (hconcat : ∃ tag : ℕ → ℕ, word.map tag = rootMask cut (n-cut) width false) :
    width < n ∧ cut = (if shortFirst then n-1 else 1) := by
  have hw' : 0 < width := by omega
  have hd : width ∣ cutOverlap n width cut shortFirst :=
    rootMask_intersection_dvd hw' hword hshuffle hconcat 0 0
  have hmod := Nat.mod_eq_zero_of_dvd hd
  have hcut : cut < 10 := by omega
  have hsize : n < 10 := by omega
  have hwidth : width-6 < 2 := by omega
  have he : width - 6 + 6 = width := by omega
  have h := singletonCut_mask_check ⟨width-6, hwidth⟩ ⟨n, hsize⟩ ⟨cut, hcut⟩ shortFirst hn hc hc'
  change (cutOverlap n (width-6+6) cut shortFirst % (width-6+6) = 0) →
    width-6+6 < n ∧ cut = (if shortFirst then n-1 else 1) at h
  rw [he] at h
  exact h hmod

private def balancedCutOverlap (n width split cut : ℕ) : ℕ :=
  (List.zipWith (fun x y => x == 0 && y == 0)
    (rootMask split (n-split) width true) (rootMask cut (n-cut) width false)).count true

private def balancedRatio (n split : ℕ) : ℕ :=
  max split (n-split) / min split (n-split)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem balancedCut_mask_check :
    ∀ (widthIndex : Fin 2) (n split cut : Fin 10),
      2 ≤ split.val → 2 ≤ n.val-split.val →
      (split.val ∣ n.val-split.val ∨ n.val-split.val ∣ split.val) →
      0 < cut.val → cut.val < n.val →
      balancedCutOverlap n.val (widthIndex.val+6) split.val cut.val % (widthIndex.val+6) = 0 →
      cut.val % (balancedRatio n.val split.val+1) = 0 := by
  decide +kernel

/-- A compatible concatenation cut in a shuffle with two non-singleton
inputs occurs after an integral number of block groups. -/
theorem balancedShuffle_concat_cut {n width split cut : ℕ}
    (hw : width = 6 ∨ width = 7) (hn : n ≤ 9)
    (hs : 2 ≤ split) (hs' : 2 ≤ n-split)
    (hd : split ∣ n-split ∨ n-split ∣ split)
    (hc : 0 < cut) (hc' : cut < n) {word : List ℕ}
    (hword : word ∈ fullLabelWords n width)
    (hshuffle : ∃ tag : ℕ → ℕ, word.map tag = rootMask split (n-split) width true)
    (hconcat : ∃ tag : ℕ → ℕ, word.map tag = rootMask cut (n-cut) width false) :
    cut % (max split (n-split) / min split (n-split) + 1) = 0 := by
  have hw' : 0 < width := by omega
  have hmod : balancedCutOverlap n width split cut % width = 0 :=
    Nat.mod_eq_zero_of_dvd (rootMask_intersection_dvd hw' hword hshuffle hconcat 0 0)
  have hwidth : width-6 < 2 := by omega
  have he : width-6+6 = width := by omega
  have h := balancedCut_mask_check ⟨width-6, hwidth⟩ ⟨n, by omega⟩
      ⟨split, by omega⟩ ⟨cut, by omega⟩ hs hs' hd hc hc'
  change (balancedCutOverlap n (width-6+6) split cut % (width-6+6) = 0) →
    cut % (balancedRatio n split+1) = 0 at h
  rw [he] at h
  exact h hmod

theorem nineBlock_balancedShuffle_concat_cut {width split cut : ℕ} (hw : width = 6 ∨ width = 7)
    (hs : 2 ≤ split) (hs' : 2 ≤ 9-split)
    (hd : split ∣ 9-split ∨ 9-split ∣ split) (hc : 0 < cut) (hc' : cut < 9)
    {word : List ℕ} (hword : word ∈ fullLabelWords 9 width)
    (hshuffle : ∃ tag : ℕ → ℕ, word.map tag = rootMask split (9-split) width true)
    (hconcat : ∃ tag : ℕ → ℕ, word.map tag = rootMask cut (9-cut) width false) :
    (split = 3 ∨ split = 6) ∧ (cut = 3 ∨ cut = 6) := by
  have hsmax : split ≤ 7 := by omega
  have hsplit : split = 3 ∨ split = 6 := by
    interval_cases split <;> norm_num at hd <;> omega
  have h := balancedShuffle_concat_cut hw (by decide) hs hs' hd hc hc' hword hshuffle hconcat
  refine ⟨hsplit, ?_⟩
  have hmod : cut % 3 = 0 := by
    rcases hsplit with rfl | rfl <;> exact h
  omega

/-- A cut separating all labels preserves their multiplicities on both sides. -/
theorem disjoint_cut_counts {word : List ℕ} {cut width : ℕ}
    (hcount : ∀ a ∈ word, word.count a = width)
    (hd : (word.take cut).Disjoint (word.drop cut)) :
    (∀ a ∈ word.take cut, (word.take cut).count a = width) ∧
      (∀ a ∈ word.drop cut, (word.drop cut).count a = width) := by
  have hsum (a : ℕ) (ha : a ∈ word) :
      (word.take cut).count a + (word.drop cut).count a = width := by
    rw [← List.count_append, List.take_append_drop, hcount a ha]
  constructor
  · intro a ha
    have h := hsum a (List.mem_of_mem_take ha)
    rwa [List.count_eq_zero_of_not_mem (fun hb => hd ha hb), Nat.add_zero] at h
  · intro a ha
    have h := hsum a (List.mem_of_mem_drop ha)
    rwa [List.count_eq_zero_of_not_mem (fun hb => hd hb ha), Nat.zero_add] at h

theorem length_eq_distinct_count_mul {word : List ℕ} {width : ℕ}
    (hcount : ∀ a ∈ word, word.count a = width) :
    word.length = word.toFinset.card * width := by
  calc
    word.length = ∑ a ∈ word.toFinset, word.count a :=
      (List.sum_toFinset_count_eq_length word).symm
    _ = ∑ _ ∈ word.toFinset, width := Finset.sum_congr rfl fun a ha =>
      hcount a (List.mem_toFinset.mp ha)
    _ = _ := by simp [Finset.sum_const]

theorem constant_of_full_counts {word : List ℕ} {width : ℕ} (hw : 0 < width)
    (hlen : word.length = width) (hcount : ∀ a ∈ word, word.count a = width) :
    ∃ a : ℕ, word = List.replicate width a := by
  cases word with
  | nil => simp at hlen; omega
  | cons a tail =>
    have hc := hcount a (List.mem_cons_self ..)
    exact ⟨a, (List.replicate_count_eq_of_count_eq_length (hc.trans hlen.symm)).symm.trans
      (congrArg (fun length => List.replicate length a) hc)⟩

theorem canonical_concatCut_mask {n width cut : ℕ} (hw : 0 < width) (hc : cut ≤ n)
    {word : List ℕ} (hword : word ∈ canonicalFullWords n width)
    (hd : (word.take (cut*width)).Disjoint (word.drop (cut*width))) :
    ∃ tag : ℕ → ℕ, word.map tag = rootMask cut (n-cut) width false := by
  have hlen := fullLabelWords_length hw hword.1
  have ht : (word.take (cut*width)).length = cut*width :=
    List.length_take_of_le (hlen ▸ Nat.mul_le_mul_right width hc)
  have hp : (word.drop (cut*width)).length = (n-cut)*width := by
    rw [List.length_drop, hlen, Nat.sub_mul]
  have h := canonical_join_rootMask ht hp hd false
  simpa only [Bool.false_eq_true, if_false, List.take_append_drop, hword.2] using h

/-- A compatible cut in a singleton shuffle exposes a constant end block
in the long input itself. -/
theorem singletonShuffle_cut_constant_end {n width cut label : ℕ}
    (hw : width = 6 ∨ width = 7) (hn : 2 ≤ n) (hn' : n ≤ 9)
    (hc : 0 < cut) (hc' : cut < n) (shortFirst : Bool)
    {long : List ℕ} (hlong : long.length = (n-1)*width) (hfresh : label ∉ long)
    (hword : canonical (if shortFirst then faro (List.replicate width label) long
      else faro long (List.replicate width label)) ∈ canonicalFullWords n width)
    (hcut :
      let output := canonical (if shortFirst then faro (List.replicate width label) long
        else faro long (List.replicate width label))
      (output.take (cut*width)).Disjoint (output.drop (cut*width))) :
    if shortFirst then cut = n-1 ∧ ∃ a, long.drop (long.length-width) = List.replicate width a
    else cut = 1 ∧ ∃ a, long.take width = List.replicate width a := by
  let short := List.replicate width label
  let raw := if shortFirst then faro short long else faro long short
  change canonical raw ∈ canonicalFullWords n width at hword
  have hwp : 0 < width := by omega
  have hshort : short.length = 1*width := by simp [short]
  have hd : short.Disjoint long := by
    intro a ha hb
    exact hfresh (List.eq_of_mem_replicate ha ▸ hb)
  have hmask : ∃ tag : ℕ → ℕ, (canonical raw).map tag =
      singletonShuffleMask n width shortFirst := by
    cases shortFirst
    · simpa only [raw, Bool.false_eq_true, if_false, if_true, singletonShuffleMask] using
        canonical_join_rootMask hlong hshort hd.symm true
    · simpa only [raw, if_true, singletonShuffleMask] using
        canonical_join_rootMask hshort hlong hd true
  have hconcat := canonical_concatCut_mask hwp hc'.le hword hcut
  obtain ⟨hwn, hpos⟩ := singletonShuffle_concat_cut hw hn hn' hc hc' shortFirst hword.1 hmask hconcat
  have hlen : raw.length = n*width := by
    simpa only [canonical, List.length_map] using fullLabelWords_length hwp hword.1
  have hrawCount (a : ℕ) (ha : a ∈ raw) : raw.count a = width := by
    have hm : raw.eraseDups.idxOf a ∈ canonical raw := List.mem_map_of_mem ha
    rw [← canonical_count raw ha]
    exact hword.1.2 ⟨_, generated_label_lt hwp hword.1.1 hm⟩
  have hraw := disjoint_cut_counts hrawCount ((canonical_cut_disjoint raw (cut*width)).mp hcut)
  have hratio : 1 < n-1 := by omega
  have hwidth : width ≤ n-1 := by omega
  have hlenLong : long.length = width*(n-1) := by rwa [Nat.mul_comm]
  cases shortFirst
  · change cut = 1 at hpos
    simp only [Bool.false_eq_true, if_false]
    refine ⟨hpos, ?_⟩
    have hr : (raw.take (cut*width)).length = width := by
      rw [List.length_take_of_le (by rw [hlen]; exact Nat.mul_le_mul_right width hc'.le),
        hpos, Nat.one_mul]
    obtain ⟨a, ha⟩ := constant_of_full_counts hwp hr hraw.1
    change (faro long short).take (cut*width) = _ at ha
    rw [hpos, Nat.one_mul, faro_singleton_first hwp hratio hwidth hlenLong] at ha
    exact ⟨a, ha⟩
  · change cut = n-1 at hpos
    simp only [if_true]
    refine ⟨hpos, ?_⟩
    have hr : (raw.drop (cut*width)).length = width := by
      rw [List.length_drop, hlen, hpos, ← Nat.sub_mul,
        show n-(n-1) = 1 by omega, Nat.one_mul]
    obtain ⟨a, ha⟩ := constant_of_full_counts hwp hr hraw.2
    have hindex : cut*width = raw.length-width := by
      rw [hpos, hlen, Nat.sub_mul, Nat.one_mul]
    rw [hindex] at ha
    change (faro short long).drop ((faro short long).length-width) = _ at ha
    rw [faro_singleton_last hwp hratio hwidth hlenLong] at ha
    exact ⟨a, ha⟩

private def squareSingletonMask (width : ℕ) (shortFirst : Bool) : List ℕ :=
  let short := List.replicate width 0
  let long := List.replicate (width*width) 1
  if shortFirst then faro short long else faro long short

private theorem squareSingletonMask_markers (width : ℕ) (hw : width = 6 ∨ width = 7)
    (shortFirst : Bool) :
    let mask := squareSingletonMask width shortFirst
    if shortFirst then mask[0]? = some 0 ∧ mask[width*width-1]? = some 0
    else mask[width]? = some 0 ∧ mask[(width+1)*width-1]? = some 0 := by
  rcases hw with rfl | rfl <;> cases shortFirst <;> decide +kernel

/-- At the first size allowing a singleton cut, the long side of the cut
begins and ends with the same short label. -/
theorem squareSingleton_endpoints {width label : ℕ} (hw : width = 6 ∨ width = 7)
    (shortFirst : Bool) {long : List ℕ} (hlen : long.length = width*width)
    (hfresh : label ∉ long) :
    let raw := if shortFirst then faro (List.replicate width label) long
      else faro long (List.replicate width label)
    if shortFirst then raw[0]? = some label ∧ raw[width*width-1]? = some label
    else raw[width]? = some label ∧ raw[(width+1)*width-1]? = some label := by
  let raw := if shortFirst then faro (List.replicate width label) long
    else faro long (List.replicate width label)
  let tag (a : ℕ) : ℕ := if a = label then 0 else 1
  have hlong : long.map tag = List.replicate (width*width) 1 := by
    rw [← hlen]
    exact List.map_eq_replicate_iff.mpr (fun a ha => if_neg (fun (he : a = label) => hfresh (he ▸ ha)))
  have hshort : (List.replicate width label).map tag = List.replicate width 0 := by
    simp [tag]
  have hmap : raw.map tag = squareSingletonMask width shortFirst := by
    cases shortFirst <;> simp [raw, squareSingletonMask, map_faro, hlong, hshort]
  have marker (k : ℕ) (h : (squareSingletonMask width shortFirst)[k]? = some 0) :
      raw[k]? = some label := by
    rw [← hmap, List.getElem?_map] at h
    cases he : raw[k]? with
    | none => simp [he] at h
    | some a =>
      simp only [he, Option.map_some, Option.some.injEq] at h
      have heq : a = label := by
        by_contra hn
        simp [tag, hn] at h
      rw [heq]
  have hp := squareSingletonMask_markers width hw shortFirst
  change if shortFirst then raw[0]? = some label ∧ raw[width*width-1]? = some label
    else raw[width]? = some label ∧ raw[(width+1)*width-1]? = some label
  cases shortFirst
  · exact ⟨marker _ hp.1, marker _ hp.2⟩
  · exact ⟨marker _ hp.1, marker _ hp.2⟩

private theorem canonical_preserves_positional_eq {word : List ℕ} {i j : ℕ}
    (he : word[i]? = word[j]?) : (canonical word)[i]? = (canonical word)[j]? := by
  simp only [canonical, List.getElem?_map, he]

/-- With one more block than the width, a singleton-root shuffle cannot also
be a concatenation of two generated full slices. -/
theorem squareSingleton_no_generated_cut {width cut label : ℕ}
    (hw : width = 6 ∨ width = 7) (hc : 0 < cut) (hc' : cut < width+1)
    (shortFirst : Bool) {long : List ℕ} (hlen : long.length = width*width) (hfresh : label ∉ long)
    (hword : canonical (if shortFirst then faro (List.replicate width label) long
      else faro long (List.replicate width label)) ∈ canonicalFullWords (width+1) width)
    (hcut :
      let word := canonical (if shortFirst then faro (List.replicate width label) long
        else faro long (List.replicate width label))
      (word.take (cut*width)).Disjoint (word.drop (cut*width))) :
    let word := canonical (if shortFirst then faro (List.replicate width label) long
      else faro long (List.replicate width label))
    ¬ (canonical (word.take (cut*width)) ∈ canonicalFullWords cut width ∧
      canonical (word.drop (cut*width)) ∈ canonicalFullWords (width+1-cut) width) := by
  let raw := if shortFirst then faro (List.replicate width label) long
    else faro long (List.replicate width label)
  let word := canonical raw
  have hlen' : long.length = (width+1-1)*width := by simpa using hlen
  have hpos := singletonShuffle_cut_constant_end hw (by omega : 2 ≤ width+1)
    (by omega : width+1 ≤ 9) hc hc' shortFirst hlen' hfresh hword hcut
  have hmark := squareSingleton_endpoints hw shortFirst hlen hfresh
  have hwlt : 1 < width := by omega
  have hmax : width ≤ 9 := by omega
  have hwpos : 0 < width*width := Nat.mul_pos (by omega) (by omega)
  change ¬ (canonical (word.take (cut*width)) ∈ canonicalFullWords cut width ∧
    canonical (word.drop (cut*width)) ∈ canonicalFullWords (width+1-cut) width)
  intro ⟨hfirst, hlast⟩
  cases shortFirst
  · have hcutEq : cut = 1 := hpos.1
    have hraw : raw[width]? = raw[(width+1)*width-1]? := hmark.1.trans hmark.2.symm
    have he : word[width]? = word[(width+1)*width-1]? := canonical_preserves_positional_eq hraw
    have he' : (word.drop width)[0]? = (word.drop width)[width*width-1]? := by
      rw [List.getElem?_drop, List.getElem?_drop, Nat.add_zero,
        show width + (width*width-1) = (width+1)*width-1 by rw [Nat.add_mul, Nat.one_mul]; omega]
      exact he
    rw [hcutEq, Nat.one_mul, Nat.add_sub_cancel] at hlast
    exact canonicalFullWords_distinct_endpoints hw hwlt hmax hlast
      (canonical_preserves_positional_eq he')
  · have hcutEq : cut = width := hpos.1
    have hraw : raw[0]? = raw[width*width-1]? := hmark.1.trans hmark.2.symm
    have he : word[0]? = word[width*width-1]? := canonical_preserves_positional_eq hraw
    have he' : (word.take (width*width))[0]? = (word.take (width*width))[width*width-1]? := by
      rw [List.getElem?_take_of_lt hwpos, List.getElem?_take_of_lt (by omega)]
      exact he
    rw [hcutEq] at hfirst
    exact canonicalFullWords_distinct_endpoints hw hwlt hmax hfirst
      (canonical_preserves_positional_eq he')

end A394819
