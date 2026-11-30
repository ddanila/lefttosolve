import FaroLargeSlice

namespace A394819

open OMA.S_oeis_a394819

def singletonLongEnd (width : ℕ) (shortFirst : Bool) (long : List ℕ) : List ℕ :=
  if shortFirst then long.drop (long.length-width) else long.take width

private def routedSingletonShort (n width : ℕ) (shortFirst : Bool) (long : List ℕ) : List ℕ :=
  let short := List.replicate width 2
  let raw := if shortFirst then faro short long else faro long short
  selectByMask (singletonLargeSlice n width shortFirst raw)
    (singletonShuffleMask (n-1) width (!shortFirst)) (if shortFirst then 1 else 0)

private def monochromatic (word : List ℕ) : Bool :=
  word.all (fun a => a == word.headD 0)

private theorem monochromatic_replicate (width label : ℕ) :
    monochromatic (List.replicate width label) = true := by
  cases width with
  | zero => rfl
  | succ k =>
    apply List.all_eq_true.mpr
    intro a ha
    rw [List.eq_of_mem_replicate ha]
    simp [List.replicate_succ]

/-- Possible long-input roots after both singleton groups have been exposed. -/
def exceptionalLongRoot (n width i : ℕ) (shortFirst shuffle : Bool) : Prop :=
  if n = width+2 then
    shuffle = false ∧ i = (if shortFirst then n-2 else 1)
  else if shuffle then i = (if shortFirst then 1 else n-2)
  else i = 1 ∨ i = n-2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem exceptionalLongRoot_check :
    ∀ (widthIndex : Fin 2) (n i : Fin 10) (shortFirst shuffle : Bool),
      widthIndex.val+8 ≤ n.val → 0 < i.val → i.val < n.val-1 →
      (shuffle = true → i.val ∣ n.val-1-i.val ∨ n.val-1-i.val ∣ i.val) →
      let mask := rootMask i.val (n.val-1-i.val) (widthIndex.val+6) shuffle
      monochromatic (singletonLongEnd (widthIndex.val+6) shortFirst mask) = true →
      monochromatic (routedSingletonShort n.val (widthIndex.val+6) shortFirst mask) = true →
      exceptionalLongRoot n.val (widthIndex.val+6) i.val shortFirst shuffle := by
  unfold exceptionalLongRoot
  decide +kernel

/-- The constant end block and the second short group constrain the
original long input simultaneously. -/
theorem singletonLongRoot_forced {n width label i : ℕ}
    (hw : width = 6 ∨ width = 7) (hn : width+2 ≤ n) (hn' : n ≤ 9)
    (shortFirst : Bool) {long : List ℕ} (hlen : long.length = (n-1)*width)
    (hfresh : label ∉ long) (hend : ∃ a, singletonLongEnd width shortFirst long = List.replicate width a)
    (hbig :
      let raw := if shortFirst then faro (List.replicate width label) long
        else faro long (List.replicate width label)
      canonical (singletonLargeSlice n width shortFirst raw) ∈ canonicalFullWords (n-1) width)
    (hi : 0 < i) (hi' : i < n-1) (shuffle : Bool)
    (hdiv : shuffle = true → i ∣ n-1-i ∨ n-1-i ∣ i)
    (htag : ∃ tag : ℕ → ℕ, long.map tag = rootMask i (n-1-i) width shuffle) :
    exceptionalLongRoot n width i shortFirst shuffle := by
  obtain ⟨tag, htag⟩ := htag
  let f (a : ℕ) := if a = label then 2 else tag a
  let mask := rootMask i (n-1-i) width shuffle
  have hmap : long.map f = mask := by
    change long.map f = rootMask i (n-1-i) width shuffle
    rw [← htag]
    exact List.map_congr_left fun a ha => if_neg (fun h : a = label => hfresh (h ▸ ha))
  let raw := if shortFirst then faro (List.replicate width label) long
    else faro long (List.replicate width label)
  let large := singletonLargeSlice n width shortFirst raw
  let selectMask := singletonShuffleMask (n-1) width (!shortFirst)
  let marker : ℕ := if shortFirst then 1 else 0
  obtain ⟨a, hnew⟩ := singletonLargeSlice_new_short hw hn hn' shortFirst hlen hfresh hbig
  change selectByMask large selectMask marker = List.replicate width a at hnew
  have hshort : (List.replicate width label).map f = List.replicate width 2 := by
    simp [f]
  have hrouted : routedSingletonShort n width shortFirst mask =
      (selectByMask large selectMask marker).map f := by
    rw [← selectByMask_map]
    cases shortFirst <;>
      simp [routedSingletonShort, large, singletonLargeSlice, raw, map_faro, hmap, hshort,
        selectMask, marker]
  have hselected : monochromatic (routedSingletonShort n width shortFirst mask) = true := by
    rw [hrouted, hnew, List.map_replicate, monochromatic_replicate]
  obtain ⟨last, hlast⟩ := hend
  have hmaskEnd : singletonLongEnd width shortFirst mask = List.replicate width (f last) := by
    have h := congrArg (List.map f) hlast
    rw [List.map_replicate] at h
    have hlenMask : mask.length = long.length := by
      rw [← hmap, List.length_map]
    cases shortFirst
    · change (long.take width).map f = _ at h
      change mask.take width = _
      rwa [List.map_take, hmap] at h
    · change (long.drop (long.length-width)).map f = _ at h
      change mask.drop (mask.length-width) = _
      rw [hlenMask]
      rwa [List.map_drop, hmap] at h
  have hconstant : monochromatic (singletonLongEnd width shortFirst mask) = true := by
    rw [hmaskEnd, monochromatic_replicate]
  have hiWidth : width-6 < 2 := by omega
  have hwe : width-6+6 = width := by omega
  have hwr : width-6+8 = width+2 := by omega
  have hcheck := exceptionalLongRoot_check ⟨width-6, hiWidth⟩ ⟨n, by omega⟩ ⟨i, by omega⟩
    shortFirst shuffle (show width-6+8 ≤ n by rwa [hwr]) hi hi' hdiv
  change monochromatic (singletonLongEnd (width-6+6) shortFirst
      (rootMask i (n-1-i) (width-6+6) shuffle)) = true → _ at hcheck
  rw [hwe] at hcheck
  exact hcheck hconstant hselected

/-- At width plus two blocks, the original longer input must itself
have a generated end block separated by a concatenation. -/
theorem singletonLongWidthPlusTwo_concat {width label : ℕ}
    (hw : width = 6 ∨ width = 7) (shortFirst : Bool) {long : List ℕ}
    (hlong : canonical long ∈ canonicalFullWords (width+1) width)
    (hfresh : label ∉ long)
    (hend : ∃ a, singletonLongEnd width shortFirst long = List.replicate width a)
    (hbig :
      let raw := if shortFirst then faro (List.replicate width label) long
        else faro long (List.replicate width label)
      canonical (singletonLargeSlice (width+2) width shortFirst raw) ∈
        canonicalFullWords (width+1) width) :
    let i := if shortFirst then width else 1
    ∃ left ∈ canonicalFullWords i width, ∃ right ∈ canonicalFullWords (width+1-i) width,
      canonical long = left ++ right.map (· + i) := by
  have hwp : 0 < width := by omega
  have hlen : long.length = (width+2-1)*width := by
    change long.length = (width+1)*width
    simpa only [canonical, List.length_map] using fullLabelWords_length hwp hlong.1
  rcases canonicalFullWords_decompose hwp hlong with ⟨he, _⟩ |
    ⟨i, j, hi, hj, hij, left, hl, right, hr, hm⟩
  · omega
  have hj' : j = width+1-i := by omega
  subst j
  let shifted := right.map (· + i)
  have hleft := fullLabelWords_length hwp hl.1
  have hright : shifted.length = (width+1-i)*width := by
    simpa only [shifted, List.length_map] using fullLabelWords_length hwp hr.1
  have hd : left.Disjoint shifted := by
    intro a ha hb
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hb
    have h := generated_label_lt hwp hl.1.1 ha
    omega
  have forced (shuffle : Bool) (hdiv : shuffle = true → i ∣ width+1-i ∨ width+1-i ∣ i)
      (hmask : ∃ tag : ℕ → ℕ, (canonical long).map tag = rootMask i (width+1-i) width shuffle) :
      shuffle = false ∧ i = (if shortFirst then width else 1) := by
    obtain ⟨tag, he⟩ := hmask
    have htag : ∃ f : ℕ → ℕ, long.map f = rootMask i (width+1-i) width shuffle := by
      refine ⟨tag ∘ long.eraseDups.idxOf, ?_⟩
      rw [← List.map_map]
      exact he
    have h := singletonLongRoot_forced hw (Nat.le_refl (width+2)) (by omega)
      shortFirst hlen hfresh hend hbig hi (by omega) shuffle hdiv htag
    simpa only [exceptionalLongRoot, if_true, Nat.add_sub_cancel] using h
  have concat (he : canonical long = left ++ shifted) :
      ∃ left ∈ canonicalFullWords (if shortFirst then width else 1) width,
        ∃ right ∈ canonicalFullWords (width+1-(if shortFirst then width else 1)) width,
          canonical long = left ++ right.map (· + (if shortFirst then width else 1)) := by
    have hcan : canonical (left ++ shifted) = canonical long := by
      rw [← he, canonical_idempotent]
    have hmask := canonical_join_rootMask hleft hright hd false
    have htag : ∃ tag : ℕ → ℕ, (canonical long).map tag = rootMask i (width+1-i) width false := by
      simpa only [Bool.false_eq_true, if_false, hcan] using hmask
    have h := forced false (by simp) htag
    rw [← h.2]
    exact ⟨left, hl, right, hr, he⟩
  dsimp only
  by_cases hdiv : i ∣ width+1-i ∨ width+1-i ∣ i
  · simp only [joinPatterns, if_pos hdiv, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with he | he
    · exact concat he
    · have hmask := canonical_join_rootMask hleft hright hd true
      have htag : ∃ tag : ℕ → ℕ, (canonical long).map tag = rootMask i (width+1-i) width true := by
        rw [he]
        simpa only [if_true] using hmask
      have hfalse := (forced true (fun _ => hdiv) htag).1
      contradiction
  · simp only [joinPatterns, if_neg hdiv, List.mem_singleton] at hm
    exact concat hm

end A394819
