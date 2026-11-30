import FaroSingletonCuts

namespace A394819

open OMA.S_oeis_a394819

def singletonLargeSlice (n width : ℕ) (shortFirst : Bool) (word : List ℕ) : List ℕ :=
  if shortFirst then word.take ((n-1)*width) else word.drop width

private def singletonSliceOverlap (n width i : ℕ) (shortFirst shuffle : Bool) : ℕ :=
  let marker := if shortFirst then 0 else 1
  let mask := singletonLargeSlice n width shortFirst (singletonShuffleMask n width shortFirst)
  (List.zipWith (fun x y => x == marker && y == 0)
    mask (rootMask i (n-1-i) width shuffle)).count true

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem singletonSlice_root_check :
    ∀ (widthIndex : Fin 2) (n i : Fin 10) (shortFirst shuffle : Bool),
      widthIndex.val+8 ≤ n.val → 0 < i.val → i.val < n.val-1 →
      (shuffle = true → i.val ∣ n.val-1-i.val ∨ n.val-1-i.val ∣ i.val) →
      singletonSliceOverlap n.val (widthIndex.val+6) i.val shortFirst shuffle %
        (widthIndex.val+6) = 0 →
      shuffle = true ∧ i.val = (if shortFirst then n.val-2 else 1) := by
  decide +kernel

private def singletonTag (shortFirst : Bool) (label a : ℕ) : ℕ :=
  if a = label then (if shortFirst then 0 else 1) else (if shortFirst then 1 else 0)

private theorem singletonShuffle_labelMask {n width label : ℕ} (shortFirst : Bool)
    {long : List ℕ} (hlen : long.length = (n-1)*width) (hfresh : label ∉ long) :
    let raw := if shortFirst then faro (List.replicate width label) long
      else faro long (List.replicate width label)
    raw.map (singletonTag shortFirst label) = singletonShuffleMask n width shortFirst := by
  have hshort : (List.replicate width label).map (singletonTag shortFirst label) =
      List.replicate width (if shortFirst then 0 else 1) := by
    simp [singletonTag]
  have hlong : long.map (singletonTag shortFirst label) =
      List.replicate ((n-1)*width) (if shortFirst then 1 else 0) := by
    rw [← hlen]
    exact List.map_eq_replicate_iff.mpr (fun a ha => if_neg (fun (he : a = label) => hfresh (he ▸ ha)))
  cases shortFirst <;> simp [singletonShuffleMask, rootMask, map_faro, hshort, hlong]

private theorem singletonLargeSlice_labelMask {n width label : ℕ} (shortFirst : Bool)
    {long : List ℕ} (hlen : long.length = (n-1)*width) (hfresh : label ∉ long) :
    let raw := if shortFirst then faro (List.replicate width label) long
      else faro long (List.replicate width label)
    ∃ tag : ℕ → ℕ,
      (canonical (singletonLargeSlice n width shortFirst raw)).map tag =
        singletonLargeSlice n width shortFirst (singletonShuffleMask n width shortFirst) := by
  let raw := if shortFirst then faro (List.replicate width label) long
    else faro long (List.replicate width label)
  let larger := singletonLargeSlice n width shortFirst raw
  have hmap := singletonShuffle_labelMask shortFirst hlen hfresh
  refine ⟨singletonTag shortFirst label ∘ (fun i => larger.eraseDups[i]!), ?_⟩
  change (canonical larger).map _ = _
  rw [← List.map_map, canonical_decode, ← hmap]
  cases shortFirst <;> simp [larger, singletonLargeSlice, raw]

/-- When a longer slice of an exceptional singleton shuffle is generated,
its root must be a singleton shuffle in the opposite order. -/
private theorem singletonLargeSlice_root_forced {n width label i : ℕ}
    (hw : width = 6 ∨ width = 7) (hn : width+2 ≤ n) (hn' : n ≤ 9)
    (shortFirst : Bool) {long : List ℕ}
    (hlen : long.length = (n-1)*width) (hfresh : label ∉ long)
    {word : List ℕ}
    (hword : word = canonical (singletonLargeSlice n width shortFirst
      (if shortFirst then faro (List.replicate width label) long
       else faro long (List.replicate width label))))
    (hbig : word ∈ canonicalFullWords (n-1) width)
    (hi : 0 < i) (hi' : i < n-1) (shuffle : Bool)
    (hdiv : shuffle = true → i ∣ n-1-i ∨ n-1-i ∣ i)
    (htag : ∃ tag : ℕ → ℕ, word.map tag = rootMask i (n-1-i) width shuffle) :
    shuffle = true ∧ i = (if shortFirst then n-2 else 1) := by
  have hwp : 0 < width := by omega
  subst word
  have hm := singletonLargeSlice_labelMask shortFirst hlen hfresh
  have hd : width ∣ singletonSliceOverlap n width i shortFirst shuffle :=
    rootMask_intersection_dvd hwp hbig.1 hm htag (if shortFirst then 0 else 1) 0
  have hwidth : width-6 < 2 := by omega
  have hwe : width-6+6 = width := by omega
  have hwr : width-6+8 = width+2 := by omega
  have hc := singletonSlice_root_check ⟨width-6, hwidth⟩ ⟨n, by omega⟩ ⟨i, by omega⟩
    shortFirst shuffle (show width-6+8 ≤ n by rwa [hwr]) hi hi' hdiv
  change singletonSliceOverlap n (width-6+6) i shortFirst shuffle % (width-6+6) = 0 →
    shuffle = true ∧ i = (if shortFirst then n-2 else 1) at hc
  rw [hwe] at hc
  exact hc (Nat.mod_eq_zero_of_dvd hd)

/-- The larger generated slice has an actual singleton-shuffle derivation
in the opposite order, with full canonical children at its forced split. -/
theorem singletonLargeSlice_generated_children {n width label : ℕ}
    (hw : width = 6 ∨ width = 7) (hn : width+2 ≤ n) (hn' : n ≤ 9)
    (shortFirst : Bool) {long : List ℕ}
    (hlen : long.length = (n-1)*width) (hfresh : label ∉ long)
    (hbig :
      let raw := if shortFirst then faro (List.replicate width label) long
        else faro long (List.replicate width label)
      canonical (singletonLargeSlice n width shortFirst raw) ∈ canonicalFullWords (n-1) width) :
    let word := canonical (singletonLargeSlice n width shortFirst
      (if shortFirst then faro (List.replicate width label) long
       else faro long (List.replicate width label)))
    let i := if shortFirst then n-2 else 1
    ∃ left ∈ canonicalFullWords i width, ∃ right ∈ canonicalFullWords (n-1-i) width,
      word = canonical (faro left (right.map (· + i))) := by
  let word := canonical (singletonLargeSlice n width shortFirst
    (if shortFirst then faro (List.replicate width label) long
     else faro long (List.replicate width label)))
  change word ∈ canonicalFullWords (n-1) width at hbig
  have hwp : 0 < width := by omega
  rcases canonicalFullWords_decompose hwp hbig with ⟨he, _⟩ |
    ⟨i, j, hi, hj, hij, left, hl, right, hr, hm⟩
  · omega
  have he : j = n-1-i := by omega
  subst j
  let shifted := right.map (· + i)
  have hleft := fullLabelWords_length hwp hl.1
  have hright : shifted.length = (n-1-i)*width := by
    simpa only [shifted, List.length_map] using fullLabelWords_length hwp hr.1
  have hdisj : left.Disjoint shifted := by
    intro a ha hb
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hb
    have h := generated_label_lt hwp hl.1.1 ha
    omega
  have notConcat (hc : word = left ++ shifted) : False := by
    have hm := canonical_join_rootMask hleft hright hdisj false
    have he : canonical (left ++ shifted) = word := by rw [← hc, hbig.2]
    have hmask : ∃ tag : ℕ → ℕ, word.map tag = rootMask i (n-1-i) width false := by
      simpa only [Bool.false_eq_true, if_false, he] using hm
    have h := singletonLargeSlice_root_forced hw hn hn' shortFirst hlen hfresh rfl hbig
      hi (by omega) false (by simp) hmask
    exact Bool.false_ne_true h.1
  by_cases hd : i ∣ n-1-i ∨ n-1-i ∣ i
  · simp only [joinPatterns, if_pos hd, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hc | hs
    · exact (notConcat hc).elim
    · have hm := canonical_join_rootMask hleft hright hdisj true
      have hmask : ∃ tag : ℕ → ℕ, word.map tag = rootMask i (n-1-i) width true := by
        rw [hs]
        simpa only [if_true] using hm
      have h := singletonLargeSlice_root_forced hw hn hn' shortFirst hlen hfresh rfl hbig
        hi (by omega) true (fun _ => hd) hmask
      change ∃ left ∈ canonicalFullWords (if shortFirst then n-2 else 1) width,
        ∃ right ∈ canonicalFullWords (n-1-(if shortFirst then n-2 else 1)) width,
          word = canonical (faro left (right.map (· + (if shortFirst then n-2 else 1))))
      rw [← h.2]
      exact ⟨left, hl, right, hr, hs⟩
  · simp only [joinPatterns, if_neg hd, List.mem_singleton] at hm
    exact (notConcat hm).elim

/-- Read the positions bearing the selected tag in a mask, in order. -/
def selectByMask (word mask : List ℕ) (marker : ℕ) : List ℕ :=
  (List.zipWith (fun a tag => if tag = marker then some a else none) word mask).filterMap id

theorem selectByMask_map (word mask : List ℕ) (marker : ℕ) (f : ℕ → ℕ) :
    selectByMask (word.map f) mask marker = (selectByMask word mask marker).map f := by
  induction word generalizing mask with
  | nil => rfl
  | cons a tail ih =>
    cases mask with
    | nil => rfl
    | cons tag rest =>
      have htail := ih rest
      unfold selectByMask at htail
      by_cases h : tag = marker <;> simp [selectByMask, h] <;> exact htail

private theorem selectByMask_labelMap (word : List ℕ) (tag : ℕ → ℕ) (marker : ℕ) :
    selectByMask word (word.map tag) marker = word.filter (fun a => tag a == marker) := by
  induction word with
  | nil => rfl
  | cons a tail ih =>
    by_cases h : tag a = marker <;> simp [selectByMask, h, ← ih]

/-- Reading the short group's positions recovers the constant short input. -/
theorem singletonShuffle_select {n width label : ℕ} (hw : 0 < width) (hn : 1 < n)
    (shortFirst : Bool) {long : List ℕ}
    (hlen : long.length = (n-1)*width) (hfresh : label ∉ long) :
    let short := List.replicate width label
    let raw := if shortFirst then faro short long else faro long short
    selectByMask raw (singletonShuffleMask n width shortFirst) (if shortFirst then 0 else 1) =
      short := by
  let short := List.replicate width label
  let mark : ℕ := if shortFirst then 0 else 1
  let keep (a : ℕ) := singletonTag shortFirst label a == mark
  have hs : short.filter keep = short := by
    apply List.filter_eq_self.mpr
    intro a ha
    have h := List.eq_of_mem_replicate ha
    simp [keep, singletonTag, h, mark]
  have hl : long.filter keep = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    have he : a ≠ label := fun h => hfresh (h ▸ ha)
    cases shortFirst <;> simp [keep, singletonTag, he, mark]
  have hlenS : short.length = width := List.length_replicate
  have hp : 0 < short.length := hlenS ▸ hw
  have hp' : 0 < long.length := hlen ▸ Nat.mul_pos (by omega) hw
  have hd : short.length ∣ long.length := by rw [hlenS, hlen]; exact dvd_mul_left _ _
  dsimp only
  rw [← singletonShuffle_labelMask shortFirst hlen hfresh, selectByMask_labelMap]
  change (if shortFirst then faro short long else faro long short).filter keep = short
  cases shortFirst
  · change (faro long short).filter keep = short
    exact ((faro_filter long short hp' hp (Or.inr hd) keep).2 hl).trans hs
  · change (faro short long).filter keep = short
    exact ((faro_filter short long hp hp' (Or.inl hd) keep).1 hl).trans hs

private theorem oneBlock_word_eq {width : ℕ} (hw : 0 < width) {word : List ℕ}
    (h : word ∈ canonicalFullWords 1 width) : word = List.replicate width 0 := by
  rcases canonicalFullWords_decompose hw h with ⟨_, he⟩ | ⟨i, j, hi, hj, hij, _⟩
  · exact he
  · omega

/-- The forced short group in the larger slice has a single label even
before that slice is canonically renumbered. -/
theorem singletonLargeSlice_new_short {n width label : ℕ}
    (hw : width = 6 ∨ width = 7) (hn : width+2 ≤ n) (hn' : n ≤ 9)
    (shortFirst : Bool) {long : List ℕ}
    (hlen : long.length = (n-1)*width) (hfresh : label ∉ long)
    (hbig :
      let raw := if shortFirst then faro (List.replicate width label) long
        else faro long (List.replicate width label)
      canonical (singletonLargeSlice n width shortFirst raw) ∈ canonicalFullWords (n-1) width) :
    let raw := if shortFirst then faro (List.replicate width label) long
      else faro long (List.replicate width label)
    let larger := singletonLargeSlice n width shortFirst raw
    ∃ a, selectByMask larger (singletonShuffleMask (n-1) width (!shortFirst))
      (if shortFirst then 1 else 0) = List.replicate width a := by
  let raw := if shortFirst then faro (List.replicate width label) long
    else faro long (List.replicate width label)
  let larger := singletonLargeSlice n width shortFirst raw
  have hwpos : 0 < width := by omega
  have hnpos : 1 < n-1 := by omega
  obtain ⟨left, hleft, right, hright, he⟩ :=
    singletonLargeSlice_generated_children hw hn hn' shortFirst hlen hfresh hbig
  cases shortFirst
  · change left ∈ canonicalFullWords 1 width at hleft
    change right ∈ canonicalFullWords (n-1-1) width at hright
    let shifted := right.map (· + 1)
    have hl := oneBlock_word_eq hwpos hleft
    have hrightLen : shifted.length = (n-1-1)*width := by
      simpa only [shifted, List.length_map] using fullLabelWords_length hwpos hright.1
    have hzero : 0 ∉ shifted := by
      intro hm
      obtain ⟨b, _, he⟩ := List.mem_map.mp hm
      omega
    have heq : canonical larger = canonical (faro (List.replicate width 0) shifted) := by
      change canonical larger = canonical (faro left shifted) at he
      simpa only [hl] using he
    obtain ⟨f, hf, _⟩ := canonical_eq_relabel heq.symm
    change ∃ a, selectByMask larger (singletonShuffleMask (n-1) width true) 0 =
      List.replicate width a
    refine ⟨f 0, ?_⟩
    have h := singletonShuffle_select hwpos hnpos true hrightLen hzero
    change selectByMask (faro (List.replicate width 0) shifted)
      (singletonShuffleMask (n-1) width true) 0 = _ at h
    rw [← hf, selectByMask_map, h, List.map_replicate]
  · have hb : n-1-(n-2) = 1 := by omega
    change right ∈ canonicalFullWords (n-1-(n-2)) width at hright
    rw [hb] at hright
    have hr := oneBlock_word_eq hwpos hright
    have hleftLen : left.length = (n-1-1)*width := by
      have h := fullLabelWords_length hwpos hleft.1
      rwa [show n-1-1 = n-2 by omega]
    have hmarker : n-2 ∉ left := by
      intro hm
      have ht := generated_label_lt hwpos hleft.1.1 hm
      change n-2 < n-2 at ht
      exact (Nat.lt_irrefl _) ht
    have heq : canonical larger = canonical (faro left (List.replicate width (n-2))) := by
      change canonical larger = canonical (faro left (right.map (· + (n-2)))) at he
      simpa only [hr, List.map_replicate, Nat.zero_add] using he
    obtain ⟨f, hf, _⟩ := canonical_eq_relabel heq.symm
    change ∃ a, selectByMask larger (singletonShuffleMask (n-1) width false) 1 =
      List.replicate width a
    refine ⟨f (n-2), ?_⟩
    have h := singletonShuffle_select hwpos hnpos false hleftLen hmarker
    change selectByMask (faro left (List.replicate width (n-2)))
      (singletonShuffleMask (n-1) width false) 1 = _ at h
    rw [← hf, selectByMask_map, h, List.map_replicate]

/-- Reading the long group's positions recovers the long input in order. -/
theorem singletonShuffle_select_long {n width label : ℕ} (hw : 0 < width) (hn : 1 < n)
    (shortFirst : Bool) {long : List ℕ}
    (hlen : long.length = (n-1)*width) (hfresh : label ∉ long) :
    let short := List.replicate width label
    let raw := if shortFirst then faro short long else faro long short
    selectByMask raw (singletonShuffleMask n width shortFirst) (if shortFirst then 1 else 0) =
      long := by
  let short := List.replicate width label
  let mark : ℕ := if shortFirst then 1 else 0
  let keep (a : ℕ) := singletonTag shortFirst label a == mark
  have hs : short.filter keep = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    have he := List.eq_of_mem_replicate ha
    cases shortFirst <;> simp [keep, singletonTag, he, mark]
  have hl : long.filter keep = long := by
    apply List.filter_eq_self.mpr
    intro a ha
    have he : a ≠ label := fun h => hfresh (h ▸ ha)
    simp [keep, singletonTag, he, mark]
  have hlenS : short.length = width := List.length_replicate
  have hp : 0 < short.length := hlenS ▸ hw
  have hp' : 0 < long.length := hlen ▸ Nat.mul_pos (by omega) hw
  have hd : short.length ∣ long.length := by rw [hlenS, hlen]; exact dvd_mul_left _ _
  dsimp only
  rw [← singletonShuffle_labelMask shortFirst hlen hfresh, selectByMask_labelMap]
  change (if shortFirst then faro short long else faro long short).filter keep = long
  cases shortFirst
  · exact ((faro_filter long short hp' hp (Or.inr hd) keep).1 hs).trans hl
  · exact ((faro_filter short long hp hp' (Or.inl hd) keep).2 hs).trans hl

/-- The canonical long child can be recovered from any relabeling of the output. -/
theorem singletonShuffle_canonical_long {n width label : ℕ} (hw : 0 < width) (hn : 1 < n)
    (shortFirst : Bool) {long word : List ℕ}
    (hlen : long.length = (n-1)*width) (hfresh : label ∉ long)
    (he : canonical word = canonical (if shortFirst then faro (List.replicate width label) long
      else faro long (List.replicate width label))) :
    canonical (selectByMask word (singletonShuffleMask n width shortFirst)
      (if shortFirst then 1 else 0)) = canonical long := by
  let short := List.replicate width label
  let raw := if shortFirst then faro short long else faro long short
  obtain ⟨f, hf, hinj⟩ := canonical_eq_relabel he.symm
  change raw.map f = word at hf
  rw [← hf, selectByMask_map]
  have hselect := singletonShuffle_select_long hw hn shortFirst hlen hfresh
  change selectByMask raw (singletonShuffleMask n width shortFirst)
    (if shortFirst then 1 else 0) = long at hselect
  rw [hselect]
  have hlenS : short.length = width := List.length_replicate
  have hp : 0 < short.length := hlenS ▸ hw
  have hp' : 0 < long.length := hlen ▸ Nat.mul_pos (by omega) hw
  have hd : short.length ∣ long.length := by rw [hlenS, hlen]; exact dvd_mul_left _ _
  have hmem (a : ℕ) (ha : a ∈ long) : a ∈ raw := by
    cases shortFirst
    · exact (faro_perm long short hp' hp (Or.inr hd)).mem_iff.mpr (List.mem_append_left _ ha)
    · exact (faro_perm short long hp hp' (Or.inl hd)).mem_iff.mpr (List.mem_append_right _ ha)
  exact canonical_map_on f long (fun a ha b hb h => hinj (hmem a ha) (hmem b hb) h)

/-- Recover the full long child of a canonical singleton root. -/
theorem singletonLong_full_of_root {width n : ℕ} (hw : 0 < width) (hn : 1 < n)
    (shortFirst : Bool) {word left right : List ℕ}
    (hleft : left ∈ canonicalFullWords (if shortFirst then 1 else n-1) width)
    (hright : right ∈ canonicalFullWords (n-(if shortFirst then 1 else n-1)) width)
    (he : canonical word = canonical (faro left (right.map (· + (if shortFirst then 1 else n-1))))) :
    canonical (selectByMask word (singletonShuffleMask n width shortFirst)
      (if shortFirst then 1 else 0)) ∈ canonicalFullWords (n-1) width := by
  cases shortFirst
  · have hs : n-(n-1) = 1 := by omega
    change right ∈ canonicalFullWords (n-(n-1)) width at hright
    rw [hs] at hright
    have hr := oneBlock_word_eq hw hright
    have hlen : left.length = (n-1)*width := fullLabelWords_length hw hleft.1
    have hfresh : n-1 ∉ left := by
      intro hm
      have ht := generated_label_lt hw hleft.1.1 hm
      change n-1 < n-1 at ht
      exact (Nat.lt_irrefl _) ht
    have heq : canonical word = canonical (faro left (List.replicate width (n-1))) := by
      change canonical word = canonical (faro left (right.map (· + (n-1)))) at he
      simpa only [hr, List.map_replicate, Nat.zero_add] using he
    have hlong := singletonShuffle_canonical_long hw hn false hlen hfresh heq
    rw [hlong, hleft.2]
    exact hleft
  · change left ∈ canonicalFullWords 1 width at hleft
    change right ∈ canonicalFullWords (n-1) width at hright
    let shifted := right.map (· + 1)
    have hl := oneBlock_word_eq hw hleft
    have hlen : shifted.length = (n-1)*width := by
      simpa only [shifted, List.length_map] using fullLabelWords_length hw hright.1
    have hfresh : 0 ∉ shifted := by
      intro hm
      obtain ⟨b, _, he⟩ := List.mem_map.mp hm
      omega
    have heq : canonical word = canonical (faro (List.replicate width 0) shifted) := by
      change canonical word = canonical (faro left shifted) at he
      simpa only [hl] using he
    have hlong := singletonShuffle_canonical_long hw hn true hlen hfresh heq
    rw [hlong]
    have hcanon : canonical shifted = canonical right := canonical_map (· + 1)
      (fun _ _ h => Nat.add_right_cancel h) right
    rw [hcanon, hright.2]
    exact hright

/-- The generated long child of the forced root can be read from the raw slice. -/
theorem singletonLargeSlice_long_full {n width label : ℕ}
    (hw : width = 6 ∨ width = 7) (hn : width+2 ≤ n) (hn' : n ≤ 9)
    (shortFirst : Bool) {long : List ℕ} (hlen : long.length = (n-1)*width)
    (hfresh : label ∉ long)
    (hbig :
      let raw := if shortFirst then faro (List.replicate width label) long
        else faro long (List.replicate width label)
      canonical (singletonLargeSlice n width shortFirst raw) ∈ canonicalFullWords (n-1) width) :
    let raw := if shortFirst then faro (List.replicate width label) long
      else faro long (List.replicate width label)
    let larger := singletonLargeSlice n width shortFirst raw
    canonical (selectByMask larger (singletonShuffleMask (n-1) width (!shortFirst))
      (if shortFirst then 0 else 1)) ∈ canonicalFullWords (n-2) width := by
  obtain ⟨left, hleft, right, hright, he⟩ :=
    singletonLargeSlice_generated_children hw hn hn' shortFirst hlen hfresh hbig
  have hwpos : 0 < width := by omega
  have hnpos : 1 < n-1 := by omega
  cases shortFirst
  · exact singletonLong_full_of_root hwpos hnpos true hleft hright he
  · exact singletonLong_full_of_root hwpos hnpos false hleft hright he

/-- The positions of the long child of the opposite singleton root. -/
def singletonInnerLong (n width : ℕ) (shortFirst : Bool) (raw : List ℕ) : List ℕ :=
  selectByMask (singletonLargeSlice n width shortFirst raw)
    (singletonShuffleMask (n-1) width (!shortFirst)) (if shortFirst then 0 else 1)

theorem singletonInnerLong_map (n width : ℕ) (shortFirst : Bool) (raw : List ℕ) (f : ℕ → ℕ) :
    singletonInnerLong n width shortFirst (raw.map f) =
      (singletonInnerLong n width shortFirst raw).map f := by
  cases shortFirst <;> simp [singletonInnerLong, singletonLargeSlice, ← List.map_take,
    ← List.map_drop, selectByMask_map]

private theorem singletonInnerLong_endpoints_check (width : ℕ) (hw : width = 6 ∨ width = 7)
    (shortFirst : Bool) :
    let n := width+2
    let routed := singletonInnerLong n width shortFirst (singletonShuffleMask n width shortFirst)
    let marker : ℕ := if shortFirst then 0 else 1
    routed[0]? = some marker ∧ routed[width*width-1]? = some marker := by
  rcases hw with rfl | rfl <;> cases shortFirst <;> decide +kernel

private theorem singletonTag_at {word : List ℕ} {i label : ℕ} {shortFirst : Bool}
    (h : (word.map (singletonTag shortFirst label))[i]? = some (if shortFirst then 0 else 1)) :
    word[i]? = some label := by
  rw [List.getElem?_map] at h
  cases he : word[i]? with
  | none => simp [he] at h
  | some a =>
    have heq : a = label := by
      by_contra hn
      cases shortFirst <;> simp [he, singletonTag, hn] at h
    rw [heq]

/-- At width plus two blocks, the larger singleton-shuffle slice cannot
be generated. Its forced long child would have identical endpoints. -/
theorem widthPlusTwo_singletonLargeSlice_not_full {width label : ℕ}
    (hw : width = 6 ∨ width = 7) (shortFirst : Bool) {long : List ℕ}
    (hlen : long.length = (width+1)*width) (hfresh : label ∉ long) :
    let n := width+2
    let raw := if shortFirst then faro (List.replicate width label) long
      else faro long (List.replicate width label)
    canonical (singletonLargeSlice n width shortFirst raw) ∉ canonicalFullWords (n-1) width := by
  let n := width+2
  let raw := if shortFirst then faro (List.replicate width label) long
    else faro long (List.replicate width label)
  let child := singletonInnerLong n width shortFirst raw
  change canonical (singletonLargeSlice n width shortFirst raw) ∉ canonicalFullWords (n-1) width
  intro hbig
  have hsize : long.length = (n-1)*width := hlen
  have hfull : canonical child ∈ canonicalFullWords width width := by
    exact singletonLargeSlice_long_full hw (Nat.le_refl (width+2)) (by omega)
      shortFirst hsize hfresh hbig
  have hmap : child.map (singletonTag shortFirst label) =
      singletonInnerLong n width shortFirst (singletonShuffleMask n width shortFirst) := by
    change (singletonInnerLong n width shortFirst raw).map _ = _
    rw [← singletonInnerLong_map, singletonShuffle_labelMask shortFirst hsize hfresh]
  obtain ⟨hfirst, hlast⟩ := singletonInnerLong_endpoints_check width hw shortFirst
  have h0 : child[0]? = some label := singletonTag_at (hmap ▸ hfirst)
  have h1 : child[width*width-1]? = some label := singletonTag_at (hmap ▸ hlast)
  apply canonicalFullWords_distinct_endpoints hw (by omega) (by omega) hfull
  simp only [canonical, List.getElem?_map, h0, h1]

private def nineBlockChildMask (shortFirst : Bool) : List ℕ :=
  singletonInnerLong 9 6 shortFirst (singletonShuffleMask 9 6 shortFirst)

private def nineBlockChildOverlap (i : ℕ) (shortFirst shuffle : Bool) : ℕ :=
  (List.zipWith (fun x y => x == (if shortFirst then 0 else 1) && y == 0)
    (nineBlockChildMask shortFirst) (rootMask i (7-i) 6 shuffle)).count true

set_option maxHeartbeats 0 in
private theorem nineBlockChild_root_check :
    ∀ (i : Fin 7) (shortFirst shuffle : Bool), 0 < i.val →
      (shuffle = true → i.val ∣ 7-i.val ∨ 7-i.val ∣ i.val) →
      nineBlockChildOverlap i.val shortFirst shuffle % 6 = 0 →
      shuffle = true ∧ i.val = (if shortFirst then 6 else 1) := by
  decide +kernel

private def nineBlockSecondChild (shortFirst : Bool) (word : List ℕ) : List ℕ :=
  selectByMask word (singletonShuffleMask 7 6 (!shortFirst)) (if shortFirst then 0 else 1)

private theorem nineBlockSecondChild_full (shortFirst : Bool) {word : List ℕ}
    (hword : canonical word ∈ canonicalFullWords 7 6)
    (hmask : ∃ tag : ℕ → ℕ, (canonical word).map tag = nineBlockChildMask shortFirst) :
    canonical (nineBlockSecondChild shortFirst word) ∈ canonicalFullWords 6 6 := by
  have hwp : 0 < (6 : ℕ) := by decide
  rcases canonicalFullWords_decompose hwp hword with ⟨he, _⟩ |
    ⟨i, j, hi, hj, hij, left, hl, right, hr, hm⟩
  · omega
  have hj' : j = 7-i := by omega
  subst j
  let shifted := right.map (· + i)
  have hleft := fullLabelWords_length hwp hl.1
  have hright : shifted.length = (7-i)*6 := by
    simpa only [shifted, List.length_map] using fullLabelWords_length hwp hr.1
  have hd : left.Disjoint shifted := by
    intro a ha hb
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hb
    have := generated_label_lt hwp hl.1.1 ha
    omega
  have forced (shuffle : Bool) (hdiv : shuffle = true → i ∣ 7-i ∨ 7-i ∣ i)
      (htag : ∃ tag : ℕ → ℕ, (canonical word).map tag = rootMask i (7-i) 6 shuffle) :
      shuffle = true ∧ i = (if shortFirst then 6 else 1) := by
    have hdvd : 6 ∣ nineBlockChildOverlap i shortFirst shuffle :=
      rootMask_intersection_dvd hwp hword.1 hmask htag (if shortFirst then 0 else 1) 0
    exact nineBlockChild_root_check ⟨i, by omega⟩ shortFirst shuffle hi hdiv
      (Nat.mod_eq_zero_of_dvd hdvd)
  have notConcat (he : canonical word = left ++ shifted) : False := by
    have hc : canonical (left ++ shifted) = canonical word := by
      rw [← he, canonical_idempotent]
    have hm := canonical_join_rootMask hleft hright hd false
    have htag : ∃ tag : ℕ → ℕ, (canonical word).map tag = rootMask i (7-i) 6 false := by
      simpa only [Bool.false_eq_true, if_false, hc] using hm
    have hfalse := (forced false (by simp) htag).1
    contradiction
  by_cases hdiv : i ∣ 7-i ∨ 7-i ∣ i
  · simp only [joinPatterns, if_pos hdiv, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with he | he
    · exact (notConcat he).elim
    · have hm := canonical_join_rootMask hleft hright hd true
      have htag : ∃ tag : ℕ → ℕ, (canonical word).map tag = rootMask i (7-i) 6 true := by
        rw [he]
        simpa only [if_true] using hm
      have hi' := (forced true (fun _ => hdiv) htag).2
      cases shortFirst
      · change i = 1 at hi'
        subst i
        exact singletonLong_full_of_root hwp (by decide : 1 < 7) true hl hr he
      · change i = 6 at hi'
        subst i
        exact singletonLong_full_of_root hwp (by decide : 1 < 7) false hl hr he
  · simp only [joinPatterns, if_neg hdiv, List.mem_singleton] at hm
    exact (notConcat hm).elim

private theorem nineBlockSecondChild_endpoints (shortFirst : Bool) :
    let routed := nineBlockSecondChild shortFirst (nineBlockChildMask shortFirst)
    let marker : ℕ := if shortFirst then 0 else 1
    routed[0]? = some marker ∧ routed[35]? = some marker := by
  cases shortFirst <;> decide +kernel

/-- With nine blocks of width six, one further forced singleton root
gives a six-block child whose endpoints carry the original short label. -/
theorem nineBlock_widthSix_singletonLargeSlice_not_full {label : ℕ}
    (shortFirst : Bool) {long : List ℕ} (hlen : long.length = 48) (hfresh : label ∉ long) :
    let raw := if shortFirst then faro (List.replicate 6 label) long
      else faro long (List.replicate 6 label)
    canonical (singletonLargeSlice 9 6 shortFirst raw) ∉ canonicalFullWords 8 6 := by
  let raw := if shortFirst then faro (List.replicate 6 label) long
    else faro long (List.replicate 6 label)
  let child := singletonInnerLong 9 6 shortFirst raw
  let grand := nineBlockSecondChild shortFirst child
  change canonical (singletonLargeSlice 9 6 shortFirst raw) ∉ canonicalFullWords 8 6
  intro hbig
  have hfull : canonical child ∈ canonicalFullWords 7 6 :=
    singletonLargeSlice_long_full (n := 9) (Or.inl rfl) (by decide) (by decide) shortFirst hlen hfresh hbig
  have hmap : child.map (singletonTag shortFirst label) = nineBlockChildMask shortFirst := by
    change (singletonInnerLong 9 6 shortFirst raw).map _ = _
    rw [← singletonInnerLong_map, singletonShuffle_labelMask shortFirst (n := 9) hlen hfresh]
    rfl
  have hmask : ∃ tag : ℕ → ℕ, (canonical child).map tag = nineBlockChildMask shortFirst := by
    refine ⟨singletonTag shortFirst label ∘ (fun i => child.eraseDups[i]!), ?_⟩
    rw [← List.map_map, canonical_decode, hmap]
  have hgrand : canonical grand ∈ canonicalFullWords 6 6 :=
    nineBlockSecondChild_full shortFirst hfull hmask
  have hgrandMap : grand.map (singletonTag shortFirst label) =
      nineBlockSecondChild shortFirst (nineBlockChildMask shortFirst) := by
    unfold grand nineBlockSecondChild
    rw [← selectByMask_map, hmap]
  obtain ⟨hfirst, hlast⟩ := nineBlockSecondChild_endpoints shortFirst
  have h0 : grand[0]? = some label := singletonTag_at (hgrandMap ▸ hfirst)
  have h1 : grand[35]? = some label := singletonTag_at (hgrandMap ▸ hlast)
  apply sixBlock_widthSix_distinct_endpoints hgrand
  simp only [canonical, List.getElem?_map, h0, h1]

private theorem singletonLargeSlice_canonical (n width : ℕ) (shortFirst : Bool) (raw : List ℕ) :
    canonical (singletonLargeSlice n width shortFirst (canonical raw)) =
      canonical (singletonLargeSlice n width shortFirst raw) := by
  cases shortFirst
  · change canonical ((canonical raw).drop width) = canonical (raw.drop width)
    change canonical ((raw.map raw.eraseDups.idxOf).drop width) = _
    rw [← List.map_drop]
    exact canonical_map_on _ _ (fun _ ha _ hb h =>
      normalization_injective raw (List.mem_of_mem_drop ha) (List.mem_of_mem_drop hb) h)
  · change canonical ((canonical raw).take ((n-1)*width)) =
      canonical (raw.take ((n-1)*width))
    change canonical ((raw.map raw.eraseDups.idxOf).take ((n-1)*width)) = _
    rw [← List.map_take]
    exact canonical_map_on _ _ (fun _ ha _ hb h =>
      normalization_injective raw (List.mem_of_mem_take ha) (List.mem_of_mem_take hb) h)

/-- At the two comparison widths and through nine blocks, a singleton
shuffle has no proper cut into two generated full slices. -/
theorem singletonShuffle_no_generated_cut {n width cut label : ℕ}
    (hw : width = 6 ∨ width = 7) (hn : 2 ≤ n) (hn' : n ≤ 9)
    (hc : 0 < cut) (hc' : cut < n) (shortFirst : Bool) {long : List ℕ}
    (hlen : long.length = (n-1)*width) (hfresh : label ∉ long)
    (hfull :
      let raw := if shortFirst then faro (List.replicate width label) long
        else faro long (List.replicate width label)
      canonical raw ∈ canonicalFullWords n width)
    (hdisj :
      let word := canonical (if shortFirst then faro (List.replicate width label) long
        else faro long (List.replicate width label))
      (word.take (cut*width)).Disjoint (word.drop (cut*width))) :
    let word := canonical (if shortFirst then faro (List.replicate width label) long
      else faro long (List.replicate width label))
    ¬ (canonical (word.take (cut*width)) ∈ canonicalFullWords cut width ∧
      canonical (word.drop (cut*width)) ∈ canonicalFullWords (n-cut) width) := by
  let raw := if shortFirst then faro (List.replicate width label) long
    else faro long (List.replicate width label)
  let word := canonical raw
  change word ∈ canonicalFullWords n width at hfull
  change (word.take (cut*width)).Disjoint (word.drop (cut*width)) at hdisj
  change ¬ (canonical (word.take (cut*width)) ∈ canonicalFullWords cut width ∧
    canonical (word.drop (cut*width)) ∈ canonicalFullWords (n-cut) width)
  have hmask : ∃ tag : ℕ → ℕ, word.map tag = singletonShuffleMask n width shortFirst := by
    refine ⟨singletonTag shortFirst label ∘ (fun i => raw.eraseDups[i]!), ?_⟩
    change (canonical raw).map _ = _
    rw [← List.map_map, canonical_decode]
    exact singletonShuffle_labelMask shortFirst hlen hfresh
  have hconcat := canonical_concatCut_mask (by omega : 0 < width) hc'.le hfull hdisj
  obtain ⟨hwn, hcut⟩ := singletonShuffle_concat_cut hw hn hn' hc hc' shortFirst
    hfull.1 hmask hconcat
  by_cases he : n = width+1
  · subst n
    exact squareSingleton_no_generated_cut hw hc hc' shortFirst (by simpa using hlen)
      hfresh hfull hdisj
  intro ⟨hfirst, hlast⟩
  have hbig : canonical (singletonLargeSlice n width shortFirst raw) ∈
      canonicalFullWords (n-1) width := by
    rw [← singletonLargeSlice_canonical]
    change canonical (singletonLargeSlice n width shortFirst word) ∈ _
    cases shortFirst
    · change cut = 1 at hcut
      rw [hcut, Nat.one_mul] at hlast
      exact hlast
    · change cut = n-1 at hcut
      rw [hcut] at hfirst
      exact hfirst
  by_cases he' : n = width+2
  · subst n
    exact widthPlusTwo_singletonLargeSlice_not_full hw shortFirst hlen hfresh hbig
  have hwn' : width = 6 ∧ n = 9 := by omega
  obtain ⟨rfl, rfl⟩ := hwn'
  exact nineBlock_widthSix_singletonLargeSlice_not_full shortFirst hlen hfresh hbig

end A394819
