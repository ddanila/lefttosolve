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

private theorem singletonLargeSlice_labelMask {n width label : ℕ} (shortFirst : Bool)
    {long : List ℕ} (hlen : long.length = (n-1)*width) (hfresh : label ∉ long) :
    let raw := if shortFirst then faro (List.replicate width label) long
      else faro long (List.replicate width label)
    ∃ tag : ℕ → ℕ,
      (canonical (singletonLargeSlice n width shortFirst raw)).map tag =
        singletonLargeSlice n width shortFirst (singletonShuffleMask n width shortFirst) := by
  let raw := if shortFirst then faro (List.replicate width label) long
    else faro long (List.replicate width label)
  let marker : ℕ := if shortFirst then 0 else 1
  let other : ℕ := if shortFirst then 1 else 0
  let tag (a : ℕ) := if a = label then marker else other
  have hshort : (List.replicate width label).map tag = List.replicate width marker := by
    simp [tag]
  have hlong : long.map tag = List.replicate ((n-1)*width) other := by
    rw [← hlen]
    exact List.map_eq_replicate_iff.mpr (fun a ha => if_neg (fun (he : a = label) => hfresh (he ▸ ha)))
  have hmap : raw.map tag = singletonShuffleMask n width shortFirst := by
    cases shortFirst <;> simp [raw, singletonShuffleMask, rootMask, map_faro, hshort, hlong, marker, other]
  let larger := singletonLargeSlice n width shortFirst raw
  refine ⟨tag ∘ (fun i => larger.eraseDups[i]!), ?_⟩
  change (canonical larger).map _ = _
  rw [← List.map_map, canonical_decode, ← hmap]
  cases shortFirst <;> simp [larger, singletonLargeSlice]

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

end A394819
