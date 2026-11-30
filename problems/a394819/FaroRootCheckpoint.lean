import FaroRootCount
import FaroPackedCheckpoint

namespace A394819

theorem rootAcceptedOn_congr (width i j : ℕ) (shuffle : Bool)
    {lefts lefts' rights rights' : List (List ℕ)}
    (hl : lefts.Perm lefts') (hr : rights.Perm rights') (word : List ℕ) :
    rootAcceptedOn width i j shuffle lefts rights word =
      rootAcceptedOn width i j shuffle lefts' rights' word := by
  apply Bool.eq_iff_iff.mpr
  simp only [rootAcceptedOn, Bool.and_eq_true, List.contains_iff_mem, hl.mem_iff, hr.mem_iff]

/-- Compute the overlap using four child rows supplied by a checkpoint. -/
def rootOverlapOn (width i k l : ℕ) (first second : Bool)
    (lefts rights nextLefts nextRights : List (List ℕ)) : ℕ :=
  (lefts.map fun left => rights.countP fun right =>
    rootAcceptedFrom width i k l first second nextLefts nextRights left right).sum

theorem rootOverlapOn_append_lefts (width i k l : ℕ) (first second : Bool)
    (lefts more rights nextLefts nextRights : List (List ℕ)) :
    rootOverlapOn width i k l first second (lefts ++ more) rights nextLefts nextRights =
      rootOverlapOn width i k l first second lefts rights nextLefts nextRights +
        rootOverlapOn width i k l first second more rights nextLefts nextRights := by
  simp only [rootOverlapOn, List.map_append, List.sum_append]

theorem rootOverlapOn_append_rights (width i k l : ℕ) (first second : Bool)
    (lefts rights more nextLefts nextRights : List (List ℕ)) :
    rootOverlapOn width i k l first second lefts (rights ++ more) nextLefts nextRights =
      rootOverlapOn width i k l first second lefts rights nextLefts nextRights +
        rootOverlapOn width i k l first second lefts more nextLefts nextRights := by
  induction lefts with
  | nil => simp [rootOverlapOn]
  | cons left lefts ih =>
    simp only [rootOverlapOn, List.map_cons, List.sum_cons, List.countP_append] at ih ⊢
    rw [ih]
    ac_rfl

theorem rootOverlapOn_flatten_lefts (width i k l : ℕ) (first second : Bool)
    (rights nextLefts nextRights : List (List ℕ)) (batches : List (List (List ℕ))) :
    rootOverlapOn width i k l first second batches.flatten rights nextLefts nextRights =
      (batches.map fun lefts =>
        rootOverlapOn width i k l first second lefts rights nextLefts nextRights).sum := by
  induction batches with
  | nil => rfl
  | cons lefts batches ih =>
    simp only [List.flatten_cons, List.map_cons, List.sum_cons,
      rootOverlapOn_append_lefts, ih]

theorem rootOverlapOn_flatten_rights (width i k l : ℕ) (first second : Bool)
    (lefts nextLefts nextRights : List (List ℕ)) (batches : List (List (List ℕ))) :
    rootOverlapOn width i k l first second lefts batches.flatten nextLefts nextRights =
      (batches.map fun rights =>
        rootOverlapOn width i k l first second lefts rights nextLefts nextRights).sum := by
  induction batches with
  | nil => simp [rootOverlapOn]
  | cons rights batches ih =>
    simp only [List.flatten_cons, List.map_cons, List.sum_cons,
      rootOverlapOn_append_rights, ih]

theorem rootOverlapOn_eq_length (width i j k l : ℕ) (first second : Bool)
    (hw : 0 < width) (hkpos : 0 < k) (hlpos : 0 < l)
    {lefts rights nextLefts nextRights : List (List ℕ)}
    (hi : lefts.Perm (patternTable width i)[i]!)
    (hj : rights.Perm (patternTable width j)[j]!)
    (hk : nextLefts.Perm (patternTable width k)[k]!)
    (hl : nextRights.Perm (patternTable width l)[l]!) :
    rootOverlapOn width i k l first second lefts rights nextLefts nextRights =
      (rootOverlap width i j k l first second).length := by
  rw [rootOverlap_length_rows]
  unfold rootOverlapOn
  rw [(hi.map _).sum_eq]
  congr 1
  apply List.map_congr_left
  intro left _
  unfold rootOverlapRow rootAccepted
  have hmleft (word : List ℕ) : word ∈ nextLefts ↔ word ∈ canonicalFullWords k width :=
    hk.mem_iff.trans (mem_patternTable hw k hkpos word)
  have hmright (word : List ℕ) : word ∈ nextRights ↔ word ∈ canonicalFullWords l width :=
    hl.mem_iff.trans (mem_patternTable hw l hlpos word)
  simp only [rootAcceptedFrom_eq hw hkpos hlpos first second hmleft hmright,
    rootAcceptedOn_congr width k l second hk hl]
  exact hj.countP_eq _

/-- Unpacking a certified duplicate-free key row gives a permutation of the word row. -/
theorem checkpoint_decode_perm {width n : ℕ} (hw : 0 < width) (hn : 0 < n)
    (hb : n ≤ 16) (keys : List ℕ) (hkeys : keys.Nodup)
    (hmem : ∀ key, key ∈ keys ↔ key ∈ (packedJoinTable width n)[n]!) :
    (keys.map (unpackWord (n*width))).Perm (patternTable width n)[n]! := by
  have hdecode (word : List ℕ) (hwmem : word ∈ canonicalFullWords n width) :
      unpackWord (n*width) (packWord word) = word := by
    rw [← fullLabelWords_length hw hwmem.1]
    exact unpack_pack (fun _ h => (generated_label_lt hw hwmem.1.1 h).trans_le hb)
  have hpack (key : ℕ) (hk : key ∈ keys) :
      packWord (unpackWord (n*width) key) = key := by
    obtain ⟨word, hword, rfl⟩ := (mem_packedJoinTable hw n hn hb key).mp ((hmem key).mp hk)
    rw [hdecode word hword]
  apply (List.perm_ext_iff_of_nodup
    (hkeys.map_on (fun a ha b hb he => (hpack a ha).symm.trans
      ((congrArg packWord he).trans (hpack b hb)))) (patternTable_last_nodup width n)).mpr
  intro word
  rw [List.mem_map, mem_patternTable hw n hn]
  constructor
  · rintro ⟨key, hk, rfl⟩
    obtain ⟨original, hm, rfl⟩ := (mem_packedJoinTable hw n hn hb key).mp ((hmem key).mp hk)
    rwa [hdecode original hm]
  · intro hm
    exact ⟨packWord word, (hmem _).mpr ((mem_packedJoinTable hw n hn hb _).mpr
      ⟨word, hm, rfl⟩), hdecode word hm⟩

end A394819
