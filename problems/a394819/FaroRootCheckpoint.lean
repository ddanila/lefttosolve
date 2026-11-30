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

theorem checkpoint_decode_perm_of_length {width n : ℕ} (hw : 0 < width) (hn : 0 < n)
    (hb : n ≤ 16) (keys : List ℕ) (hlen : keys.length = packedJoinCount n width)
    (hmem : ∀ key, key ∈ keys ↔ key ∈ (packedJoinTable width n)[n]!) :
    (keys.map (unpackWord (n*width))).Perm (patternTable width n)[n]! := by
  apply checkpoint_decode_perm hw hn hb keys _ hmem
  apply (Multiset.toFinset_card_eq_card_iff_nodup (m := (keys : Multiset ℕ))).mp
  change keys.toFinset.card = keys.length
  have hset : keys.toFinset = ((packedJoinTable width n)[n]!).toFinset := by
    ext key
    simpa only [List.mem_toFinset] using hmem key
  rw [hset, List.toFinset_card_of_nodup (packedJoinTable_nodup width n)]
  exact hlen.symm

theorem checkpoint_mem_exact_of_cover_length {width n : ℕ}
    (keys : List ℕ) (hlen : keys.length = packedJoinCount n width)
    (hcover : ∀ key ∈ (packedJoinTable width n)[n]!, key ∈ keys) :
    ∀ key : ℕ, key ∈ keys ↔ key ∈ (packedJoinTable width n)[n]! := by
  let native := (packedJoinTable width n)[n]!
  have hs : native.toFinset ⊆ keys.toFinset := by
    intro k hk
    exact List.mem_toFinset.mpr (hcover k (List.mem_toFinset.mp hk))
  have hc : keys.toFinset.card ≤ native.toFinset.card := by
    rw [List.toFinset_card_of_nodup (packedJoinTable_nodup width n)]
    exact (List.toFinset_card_le keys).trans_eq hlen
  have he := Finset.eq_of_subset_of_card_le hs hc
  intro k
  exact ⟨fun hk => List.mem_toFinset.mp (he.symm ▸ List.mem_toFinset.mpr hk),
    hcover k⟩

theorem checkpoint_decode_perm_of_cover {width n : ℕ} (hw : 0 < width) (hn : 0 < n)
    (hb : n ≤ 16) (keys : List ℕ) (hlen : keys.length = packedJoinCount n width)
    (hcover : ∀ key ∈ (packedJoinTable width n)[n]!, key ∈ keys) :
    (keys.map (unpackWord (n*width))).Perm (patternTable width n)[n]! :=
  checkpoint_decode_perm_of_length hw hn hb keys hlen
    (checkpoint_mem_exact_of_cover_length keys hlen hcover)

theorem packedJoin_key_ne_zero {width n : ℕ} (hw : 0 < width) (hn : 1 < n)
    (hb : n ≤ 16) {key : ℕ} (hm : key ∈ (packedJoinTable width n)[n]!) : key ≠ 0 := by
  intro hz
  obtain ⟨word, hword, he⟩ := (mem_packedJoinTable hw n (by omega) hb key).mp hm
  have hdecode : unpackWord (n * width) (packWord word) = word := by
    rw [← fullLabelWords_length hw hword.1]
    exact unpack_pack (fun _ h => (generated_label_lt hw hword.1.1 h).trans_le hb)
  have hzero (length : ℕ) : unpackWord length 0 = List.replicate length 0 := by
    induction length with
    | zero => rfl
    | succ length ih => simp [unpackWord, List.replicate_succ, ih]
  have hcount := hword.1.2 (⟨1, hn⟩ : Fin n)
  change word.count 1 = width at hcount
  rw [he, hz, hzero] at hdecode
  rw [← hdecode] at hcount
  simp [List.count_replicate] at hcount
  omega

/-- Check a child against one residue bucket of packed words. -/
def packedChildContains (width n modulus : ℕ) (buckets : Array (List ℕ)) (word : List ℕ) : Bool :=
  let key := packWord word
  (buckets[key % modulus]!).contains key && (unpackWord (n * width) key == word)

theorem packedChildBucket_mem {width n modulus : ℕ} (hm : 0 < modulus)
    (buckets : Array (List ℕ)) (row : List ℕ)
    (hrow : ∀ key, key ∈ row ↔ key ∈ (packedJoinTable width n)[n]!)
    (hbuckets : ∀ b < modulus, buckets[b]! = checkpointBucket row modulus b)
    (key : ℕ) :
    key ∈ buckets[key % modulus]! ↔ key ∈ (packedJoinTable width n)[n]! := by
  rw [hbuckets _ (Nat.mod_lt _ hm)]
  simp only [checkpointBucket, mem_collectKeys, List.mem_filter, beq_self_eq_true, and_true, hrow]

/-- A bucket cover with the exact total size contains only genuine child keys. -/
theorem packedChildBuckets_sound_of_length {width n modulus : ℕ}
    (buckets : Array (List ℕ))
    (hcover : ∀ key ∈ (packedJoinTable width n)[n]!, key ∈ buckets[key % modulus]!)
    (hlen : buckets.toList.flatten.length = packedJoinCount n width) (b key : ℕ)
    (hkey : key ∈ buckets[b]!) : key ∈ (packedJoinTable width n)[n]! := by
  let original := (packedJoinTable width n)[n]!
  let stored := buckets.toList.flatten
  have hin (index k : ℕ) (hk : k ∈ buckets[index]!) : k ∈ stored := by
    by_cases hb : index < buckets.size
    · apply List.mem_flatten.mpr
      exact ⟨_, Array.getElem_mem_toList hb, getElem!_pos buckets index hb ▸ hk⟩
    · rw [getElem!_neg buckets index hb] at hk
      exact (List.not_mem_nil (show k ∈ ([] : List ℕ) from hk)).elim
  have hs : original.toFinset ⊆ stored.toFinset := by
    intro k hk
    exact List.mem_toFinset.mpr (hin (k % modulus) k (hcover k (List.mem_toFinset.mp hk)))
  have hc : stored.toFinset.card ≤ original.toFinset.card := by
    rw [List.toFinset_card_of_nodup (packedJoinTable_nodup width n)]
    exact (List.toFinset_card_le stored).trans_eq hlen
  have he := Finset.eq_of_subset_of_card_le hs hc
  apply List.mem_toFinset.mp
  rw [he]
  exact List.mem_toFinset.mpr (hin b key hkey)

theorem packedChildBuckets_exact_of_length {width n modulus : ℕ}
    (buckets : Array (List ℕ))
    (hcover : ∀ key ∈ (packedJoinTable width n)[n]!, key ∈ buckets[key % modulus]!)
    (hlen : buckets.toList.flatten.length = packedJoinCount n width) (key : ℕ) :
    key ∈ buckets[key % modulus]! ↔ key ∈ (packedJoinTable width n)[n]! :=
  ⟨packedChildBuckets_sound_of_length buckets hcover hlen (key % modulus) key, hcover key⟩

theorem packedChildContains_spec {width n modulus : ℕ} (hw : 0 < width) (hn : 0 < n)
    (hb : n ≤ 16) (buckets : Array (List ℕ))
    (hmem : ∀ key, key ∈ buckets[key % modulus]! ↔ key ∈ (packedJoinTable width n)[n]!)
    (word : List ℕ) :
    packedChildContains width n modulus buckets word = true ↔ word ∈ canonicalFullWords n width := by
  simp only [packedChildContains, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq, hmem,
    mem_packedJoinTable hw n hn hb]
  have hdecode (child : List ℕ) (hc : child ∈ canonicalFullWords n width) :
      unpackWord (n * width) (packWord child) = child := by
    rw [← fullLabelWords_length hw hc.1]
    exact unpack_pack (fun _ h => (generated_label_lt hw hc.1.1 h).trans_le hb)
  constructor
  · rintro ⟨⟨child, hc, he⟩, hword⟩
    rw [← he, hdecode child hc] at hword
    exact hword ▸ hc
  · intro hword
    exact ⟨⟨word, hword, rfl⟩, hdecode word hword⟩

/-- The alternate root lookup uses packed buckets in place of decoded child rows. -/
def rootAcceptedPackedOn (width i j modulus : ℕ) (shuffle : Bool)
    (lefts rights : Array (List ℕ)) (word : List ℕ) : Bool :=
  let mask := rootMask i j width shuffle
  let left := canonicalSequential (selectByMask word mask 0)
  let right := canonicalSequential (selectByMask word mask 1)
  decide (shuffle = true → i ∣ j ∨ j ∣ i) &&
    (word == canonicalRootOutput i shuffle left right) &&
    packedChildContains width i modulus lefts left &&
    packedChildContains width j modulus rights right

theorem rootAcceptedPackedOn_eq {width i j modulus : ℕ} (hw : 0 < width)
    (hi : 0 < i) (hj : 0 < j) (hib : i ≤ 16) (hjb : j ≤ 16) (shuffle : Bool)
    (lefts rights : Array (List ℕ))
    (hl : ∀ key, key ∈ lefts[key % modulus]! ↔ key ∈ (packedJoinTable width i)[i]!)
    (hr : ∀ key, key ∈ rights[key % modulus]! ↔ key ∈ (packedJoinTable width j)[j]!)
    (word : List ℕ) :
    rootAcceptedPackedOn width i j modulus shuffle lefts rights word =
      rootAccepted width i j shuffle word := by
  apply Bool.eq_iff_iff.mpr
  simp only [rootAcceptedPackedOn, rootAccepted, rootAcceptedOn, Bool.and_eq_true,
    packedChildContains_spec hw hi hib lefts hl, packedChildContains_spec hw hj hjb rights hr,
    List.contains_iff_mem, mem_patternTable hw i hi, mem_patternTable hw j hj]

/-- A concatenation can extract its children by slicing and subtracting the label shift. -/
def concatAcceptedPackedOn (width i j modulus : ℕ)
    (lefts rights : Array (List ℕ)) (word : List ℕ) : Bool :=
  let left := word.take (i*width)
  let tail := word.drop (i*width)
  let right := tail.map (· - i)
  packedChildContains width i modulus lefts left &&
    packedChildContains width j modulus rights right &&
    (right.map (· + i) == tail)

theorem concatAcceptedPackedOn_eq {width i j modulus : ℕ} (hw : 0 < width)
    (hi : 0 < i) (hj : 0 < j) (hib : i ≤ 16) (hjb : j ≤ 16)
    (lefts rights : Array (List ℕ))
    (hl : ∀ key, key ∈ lefts[key % modulus]! ↔ key ∈ (packedJoinTable width i)[i]!)
    (hr : ∀ key, key ∈ rights[key % modulus]! ↔ key ∈ (packedJoinTable width j)[j]!)
    (word : List ℕ) :
    concatAcceptedPackedOn width i j modulus lefts rights word =
      rootAccepted width i j false word := by
  apply Bool.eq_iff_iff.mpr
  simp only [concatAcceptedPackedOn, Bool.and_eq_true, beq_iff_eq,
    packedChildContains_spec hw hi hib lefts hl, packedChildContains_spec hw hj hjb rights hr,
    rootAccepted_spec hw hi hj, Bool.false_eq_true, false_implies, true_and]
  constructor
  · rintro ⟨⟨hleft, hright⟩, he⟩
    refine ⟨_, hleft, _, hright, ?_⟩
    simp only [canonicalRootOutput, Bool.false_eq_true, if_false, he, List.take_append_drop]
  · rintro ⟨left, hleft, right, hright, rfl⟩
    have hlen := fullLabelWords_length hw hleft.1
    simp only [canonicalRootOutput, Bool.false_eq_true, if_false, ← hlen,
      List.take_append_length, List.drop_append_length, List.map_map, Function.comp_def,
      Nat.add_sub_cancel, and_true]
    exact ⟨hleft, by simpa using hright⟩

/-- Test a concatenation using only packed keys and bucket lookups. -/
def packedConcatAccepted (width i j modulus : ℕ)
    (lefts rights : Array (List ℕ)) (key : ℕ) : Bool :=
  match packedConcatChildren width i j key with
  | none => false
  | some (left, right) =>
    (lefts[left % modulus]!).contains left && (rights[right % modulus]!).contains right

/-- Check two supplied bucket positions as witnesses for a packed concatenation. -/
def packedConcatWitness (width i j key : ℕ) (lefts rights : Array (List ℕ))
    (leftPos rightPos : ℕ × ℕ) : Bool :=
  match (lefts[leftPos.1]!)[leftPos.2]?, (rights[rightPos.1]!)[rightPos.2]? with
  | some a, some b => packedConcatKey width i j a b == key
  | _, _ => false

/-- Test two positions with the same label on opposite sides of a cut. -/
def packedCutConflict (length cut key leftPos rightPos : ℕ) : Bool :=
  decide (leftPos < cut ∧ cut ≤ rightPos ∧ rightPos < length) &&
    (key / 16^leftPos % 16 == key / 16^rightPos % 16)

private theorem unpackWord_getElem?_digit (length key pos : ℕ) (hp : pos < length) :
    (unpackWord length key)[pos]? = some (key / 16^pos % 16) := by
  induction pos generalizing length key with
  | zero =>
    cases length with
    | zero => omega
    | succ length => simp [unpackWord]
  | succ pos ih =>
    cases length with
    | zero => omega
    | succ length =>
      simp only [unpackWord, List.getElem?_cons_succ, ih length (key/16) (by omega),
        Nat.div_div_eq_div_mul, pow_succ']

theorem packedCutConflict_not_concat {width i j key leftPos rightPos : ℕ}
    (hw : 0 < width) (hi : 0 < i) (hj : 0 < j) (hb : i+j ≤ 16)
    (hc : packedCutConflict ((i+j)*width) (i*width) key leftPos rightPos = true) :
    ¬ ∃ word ∈ rootWords width i j false, packWord word = key := by
  simp only [packedCutConflict, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  rintro ⟨word, hm, rfl⟩
  obtain ⟨left, hl, right, hr, rfl⟩ := (mem_rootWords hw hi hj false word).mp hm
  obtain ⟨hleft, hright, hsep, _⟩ := canonicalRootOutput_data hw false (by simp) hl hr
  let tail := right.map (· + i)
  change _ ∧ packWord (left ++ tail) / 16^leftPos % 16 =
      packWord (left ++ tail) / 16^rightPos % 16 at hc
  have hlen : (left ++ tail).length = (i+j)*width := by
    rw [List.length_append, hleft, hright, Nat.add_mul]
  have hdec : unpackWord ((i+j)*width) (packWord (left ++ tail)) = left ++ tail := by
    rw [← hlen]
    apply unpack_pack
    intro a ha
    rcases List.mem_append.mp ha with hl' | hr'
    · exact (generated_label_lt hw hl.1.1 hl').trans_le (by omega)
    · obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hr'
      have := generated_label_lt hw hr.1.1 hb'
      omega
  have h₁ := unpackWord_getElem?_digit ((i+j)*width) (packWord (left ++ tail)) leftPos (by omega)
  have h₂ := unpackWord_getElem?_digit ((i+j)*width) (packWord (left ++ tail)) rightPos hc.1.2.2
  rw [hdec, List.getElem?_append_left (by omega : leftPos < left.length)] at h₁
  rw [hdec, List.getElem?_append_right (by omega : left.length ≤ rightPos), ← hc.2] at h₂
  exact hsep (List.mem_of_getElem? h₁) (List.mem_of_getElem? h₂)

/-- Check two equal labels assigned to opposite sides of a root mask. -/
def packedMaskConflict (mask : List ℕ) (key leftPos rightPos : ℕ) : Bool :=
  (mask[leftPos]? == some 0) && (mask[rightPos]? == some 1) &&
    (key / 16^leftPos % 16 == key / 16^rightPos % 16)

theorem packedMaskConflict_map (mask raw : List ℕ) (rename : ℕ → ℕ)
    (hlen : mask.length = raw.length)
    (hraw : ∀ a ∈ raw, a < 16) (hrenamed : ∀ a ∈ raw.map rename, a < 16)
    (leftPos rightPos : ℕ)
    (hc : packedMaskConflict mask (packWord raw) leftPos rightPos = true) :
    packedMaskConflict mask (packWord (raw.map rename)) leftPos rightPos = true := by
  simp only [packedMaskConflict, Bool.and_eq_true, beq_iff_eq] at hc ⊢
  obtain ⟨⟨hleft, hright⟩, heq⟩ := hc
  refine ⟨⟨hleft, hright⟩, ?_⟩
  have digits (pos : ℕ) (hp : pos < raw.length) :
      (raw.map rename)[pos]? = some (packWord (raw.map rename) / 16^pos % 16) := by
    have h := unpackWord_getElem?_digit (raw.map rename).length
      (packWord (raw.map rename)) pos (by simpa using hp)
    rwa [unpack_pack hrenamed] at h
  have rawDigits (pos : ℕ) (hp : pos < raw.length) :
      raw[pos]? = some (packWord raw / 16^pos % 16) := by
    have h := unpackWord_getElem?_digit raw.length (packWord raw) pos hp
    rwa [unpack_pack hraw] at h
  have ha : leftPos < raw.length := hlen ▸ (List.getElem?_eq_some_iff.mp hleft).1
  have hb : rightPos < raw.length := hlen ▸ (List.getElem?_eq_some_iff.mp hright).1
  have hsame : raw[leftPos]? = raw[rightPos]? :=
    (rawDigits _ ha).trans (congrArg some heq |>.trans (rawDigits _ hb).symm)
  apply Option.some.inj
  rw [← digits _ ha, ← digits _ hb, List.getElem?_map, List.getElem?_map, hsame]

theorem packedMaskConflict_not_root {width i j key leftPos rightPos : ℕ} (hw : 0 < width)
    (hi : 0 < i) (hj : 0 < j) (hb : i+j ≤ 16) (shuffle : Bool)
    (hd : shuffle = true → i ∣ j ∨ j ∣ i)
    (hc : packedMaskConflict (rootMask i j width shuffle) key leftPos rightPos = true) :
    ¬ ∃ word ∈ rootWords width i j shuffle, packWord word = key := by
  simp only [packedMaskConflict, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨hleft, hright⟩, heq⟩ := hc
  rintro ⟨word, hm, rfl⟩
  obtain ⟨left, hl, right, hr, rfl⟩ := (mem_rootWords hw hi hj shuffle word).mp hm
  let result := canonicalRootOutput i shuffle left right
  have hresult : result ∈ canonicalFullWords (i+j) width := by
    apply joinPatterns_canonicalFullWords hw hl hr
    cases shuffle with
    | false => unfold result canonicalRootOutput joinPatterns; split <;> simp
    | true =>
      have he := (canonicalRootOutput_data hw true hd hl hr).2.2.2
      simpa [result, joinPatterns, hd rfl] using
        (show canonicalRootOutput i true left right ∈
          [left ++ right.map (· + i),
            canonical (OMA.S_oeis_a394819.faro left (right.map (· + i)))] from by
            simp [he])
  obtain ⟨tag, htag⟩ := canonicalRootOutput_has_mask hw shuffle hd hl hr
  change result.map tag = _ at htag
  change packWord result / 16^leftPos % 16 = packWord result / 16^rightPos % 16 at heq
  have hp : leftPos < result.length := by
    simpa only [← htag, List.length_map] using (List.getElem?_eq_some_iff.mp hleft).1
  have hq : rightPos < result.length := by
    simpa only [← htag, List.length_map] using (List.getElem?_eq_some_iff.mp hright).1
  have hdec : unpackWord result.length (packWord result) = result :=
    unpack_pack (fun _ ha => (generated_label_lt hw hresult.1.1 ha).trans_le hb)
  have ha := unpackWord_getElem?_digit result.length (packWord result) leftPos hp
  have hb' := unpackWord_getElem?_digit result.length (packWord result) rightPos hq
  rw [hdec] at ha hb'
  rw [← htag, List.getElem?_map, ha] at hleft
  rw [← htag, List.getElem?_map, hb', ← heq] at hright
  simp only [Option.map_some, Option.some.injEq] at hleft hright
  exact (by decide : (0 : ℕ) ≠ 1) (hleft.symm.trans hright)

theorem packedConcatWitness_sound {width i j key : ℕ} (hw : 0 < width)
    (hi : 0 < i) (hj : 0 < j) (hib : i ≤ 16) (hjb : j ≤ 16)
    (lefts rights : Array (List ℕ))
    (hl : ∀ bucket key : ℕ, key ∈ lefts[bucket]! → key ∈ (packedJoinTable width i)[i]!)
    (hr : ∀ bucket key : ℕ, key ∈ rights[bucket]! → key ∈ (packedJoinTable width j)[j]!)
    (leftPos rightPos : ℕ × ℕ)
    (h : packedConcatWitness width i j key lefts rights leftPos rightPos = true) :
    ∃ word ∈ rootWords width i j false, packWord word = key := by
  cases ha : (lefts[leftPos.1]!)[leftPos.2]? with
  | none => simp [packedConcatWitness, ha] at h
  | some a =>
    cases hb : (rights[rightPos.1]!)[rightPos.2]? with
    | none => simp [packedConcatWitness, ha, hb] at h
    | some b =>
      simp only [packedConcatWitness, ha, hb, beq_iff_eq] at h
      obtain ⟨left, hleft, rfl⟩ := (mem_packedJoinTable hw i hi hib a).mp
        (hl _ _ (List.mem_of_getElem? ha))
      obtain ⟨right, hright, rfl⟩ := (mem_packedJoinTable hw j hj hjb b).mp
        (hr _ _ (List.mem_of_getElem? hb))
      refine ⟨canonicalRootOutput i false left right,
        (mem_rootWords hw hi hj false _).mpr ⟨left, hleft, right, hright, rfl⟩, ?_⟩
      exact (packedConcatKey_eq width i j left right
        (fullLabelWords_length hw hleft.1) (fullLabelWords_length hw hright.1)).symm.trans h

/-- Verify that a given pair of child slots produces a packed shuffle key. -/
def packedShuffleWitness (width i j key : ℕ) (lefts rights : Array (List ℕ))
    (leftPos rightPos : ℕ × ℕ) : Bool :=
  match (lefts[leftPos.1]!)[leftPos.2]?, (rights[rightPos.1]!)[rightPos.2]? with
  | some a, some b => (packedJoin width i j a b)[1]? == some key
  | _, _ => false

theorem packedShuffleWitness_sound {width i j key : ℕ} (hw : 0 < width)
    (hi : 0 < i) (hj : 0 < j) (hb : i+j ≤ 16) (hd : i ∣ j ∨ j ∣ i)
    (lefts rights : Array (List ℕ))
    (hl : ∀ bucket key : ℕ, key ∈ lefts[bucket]! → key ∈ (packedJoinTable width i)[i]!)
    (hr : ∀ bucket key : ℕ, key ∈ rights[bucket]! → key ∈ (packedJoinTable width j)[j]!)
    (leftPos rightPos : ℕ × ℕ)
    (h : packedShuffleWitness width i j key lefts rights leftPos rightPos = true) :
    ∃ word ∈ rootWords width i j true, packWord word = key := by
  cases ha : (lefts[leftPos.1]!)[leftPos.2]? with
  | none => simp [packedShuffleWitness, ha] at h
  | some a =>
    cases hc : (rights[rightPos.1]!)[rightPos.2]? with
    | none => simp [packedShuffleWitness, ha, hc] at h
    | some b =>
      simp only [packedShuffleWitness, ha, hc, beq_iff_eq] at h
      obtain ⟨left, hleft, rfl⟩ := (mem_packedJoinTable hw i hi (by omega) a).mp
        (hl _ _ (List.mem_of_getElem? ha))
      obtain ⟨right, hright, rfl⟩ := (mem_packedJoinTable hw j hj (by omega) b).mp
        (hr _ _ (List.mem_of_getElem? hc))
      have hlb : ∀ x ∈ left, x < 16 := fun _ hx =>
        (generated_label_lt hw hleft.1.1 hx).trans_le (by omega)
      have hrb : ∀ x ∈ right, x+i < 16 := by
        intro x hx
        have := generated_label_lt hw hright.1.1 hx
        omega
      rw [packedJoin_eq width i j hw hi hj left right (fullLabelWords_length hw hleft.1)
        (fullLabelWords_length hw hright.1) hlb hrb] at h
      have he := (canonicalRootOutput_data hw true (fun _ => hd) hleft hright).2.2.2
      refine ⟨canonicalRootOutput i true left right,
        (mem_rootWords hw hi hj true _).mpr ⟨left, hleft, right, hright, rfl⟩, ?_⟩
      simpa [joinPatterns, hd, he] using h

theorem packedConcatAccepted_spec {width i j modulus : ℕ} (hw : 0 < width)
    (hi : 0 < i) (hj : 0 < j) (hib : i ≤ 16) (hjb : j ≤ 16)
    (lefts rights : Array (List ℕ))
    (hl : ∀ key, key ∈ lefts[key % modulus]! ↔ key ∈ (packedJoinTable width i)[i]!)
    (hr : ∀ key, key ∈ rights[key % modulus]! ↔ key ∈ (packedJoinTable width j)[j]!)
    (key : ℕ) :
    packedConcatAccepted width i j modulus lefts rights key = true ↔
      ∃ word ∈ rootWords width i j false, packWord word = key := by
  have hbound (left : List ℕ) (hm : left ∈ canonicalFullWords i width) :
      packWord left < 16^(i*width) := by
    rw [← fullLabelWords_length hw hm.1]
    exact packWord_bound (fun _ ha => (generated_label_lt hw hm.1.1 ha).trans_le hib)
  constructor
  · intro h
    cases he : packedConcatChildren width i j key with
    | none => simp [packedConcatAccepted, he] at h
    | some pair =>
      obtain ⟨a, b⟩ := pair
      simp only [packedConcatAccepted, he, Bool.and_eq_true, List.contains_iff_mem, hl, hr,
        mem_packedJoinTable hw i hi hib, mem_packedJoinTable hw j hj hjb] at h
      obtain ⟨⟨left, hleft, rfl⟩, right, hright, rfl⟩ := h
      refine ⟨canonicalRootOutput i false left right,
        (mem_rootWords hw hi hj false _).mpr ⟨left, hleft, right, hright, rfl⟩, ?_⟩
      have hk := (packedConcatChildren_spec (hbound _ hleft)).mp he
      exact (packedConcatKey_eq width i j left right
        (fullLabelWords_length hw hleft.1) (fullLabelWords_length hw hright.1)).symm.trans hk.symm
  · rintro ⟨word, hm, rfl⟩
    obtain ⟨left, hleft, right, hright, rfl⟩ := (mem_rootWords hw hi hj false word).mp hm
    have hk : packedConcatChildren width i j (packWord (canonicalRootOutput i false left right)) =
        some (packWord left, packWord right) :=
      (packedConcatChildren_spec (hbound _ hleft)).mpr
        (packedConcatKey_eq width i j left right
          (fullLabelWords_length hw hleft.1) (fullLabelWords_length hw hright.1)).symm
    unfold packedConcatAccepted
    rw [hk]
    simp only [Bool.and_eq_true, List.contains_iff_mem, hl, hr,
      mem_packedJoinTable hw i hi hib, mem_packedJoinTable hw j hj hjb]
    exact ⟨⟨left, hleft, rfl⟩, right, hright, rfl⟩

theorem packedConcatAccepted_eq_rootAccepted {width i j modulus : ℕ} (hw : 0 < width)
    (hi : 0 < i) (hj : 0 < j) (hb : i+j ≤ 16) (lefts rights : Array (List ℕ))
    (hl : ∀ key, key ∈ lefts[key % modulus]! ↔ key ∈ (packedJoinTable width i)[i]!)
    (hr : ∀ key, key ∈ rights[key % modulus]! ↔ key ∈ (packedJoinTable width j)[j]!)
    {word : List ℕ} (hword : word ∈ canonicalFullWords (i+j) width) :
    packedConcatAccepted width i j modulus lefts rights (packWord word) =
      rootAccepted width i j false word := by
  apply Bool.eq_iff_iff.mpr
  rw [packedConcatAccepted_spec hw hi hj (by omega) (by omega) lefts rights hl hr,
    rootAccepted_spec hw hi hj]
  simp only [Bool.false_eq_true, false_implies, true_and]
  constructor
  · rintro ⟨other, hm, he⟩
    obtain ⟨left, hleft, right, hright, rfl⟩ := (mem_rootWords hw hi hj false other).mp hm
    have hother : canonicalRootOutput i false left right ∈ canonicalFullWords (i+j) width := by
      apply joinPatterns_canonicalFullWords hw hleft hright
      unfold joinPatterns canonicalRootOutput
      split <;> simp
    refine ⟨left, hleft, right, hright, ?_⟩
    exact packWord_injective_of_length
      (fun _ ha => (generated_label_lt hw hword.1.1 ha).trans_le hb)
      (fun _ ha => (generated_label_lt hw hother.1.1 ha).trans_le hb)
      ((fullLabelWords_length hw hword.1).trans (fullLabelWords_length hw hother.1).symm)
      he.symm
  · rintro ⟨left, hleft, right, hright, rfl⟩
    exact ⟨_, (mem_rootWords hw hi hj false _).mpr ⟨left, hleft, right, hright, rfl⟩, rfl⟩

inductive ConcatDecision where
  | rejected (split : ℕ) (leftPos rightPos : ℕ × ℕ)
  | survives (conflicts : List (ℕ × ℕ × ℕ))

def ConcatDecision.survivesLater : ConcatDecision → Bool
  | .rejected .. => false
  | .survives _ => true

def packedConcatSurvives (width n modulus : ℕ)
    (buckets : ℕ → Array (List ℕ)) (splits : List ℕ) (key : ℕ) : Bool :=
  !(splits.any fun i =>
    packedConcatAccepted width i (n-i) modulus (buckets i) (buckets (n-i)) key)

def checkConcatDecision (width n modulus : ℕ)
    (buckets : ℕ → Array (List ℕ)) (splits : List ℕ) (key : ℕ) : ConcatDecision → Bool
  | .rejected i leftPos rightPos =>
    splits.contains i &&
      packedConcatWitness width i (n-i) key (buckets i) (buckets (n-i)) leftPos rightPos
  | .survives conflicts =>
    splits.all fun i =>
      (conflicts.any fun (j,l,r) => j == i && packedCutConflict (n*width) (i*width) key l r) ||
      !(packedConcatAccepted width i (n-i) modulus (buckets i) (buckets (n-i)) key)

theorem checkConcatDecision_sound {width n modulus : ℕ} (hw : 0 < width) (hn : n ≤ 16)
    (buckets : ℕ → Array (List ℕ)) (splits : List ℕ)
    (hs : ∀ i ∈ splits, 0 < i ∧ i < n)
    (hmem : ∀ i, 0 < i → i < n → ∀ key,
      key ∈ (buckets i)[key % modulus]! ↔ key ∈ (packedJoinTable width i)[i]!)
    (hsound : ∀ i, 0 < i → i < n → ∀ b key : ℕ,
      key ∈ (buckets i)[b]! → key ∈ (packedJoinTable width i)[i]!)
    (key : ℕ) (cert : ConcatDecision)
    (h : checkConcatDecision width n modulus buckets splits key cert = true) :
    cert.survivesLater = packedConcatSurvives width n modulus buckets splits key := by
  have spec (i : ℕ) (hi : i ∈ splits) :
      packedConcatAccepted width i (n-i) modulus (buckets i) (buckets (n-i)) key = true ↔
        ∃ word ∈ rootWords width i (n-i) false, packWord word = key := by
    obtain ⟨hp, hlt⟩ := hs i hi
    exact packedConcatAccepted_spec hw hp (by omega) (by omega) (by omega)
      _ _ (hmem i hp hlt) (hmem (n-i) (by omega) (by omega)) key
  cases cert with
  | rejected i leftPos rightPos =>
    simp only [checkConcatDecision, Bool.and_eq_true] at h
    obtain ⟨hi, hwitness⟩ := h
    have him := List.contains_iff_mem.mp hi
    obtain ⟨hp, hlt⟩ := hs i him
    have ha := (spec i him).mpr (packedConcatWitness_sound hw hp (by omega) (by omega) (by omega)
      _ _ (hsound i hp hlt) (hsound (n-i) (by omega) (by omega)) _ _ hwitness)
    have hhit : (splits.any fun x =>
        packedConcatAccepted width x (n-x) modulus (buckets x) (buckets (n-x)) key) = true :=
      List.any_eq_true.mpr ⟨i, him, ha⟩
    simp [ConcatDecision.survivesLater, packedConcatSurvives, hhit]
  | survives conflicts =>
    have hnone : (splits.any fun i =>
        packedConcatAccepted width i (n-i) modulus (buckets i) (buckets (n-i)) key) = false := by
      apply Bool.eq_false_iff.mpr
      intro ha
      obtain ⟨i, hi, hit⟩ := List.any_eq_true.mp ha
      have hopt := List.all_eq_true.mp h i hi
      simp only [hit, Bool.not_true, Bool.or_false] at hopt
      obtain ⟨⟨j,l,r⟩, _, hconflict⟩ := List.any_eq_true.mp hopt
      simp only [Bool.and_eq_true] at hconflict
      obtain ⟨_, hc⟩ := hconflict
      obtain ⟨hp, hlt⟩ := hs i hi
      have hn' : i + (n-i) = n := by omega
      rw [← hn'] at hc
      exact packedCutConflict_not_concat hw hp (by omega) (by omega) hc ((spec i hi).mp hit)
    simp [ConcatDecision.survivesLater, packedConcatSurvives, hnone]

theorem checkConcatDecisions_count {width n modulus : ℕ} (hw : 0 < width) (hn : n ≤ 16)
    (buckets : ℕ → Array (List ℕ)) (splits : List ℕ)
    (hs : ∀ i ∈ splits, 0 < i ∧ i < n)
    (hmem : ∀ i, 0 < i → i < n → ∀ key,
      key ∈ (buckets i)[key % modulus]! ↔ key ∈ (packedJoinTable width i)[i]!)
    (hsound : ∀ i, 0 < i → i < n → ∀ b key : ℕ,
      key ∈ (buckets i)[b]! → key ∈ (packedJoinTable width i)[i]!)
    (encode : ℕ → ℕ) (batch : List (ℕ × ConcatDecision))
    (h : batch.all (fun p => checkConcatDecision width n modulus buckets splits
      (encode p.1) p.2) = true) :
    batch.countP (fun p => p.2.survivesLater) =
      (batch.map Prod.fst).countP (fun key =>
        packedConcatSurvives width n modulus buckets splits (encode key)) := by
  simp only [List.countP_map, Function.comp_def]
  apply List.countP_congr
  intro p hp
  rw [checkConcatDecision_sound hw hn buckets splits hs hmem hsound _
    p.2 (List.all_eq_true.mp h p hp)]

def packedShuffleSurvives (width n modulus : ℕ)
    (buckets : ℕ → Array (List ℕ)) (splits : List ℕ) (key : ℕ) : Bool :=
  let word := unpackWord (n*width) key
  !(splits.any fun i =>
    rootAcceptedPackedOn width i (n-i) modulus true (buckets i) (buckets (n-i)) word)

theorem packedFirstShuffleKey_eq {width : ℕ} (hw : 0 < width)
    {right : List ℕ} (hr : right ∈ canonicalFullWords 8 width) :
    (packedJoin width 1 8 0 (packWord right))[1]! =
      packWord (canonicalRootOutput 1 true (List.replicate width 0) right) := by
  let left := List.replicate width 0
  have hl : left ∈ canonicalFullWords 1 width := singleBlock_canonicalFullWords width
  have hd : 1 ∣ 8 ∨ 8 ∣ 1 := Or.inl (one_dvd _)
  have hlb : ∀ x ∈ left, x < 16 := fun _ hx =>
    (generated_label_lt hw hl.1.1 hx).trans_le (by decide)
  have hrb : ∀ x ∈ right, x+1 < 16 := by
    intro x hx
    have := generated_label_lt hw hr.1.1 hx
    omega
  have hp : packWord left = 0 := packWord_replicate_zero width
  change (packedJoin width 1 8 0 (packWord right))[1]! =
    packWord (canonicalRootOutput 1 true left right)
  nth_rw 1 [← hp]
  rw [packedJoin_eq width 1 8 hw (by decide) (by decide) left right
    (fullLabelWords_length hw hl.1) (fullLabelWords_length hw hr.1) hlb hrb]
  have he := (canonicalRootOutput_data hw true (fun _ => hd) hl hr).2.2.2
  simp only [joinPatterns, if_pos hd, he, if_true]
  rfl

theorem packedFirstShuffleKey_mem {width key : ℕ} (hw : 0 < width)
    (hkey : key ∈ (packedJoinTable width 8)[8]!) :
    (packedJoin width 1 8 0 key)[1]! ∈ (packedJoinTable width 9)[9]! := by
  obtain ⟨right, hr, rfl⟩ := (mem_packedJoinTable hw 8 (by decide) (by decide) key).mp hkey
  rw [packedFirstShuffleKey_eq hw hr]
  have hl : List.replicate width 0 ∈ canonicalFullWords 1 width :=
    singleBlock_canonicalFullWords width
  refine (mem_packedJoinTable hw 9 (by decide) (by decide) _).mpr ⟨_, ?_, rfl⟩
  apply joinPatterns_canonicalFullWords hw hl hr
  have he := (canonicalRootOutput_data hw true (fun _ => Or.inl (one_dvd _)) hl hr).2.2.2
  simp [joinPatterns, he]

def checkShuffleDecision (width n modulus : ℕ)
    (buckets : ℕ → Array (List ℕ)) (splits : List ℕ) (key : ℕ) : ConcatDecision → Bool
  | .rejected i leftPos rightPos =>
    splits.contains i &&
      packedShuffleWitness width i (n-i) key (buckets i) (buckets (n-i)) leftPos rightPos
  | .survives conflicts =>
    splits.all fun i =>
      (conflicts.any fun (j,l,r) => j == i &&
        packedMaskConflict (rootMask i (n-i) width true) key l r) ||
      !(rootAcceptedPackedOn width i (n-i) modulus true (buckets i) (buckets (n-i))
        (unpackWord (n*width) key))

theorem checkShuffleDecision_sound {width n modulus : ℕ} (hw : 0 < width) (hn : n ≤ 16)
    (buckets : ℕ → Array (List ℕ)) (splits : List ℕ)
    (hs : ∀ i ∈ splits, 0 < i ∧ i < n ∧ (i ∣ n-i ∨ n-i ∣ i))
    (hmem : ∀ i, 0 < i → i < n → ∀ key,
      key ∈ (buckets i)[key % modulus]! ↔ key ∈ (packedJoinTable width i)[i]!)
    (hsound : ∀ i, 0 < i → i < n → ∀ b key : ℕ,
      key ∈ (buckets i)[b]! → key ∈ (packedJoinTable width i)[i]!)
    (key : ℕ) (cert : ConcatDecision) (hkey : key ∈ (packedJoinTable width n)[n]!)
    (h : checkShuffleDecision width n modulus buckets splits key cert = true) :
    cert.survivesLater = packedShuffleSurvives width n modulus buckets splits key := by
  have hspec (i : ℕ) (hi : i ∈ splits) :
      rootAcceptedPackedOn width i (n-i) modulus true (buckets i) (buckets (n-i))
        (unpackWord (n*width) key) = true ↔
        ∃ word ∈ rootWords width i (n-i) true, packWord word = key := by
    obtain ⟨hip, hib, hdiv⟩ := hs i hi
    have hj : 0 < n-i := by omega
    rw [rootAcceptedPackedOn_eq hw hip hj (by omega) (by omega) _ _ _
      (hmem i hip hib) (hmem _ hj (by omega)), rootAccepted_spec hw hip hj]
    simp only [true_implies, hdiv, true_and]
    obtain ⟨original, horiginal, rfl⟩ :=
      (mem_packedJoinTable hw n (by omega) hn key).mp hkey
    have hdec : unpackWord (n*width) (packWord original) = original := by
      rw [← fullLabelWords_length hw horiginal.1]
      exact unpack_pack (fun _ ha => (generated_label_lt hw horiginal.1.1 ha).trans_le hn)
    rw [hdec]
    constructor
    · rintro ⟨left, hl, right, hr, rfl⟩
      exact ⟨_, (mem_rootWords hw hip hj true _).mpr ⟨left, hl, right, hr, rfl⟩, rfl⟩
    · rintro ⟨word, hm, he⟩
      obtain ⟨left, hl, right, hr, rfl⟩ := (mem_rootWords hw hip hj true word).mp hm
      have hw' : canonicalRootOutput i true left right ∈ canonicalFullWords (i+(n-i)) width := by
        apply joinPatterns_canonicalFullWords hw hl hr
        have hab := (canonicalRootOutput_data hw true (fun _ => hdiv) hl hr).2.2.2
        simp only [joinPatterns, if_pos hdiv, hab, if_true]
        simp
      refine ⟨left, hl, right, hr, ?_⟩
      have hsum : i+(n-i) = n := by omega
      rw [hsum] at hw'
      exact packWord_injective_of_length
        (fun _ ha => (generated_label_lt hw horiginal.1.1 ha).trans_le hn)
        (fun _ ha => (generated_label_lt hw hw'.1.1 ha).trans_le hn)
        ((fullLabelWords_length hw horiginal.1).trans (fullLabelWords_length hw hw'.1).symm) he.symm
  let accepts := fun i => rootAcceptedPackedOn width i (n-i) modulus true
    (buckets i) (buckets (n-i)) (unpackWord (n*width) key)
  change cert.survivesLater = !(splits.any accepts)
  cases cert with
  | rejected i leftPos rightPos =>
    simp only [checkShuffleDecision, Bool.and_eq_true, List.contains_iff_mem] at h
    obtain ⟨hi, hwitness⟩ := h
    obtain ⟨hp, hlt, hd⟩ := hs i hi
    have ha : accepts i = true := (hspec i hi).mpr
      (packedShuffleWitness_sound hw hp (by omega) (by omega) hd _ _
        (hsound i hp hlt) (hsound (n-i) (by omega) (by omega)) _ _ hwitness)
    have hit : splits.any accepts = true := List.any_eq_true.mpr ⟨i, hi, ha⟩
    simp [ConcatDecision.survivesLater, hit]
  | survives conflicts =>
    have hnone : splits.any accepts = false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨i, hi, ha⟩ := List.any_eq_true.mp hit
      have hc := List.all_eq_true.mp h i hi
      change (_ || !accepts i) = true at hc
      simp only [ha, Bool.not_true, Bool.or_false, List.any_eq_true] at hc
      obtain ⟨⟨j,l,r⟩, _, hcross⟩ := hc
      simp only [Bool.and_eq_true] at hcross
      obtain ⟨hp, hlt, hd⟩ := hs i hi
      exact packedMaskConflict_not_root hw hp (by omega) (by omega) true (fun _ => hd)
        hcross.2 ((hspec i hi).mp ha)
    simp [ConcatDecision.survivesLater, hnone]

theorem checkShuffleDecisions_count {width n modulus : ℕ} (hw : 0 < width) (hn : n ≤ 16)
    (buckets : ℕ → Array (List ℕ)) (splits : List ℕ)
    (hs : ∀ i ∈ splits, 0 < i ∧ i < n ∧ (i ∣ n-i ∨ n-i ∣ i))
    (hmem : ∀ i, 0 < i → i < n → ∀ key,
      key ∈ (buckets i)[key % modulus]! ↔ key ∈ (packedJoinTable width i)[i]!)
    (hsound : ∀ i, 0 < i → i < n → ∀ b key : ℕ,
      key ∈ (buckets i)[b]! → key ∈ (packedJoinTable width i)[i]!)
    (encode : ℕ → ℕ) (batch : List (ℕ × ConcatDecision))
    (hkeys : ∀ p ∈ batch, encode p.1 ∈ (packedJoinTable width n)[n]!)
    (h : batch.all (fun p => checkShuffleDecision width n modulus buckets splits
      (encode p.1) p.2) = true) :
    batch.countP (fun p => p.2.survivesLater) =
      (batch.map Prod.fst).countP (fun key =>
        packedShuffleSurvives width n modulus buckets splits (encode key)) := by
  simp only [List.countP_map, Function.comp_def]
  apply List.countP_congr
  intro p hp
  rw [checkShuffleDecision_sound hw hn buckets splits hs hmem hsound _
    p.2 (hkeys p hp) (List.all_eq_true.mp h p hp)]

/-- Verify supplied output keys separately so decision checks can use literal keys. -/
theorem checkShuffleDecisions_of_cached (width n modulus : ℕ)
    (buckets : ℕ → Array (List ℕ)) (splits : List ℕ) (encode : ℕ → ℕ)
    (entries : List ((ℕ × ConcatDecision) × ℕ))
    (hkeys : entries.all (fun p => encode p.1.1 == p.2) = true)
    (hchecks : entries.all (fun p =>
      checkShuffleDecision width n modulus buckets splits p.2 p.1.2) = true) :
    (entries.map Prod.fst).all (fun p =>
      checkShuffleDecision width n modulus buckets splits (encode p.1) p.2) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
  have he : encode entry.1.1 = entry.2 :=
    beq_iff_eq.mp (List.all_eq_true.mp hkeys entry hm)
  rw [he]
  exact List.all_eq_true.mp hchecks entry hm

/-- Use the raw 1-by-8 key for mask conflicts and the canonical key for lookups. -/
def checkFirstShuffleDecision (width modulus : ℕ)
    (buckets : ℕ → Array (List ℕ)) (splits : List ℕ) (child : ℕ) : ConcatDecision → Bool
  | .rejected i leftPos rightPos =>
    checkShuffleDecision width 9 modulus buckets splits (packedJoin width 1 8 0 child)[1]!
      (.rejected i leftPos rightPos)
  | .survives conflicts =>
    splits.all fun i =>
      (conflicts.any fun (j,l,r) => j == i &&
        packedMaskConflict (rootMask i (9-i) width true) (packedFirstShuffleRaw width child) l r) ||
      !(rootAcceptedPackedOn width i (9-i) modulus true (buckets i) (buckets (9-i))
        (unpackWord (9*width) (packedJoin width 1 8 0 child)[1]!))

theorem checkFirstShuffleDecision_implies {width modulus child : ℕ} (hw : 0 < width)
    (buckets : ℕ → Array (List ℕ)) (splits : List ℕ)
    (hmask : ∀ i ∈ splits, (rootMask i (9-i) width true).length = 9*width)
    (hchild : child ∈ (packedJoinTable width 8)[8]!) (cert : ConcatDecision)
    (h : checkFirstShuffleDecision width modulus buckets splits child cert = true) :
    checkShuffleDecision width 9 modulus buckets splits (packedJoin width 1 8 0 child)[1]! cert =
      true := by
  cases cert with
  | rejected i l r => exact h
  | survives conflicts =>
    obtain ⟨right, hr, rfl⟩ := (mem_packedJoinTable hw 8 (by decide) (by decide) child).mp hchild
    let left := List.replicate width 0
    let tail := right.map (· + 1)
    let raw := OMA.S_oeis_a394819.faro left tail
    have hl : left ∈ canonicalFullWords 1 width := singleBlock_canonicalFullWords width
    have ht : tail.length = 8*width := by
      simp only [tail, List.length_map, fullLabelWords_length hw hr.1]
    have hlen : left.length = width := List.length_replicate
    have hdiv : left.length ∣ tail.length ∨ tail.length ∣ left.length := by
      rw [hlen, ht]
      exact Or.inl ⟨8, Nat.mul_comm _ _⟩
    have hperm := faro_perm left tail (hlen ▸ hw) (by rw [ht]; omega) hdiv
    have hrawLen : raw.length = 9*width := by
      have he := hperm.length_eq
      change raw.length = (left ++ tail).length at he
      rw [he, List.length_append, hlen, ht]
      omega
    have hraw (a : ℕ) (ha : a ∈ raw) : a < 16 := by
      rcases List.mem_append.mp (hperm.mem_iff.mp ha) with ha | ha
      · exact (generated_label_lt hw hl.1.1 ha).trans_le (by decide)
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        have := generated_label_lt hw hr.1.1 hb
        omega
    have hcanon : canonical raw ∈ canonicalFullWords 9 width := by
      apply joinPatterns_canonicalFullWords hw hl hr
      simp [raw, tail, joinPatterns]
    have hs : packedFirstShuffleRaw width (packWord right) = packWord raw :=
      packedFirstShuffleRaw_eq hw (fullLabelWords_length hw hr.1)
        (fun _ ha => generated_label_lt hw hr.1.1 ha)
    have hc : (packedJoin width 1 8 0 (packWord right))[1]! = packWord (canonical raw) := by
      rw [packedFirstShuffleKey_eq hw hr]
      exact congrArg packWord (by simpa only [if_true] using
        (canonicalRootOutput_data hw true (fun _ => Or.inl (one_dvd _)) hl hr).2.2.2)
    apply List.all_eq_true.mpr
    intro i hi
    have he := List.all_eq_true.mp h i hi
    simp only [Bool.or_eq_true] at he ⊢
    rcases he with he | hf
    · left
      obtain ⟨⟨j,l,r⟩, hm, hj⟩ := List.any_eq_true.mp he
      simp only [Bool.and_eq_true] at hj
      refine List.any_eq_true.mpr ⟨(j,l,r), hm, ?_⟩
      simp only [Bool.and_eq_true]
      refine ⟨hj.1, ?_⟩
      rw [hc]
      have hmask' := (hmask i hi).trans hrawLen.symm
      exact packedMaskConflict_map _ raw _ hmask' hraw
        (fun _ ha => (generated_label_lt hw hcanon.1.1 ha).trans_le (by decide))
        l r (hs ▸ hj.2)
    · exact Or.inr hf

theorem checkFirstShuffleDecisions_implies {width modulus : ℕ} (hw : 0 < width)
    (buckets : ℕ → Array (List ℕ)) (splits : List ℕ)
    (hmask : ∀ i ∈ splits, (rootMask i (9-i) width true).length = 9*width)
    (batch : List (ℕ × ConcatDecision))
    (hkeys : ∀ p ∈ batch, p.1 ∈ (packedJoinTable width 8)[8]!)
    (h : batch.all (fun p => checkFirstShuffleDecision width modulus buckets splits p.1 p.2) = true) :
    batch.all (fun p => checkShuffleDecision width 9 modulus buckets splits
      (packedJoin width 1 8 0 p.1)[1]! p.2) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  exact checkFirstShuffleDecision_implies hw buckets splits hmask (hkeys p hp) _
    (List.all_eq_true.mp h p hp)

end A394819
