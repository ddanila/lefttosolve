import FaroCutGeneration
import FaroRootPrune
import FaroRootCheckpoint
import FaroSmallCounts

namespace A394819

/-- A generated split of a concatenation's right child gives a later root. -/
theorem concatRoot_mem_of_right_split {width i j k : ℕ} (hw : 0 < width)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) {left right : List ℕ}
    (hl : left ∈ canonicalFullWords i width)
    (hr : right ∈ rootWords width j k false) :
    canonicalRootOutput i false left right ∈ rootWords width (i+j) k false := by
  obtain ⟨middle, hm, last, ht, rfl⟩ := (mem_rootWords hw hj hk false right).mp hr
  have hprefix : canonicalRootOutput i false left middle ∈ canonicalFullWords (i+j) width := by
    apply joinPatterns_canonicalFullWords hw hl hm
    unfold joinPatterns canonicalRootOutput
    split <;> simp
  refine (mem_rootWords hw (by omega) hk false _).mpr
    ⟨_, hprefix, last, ht, ?_⟩
  simp [canonicalRootOutput, List.map_append, List.map_map, Function.comp_def,
    List.append_assoc, Nat.add_assoc, Nat.add_comm i j]

/-- A separating cut in a small right child certifies a later concatenation root. -/
theorem concatRoot_mem_of_small_right_cut {width i n cut : ℕ}
    (hw : width = 6 ∨ width = 7) (hi : 0 < i) (hn : n ≤ width)
    (hc : 0 < cut) (hcn : cut < n) {left right : List ℕ}
    (hl : left ∈ canonicalFullWords i width) (hr : right ∈ canonicalFullWords n width)
    (hd : (right.take (cut*width)).Disjoint (right.drop (cut*width))) :
    canonicalRootOutput i false left right ∈ rootWords width (i+cut) (n-cut) false := by
  have hwp : 0 < width := by omega
  obtain ⟨hp, hq⟩ := canonicalFullWords_small_cut hw hn hc hcn hr hd
  let pre := right.take (cut*width)
  let suffix := right.drop (cut*width)
  have hsize : pre.eraseDups.length = cut := by
    rw [← canonical_eraseDups_length]
    apply Nat.eq_of_mul_eq_mul_right hwp
    rw [← subword_length hwp hp.1.1
      (fun a ha => hp.1.2 ⟨a, generated_label_lt hwp hp.1.1 ha⟩)]
    exact fullLabelWords_length hwp hp.1
  have he : right = canonicalRootOutput cut false (canonical pre) (canonical suffix) := calc
    right = canonical right := hr.2.symm
    _ = canonical (pre ++ suffix) := congrArg canonical (List.take_append_drop _ _).symm
    _ = _ := by rw [canonical_append_disjoint _ _ hd, hsize]; rfl
  apply concatRoot_mem_of_right_split hwp hi hc (by omega) hl
  exact (mem_rootWords hwp hc (by omega) false _).mpr
    ⟨canonical pre, hp, canonical suffix, hq, he⟩

theorem right_cut_disjoint_of_concatRoot_mem {width i n cut : ℕ}
    (hw : 0 < width) (hi : 0 < i) (hcn : cut < n) {left right : List ℕ}
    (hl : left ∈ canonicalFullWords i width) (hr : right ∈ canonicalFullWords n width)
    (hm : canonicalRootOutput i false left right ∈ rootWords width (i+cut) (n-cut) false) :
    (right.take (cut*width)).Disjoint (right.drop (cut*width)) := by
  let word := canonicalRootOutput i false left right
  obtain ⟨first, hf, last, ht, he⟩ := (mem_rootWords hw (by omega) (by omega) false word).mp hm
  obtain ⟨hlen, _, hdisjoint, _⟩ :=
    canonicalRootOutput_data hw false (by simp) hf ht
  have hsep : (word.take ((i+cut)*width)).Disjoint (word.drop ((i+cut)*width)) := by
    rw [he, ← hlen]
    simpa [canonicalRootOutput, List.take_append_length, List.drop_append_length] using hdisjoint
  let shifted := fun a : ℕ => a+i
  let start := left ++ (right.take (cut*width)).map shifted
  let tail := (right.drop (cut*width)).map shifted
  have hstart : start.length = (i+cut)*width := by
    have htake : cut*width ≤ right.length :=
      (Nat.mul_le_mul_right width hcn.le).trans_eq (fullLabelWords_length hw hr.1).symm
    simp [start, fullLabelWords_length hw hl.1, Nat.add_mul, htake]
  have hword : word = start ++ tail := by
    simp [word, start, tail, shifted, canonicalRootOutput, List.append_assoc]
  rw [hword, ← hstart, List.take_append_length, List.drop_append_length] at hsep
  intro a h₁ h₂
  exact hsep (List.mem_append_right _ (List.mem_map_of_mem h₁)) (List.mem_map_of_mem h₂)

theorem concatRoot_mem_iff_small_right_cut {width i n cut : ℕ}
    (hw : width = 6 ∨ width = 7) (hi : 0 < i) (hn : n ≤ width)
    (hc : 0 < cut) (hcn : cut < n) {left right : List ℕ}
    (hl : left ∈ canonicalFullWords i width) (hr : right ∈ canonicalFullWords n width) :
    canonicalRootOutput i false left right ∈ rootWords width (i+cut) (n-cut) false ↔
      (right.take (cut*width)).Disjoint (right.drop (cut*width)) :=
  ⟨right_cut_disjoint_of_concatRoot_mem (by omega) hi hcn hl hr,
    concatRoot_mem_of_small_right_cut hw hi hn hc hcn hl hr⟩

def separatesAt (position : ℕ) (word : List ℕ) : Bool :=
  let suffix := word.drop position
  !(word.take position).any suffix.contains

theorem separatesAt_spec (position : ℕ) (word : List ℕ) :
    separatesAt position word = true ↔ (word.take position).Disjoint (word.drop position) := by
  simp only [separatesAt, Bool.not_eq_true', ← Bool.not_eq_true, List.any_eq_true,
    List.contains_iff_mem, List.disjoint_left]
  aesop

/-- Count the candidates in one rectangle of child rows that survive all later roots. -/
def rootContributionOn (width : ℕ) (row : ℕ → List (List ℕ)) (root : RootChoice)
    (later : List RootChoice) (lefts rights : List (List ℕ)) : ℕ :=
  (lefts.map fun left => rights.countP fun right =>
    !(later.any fun other =>
      rootAcceptedFrom width root.left other.left other.right root.shuffle other.shuffle
        (row other.left) (row other.right) left right)).sum

theorem rootContributionOn_later_perm (width : ℕ) (row : ℕ → List (List ℕ))
    (root : RootChoice) {later later' : List RootChoice} (hp : later.Perm later')
    (lefts rights : List (List ℕ)) :
    rootContributionOn width row root later lefts rights =
      rootContributionOn width row root later' lefts rights := by
  unfold rootContributionOn
  congr 1
  apply List.map_congr_left
  intro left _
  apply List.countP_congr
  intro right _
  refine Bool.eq_iff_iff.mp (congrArg Bool.not (Bool.eq_iff_iff.mpr ?_))
  simp only [List.any_eq_true, hp.mem_iff]

private theorem smallSuffix_laterConcat_acceptance {width i n : ℕ}
    (hw : width = 6 ∨ width = 7) (hi : 0 < i) (hn : n ≤ width)
    (row : ℕ → List (List ℕ)) (hrow : ∀ j, (row j).Perm (patternTable width j)[j]!)
    {left right : List ℕ} (hl : left ∈ canonicalFullWords i width)
    (hr : right ∈ canonicalFullWords n width) :
    (((List.range (n-1)).map fun j => (⟨i+(j+1),n-(j+1),false⟩ : RootChoice)).any
      fun other => rootAcceptedFrom width i other.left other.right false other.shuffle
        (row other.left) (row other.right) left right) =
      (List.range (n-1)).any (fun j => separatesAt ((j+1)*width) right) := by
  have hwp : 0 < width := by omega
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_map, Function.comp_def, List.any_eq_true]
  apply exists_congr
  intro j
  apply and_congr_right
  intro hj
  have hjn := List.mem_range.mp hj
  have hj' : j+1 < n := by omega
  have hfirst : 0 < i+(j+1) := by omega
  have hlast : 0 < n-(j+1) := by omega
  have hmem (k : ℕ) (hk : 0 < k) (word : List ℕ) :=
    (hrow k).mem_iff.trans (mem_patternTable hwp k hk word)
  rw [rootAcceptedFrom_eq hwp hfirst hlast false false (hmem _ hfirst) (hmem _ hlast),
    rootAcceptedOn_congr width _ _ false (hrow _) (hrow _)]
  exact (RootChoice.accepts_iff hwp
    (root := ⟨i+(j+1),n-(j+1),false⟩) ⟨hfirst, hlast, by simp⟩ _).trans
    ((concatRoot_mem_iff_small_right_cut hw hi hn (by omega) hj' hl hr).trans
      (separatesAt_spec _ _).symm)

/-- Filter away later concatenations before testing the remaining competitors. -/
theorem concatRoot_contribution_eq_suffix_filter {width i n : ℕ}
    (hw : width = 6 ∨ width = 7) (hi : 0 < i) (hn : n ≤ width)
    (row : ℕ → List (List ℕ)) (hrow : ∀ j, (row j).Perm (patternTable width j)[j]!)
    (extra : List RootChoice) (lefts rights : List (List ℕ))
    (hl : ∀ word ∈ lefts, word ∈ canonicalFullWords i width)
    (hr : ∀ word ∈ rights, word ∈ canonicalFullWords n width) :
    rootContributionOn width row ⟨i,n,false⟩
      (extra ++ (List.range (n-1)).map (fun j => ⟨i+(j+1),n-(j+1),false⟩)) lefts rights =
      rootContributionOn width row ⟨i,n,false⟩ extra lefts
        (rights.filter (fun right =>
          !(List.range (n-1)).any (fun j => separatesAt ((j+1)*width) right))) := by
  simp only [rootContributionOn, List.any_append, List.countP_filter]
  congr 1
  apply List.map_congr_left
  intro left hleft
  apply List.countP_congr
  intro right hright
  have he := smallSuffix_laterConcat_acceptance hw hi hn row hrow (hl _ hleft) (hr _ hright)
  simp only [he, Bool.not_or]

/-- After an initial concatenation, count each small suffix by its separating cuts. -/
theorem concatRoot_contribution_eq_suffix_scan {width i n : ℕ}
    (hw : width = 6 ∨ width = 7) (hi : 0 < i) (hn : n ≤ width)
    (row : ℕ → List (List ℕ)) (hrow : ∀ j, (row j).Perm (patternTable width j)[j]!)
    (lefts rights : List (List ℕ))
    (hl : ∀ word ∈ lefts, word ∈ canonicalFullWords i width)
    (hr : ∀ word ∈ rights, word ∈ canonicalFullWords n width) :
    rootContributionOn width row ⟨i,n,false⟩
      ((List.range (n-1)).map fun j => ⟨i+(j+1),n-(j+1),false⟩) lefts rights =
      lefts.length * rights.countP (fun right =>
        !(List.range (n-1)).any (fun j => separatesAt ((j+1)*width) right)) := by
  have h := concatRoot_contribution_eq_suffix_filter hw hi hn row hrow [] lefts rights hl hr
  rw [List.nil_append] at h
  rw [h]
  simp [rootContributionOn, List.countP_eq_length_filter]

/-- Count a child rectangle using packed buckets for each later root's children. -/
def rootContributionPacked (width modulus : ℕ) (buckets : ℕ → Array (List ℕ))
    (root : RootChoice) (later : List RootChoice) (lefts rights : List (List ℕ)) : ℕ :=
  (lefts.map fun left => rights.countP fun right =>
    !(later.any fun other =>
      rootAcceptedFromUsing width root.left other.left other.right root.shuffle other.shuffle
        (rootAcceptedPackedOn width other.left other.right modulus other.shuffle
          (buckets other.left) (buckets other.right)) left right)).sum

theorem rootContributionPacked_eq {width modulus bound : ℕ} (hw : 0 < width) (hb : bound ≤ 16)
    (row : ℕ → List (List ℕ)) (buckets : ℕ → Array (List ℕ))
    (hrow : ∀ n, (row n).Perm (patternTable width n)[n]!)
    (hkeys : ∀ n, 0 < n → n ≤ bound → ∀ key,
      key ∈ (buckets n)[key % modulus]! ↔ key ∈ (packedJoinTable width n)[n]!)
    (root : RootChoice) (later : List RootChoice)
    (hlegal : ∀ other ∈ later, other.legal ∧ other.left ≤ bound ∧ other.right ≤ bound)
    (lefts rights : List (List ℕ)) :
    rootContributionPacked width modulus buckets root later lefts rights =
      rootContributionOn width row root later lefts rights := by
  unfold rootContributionPacked rootContributionOn
  congr 1
  apply List.map_congr_left
  intro left _
  apply List.countP_congr
  intro right _
  refine Bool.eq_iff_iff.mp (congrArg Bool.not (Bool.eq_iff_iff.mpr ?_))
  simp only [List.any_eq_true]
  apply exists_congr
  intro other
  apply and_congr_right
  intro hm
  obtain ⟨⟨hl, hr, _⟩, hlb, hrb⟩ := hlegal other hm
  have hlookup : rootAcceptedPackedOn width other.left other.right modulus other.shuffle
      (buckets other.left) (buckets other.right) =
      rootAcceptedOn width other.left other.right other.shuffle (row other.left) (row other.right) := by
    funext word
    rw [rootAcceptedPackedOn_eq hw hl hr (hlb.trans hb) (hrb.trans hb) _ _ _
      (hkeys _ hl hlb) (hkeys _ hr hrb), rootAccepted,
      rootAcceptedOn_congr width other.left other.right other.shuffle (hrow _) (hrow _)]
  rw [rootAcceptedFrom, hlookup]

theorem rootContributionOn_eq_countP {width : ℕ} (hw : 0 < width)
    (row : ℕ → List (List ℕ)) (root : RootChoice) (later : List RootChoice)
    (hlegal : ∀ other ∈ later, other.legal)
    (hrow : ∀ n, (row n).Perm (patternTable width n)[n]!) :
    rootContributionOn width row root later (row root.left) (row root.right) =
      (root.words width).countP (fun word => !(later.any fun other => other.accepts width word)) := by
  simp only [rootContributionOn, RootChoice.words, rootWords, List.countP_map, List.product,
    List.countP_flatMap, Function.comp_def]
  rw [((hrow root.left).map _).sum_eq]
  congr 1
  apply List.map_congr_left
  intro left _
  rw [(hrow root.right).countP_eq]
  apply List.countP_congr
  intro right _
  have he (other : RootChoice) (hm : other ∈ later) :
      rootAcceptedFrom width root.left other.left other.right root.shuffle other.shuffle
          (row other.left) (row other.right) left right =
        other.accepts width (canonicalRootOutput root.left root.shuffle left right) := by
    have hp := hlegal other hm
    have hl (word : List ℕ) := (hrow other.left).mem_iff.trans
      (mem_patternTable hw other.left hp.1 word)
    have hr (word : List ℕ) := (hrow other.right).mem_iff.trans
      (mem_patternTable hw other.right hp.2.1 word)
    rw [rootAcceptedFrom_eq hw hp.1 hp.2.1 root.shuffle other.shuffle hl hr]
    exact rootAcceptedOn_congr width other.left other.right other.shuffle
      (hrow other.left) (hrow other.right) _
  have hany : (later.any fun other =>
      rootAcceptedFrom width root.left other.left other.right root.shuffle other.shuffle
        (row other.left) (row other.right) left right) =
      (later.any fun other =>
        other.accepts width (canonicalRootOutput root.left root.shuffle left right)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    exact exists_congr fun other => and_congr_right fun hm => by rw [he other hm]
  simp only [hany]

theorem rootContributionOn_perm {width : ℕ} (hw : 0 < width)
    (first second : ℕ → List (List ℕ)) (root : RootChoice) (later : List RootChoice)
    (hlegal : ∀ other ∈ later, other.legal)
    (hfirst : ∀ n, (first n).Perm (patternTable width n)[n]!)
    (hsecond : ∀ n, (second n).Perm (patternTable width n)[n]!) :
    rootContributionOn width first root later (first root.left) (first root.right) =
      rootContributionOn width second root later (second root.left) (second root.right) :=
  (rootContributionOn_eq_countP hw first root later hlegal hfirst).trans
    (rootContributionOn_eq_countP hw second root later hlegal hsecond).symm

theorem splitOne_contribution_eq_packedSurvivors {width modulus : ℕ} (hw : 0 < width)
    (row : ℕ → List (List ℕ)) (hrow : ∀ n, (row n).Perm (patternTable width n)[n]!)
    (buckets : ℕ → Array (List ℕ))
    (hmem : ∀ i, 0 < i → i ≤ 8 → ∀ key,
      key ∈ (buckets i)[key % modulus]! ↔ key ∈ (packedJoinTable width i)[i]!)
    (splits : List ℕ) (hs : ∀ i ∈ splits, 0 < i ∧ i < 9)
    (keys : List ℕ) (hkeys : ∀ key ∈ keys, key ∈ (packedJoinTable width 8)[8]!)
    (hleft : row 1 = [List.replicate width 0])
    (hright : row 8 = keys.map (unpackWord (8*width))) :
    rootContributionOn width row ⟨1,8,false⟩
      (splits.map fun i => ⟨i,9-i,false⟩) (row 1) (row 8) =
      keys.countP (fun key =>
        packedConcatSurvives width 9 modulus buckets splits (packedConcatKey width 1 8 0 key)) := by
  unfold rootContributionOn
  rw [hleft, hright]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    List.countP_map, Function.comp_def, List.any_map]
  apply List.countP_congr
  intro key hk
  obtain ⟨right, hr, rfl⟩ := (mem_packedJoinTable hw 8 (by decide) (by decide) key).mp (hkeys key hk)
  have hdecode : unpackWord (8*width) (packWord right) = right := by
    rw [← fullLabelWords_length hw hr.1]
    exact unpack_pack (fun _ ha => (generated_label_lt hw hr.1.1 ha).trans_le (by decide))
  let left := List.replicate width 0
  have hl : left ∈ canonicalFullWords 1 width := singleBlock_canonicalFullWords width
  have hword : canonicalRootOutput 1 false left right ∈ canonicalFullWords 9 width := by
    apply joinPatterns_canonicalFullWords hw hl hr
    unfold joinPatterns canonicalRootOutput
    split <;> simp
  have hpack : packedConcatKey width 1 8 0 (packWord right) =
      packWord (canonicalRootOutput 1 false left right) := by
    have he := packedConcatKey_eq width 1 8 left right
      (fullLabelWords_length hw hl.1) (fullLabelWords_length hw hr.1)
    simpa only [left, packWord_replicate_zero, canonicalRootOutput, Bool.false_eq_true,
      if_false] using he
  rw [hdecode, hpack]
  unfold packedConcatSurvives
  refine Bool.eq_iff_iff.mp (congrArg Bool.not (Bool.eq_iff_iff.mpr ?_))
  simp only [List.any_eq_true]
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  obtain ⟨hp, hn⟩ := hs i hi
  have hj : 0 < 9-i := by omega
  have hm (n : ℕ) (hn : 0 < n) (word : List ℕ) :=
    (hrow n).mem_iff.trans (mem_patternTable hw n hn word)
  rw [rootAcceptedFrom_eq hw hp hj false false (hm i hp) (hm _ hj),
    rootAcceptedOn_congr width i (9-i) false (hrow _) (hrow _)]
  have hall : i + (9-i) = 9 := by omega
  rw [packedConcatAccepted_eq_rootAccepted hw hp hj (by omega) _ _
    (hmem i hp (by omega)) (hmem (9-i) hj (by omega)) (hall.symm ▸ hword)]
  rfl

theorem splitOne_shuffle_contribution_eq_packedSurvivors {width modulus : ℕ} (hw : 0 < width)
    (row : ℕ → List (List ℕ)) (hrow : ∀ n, (row n).Perm (patternTable width n)[n]!)
    (buckets : ℕ → Array (List ℕ))
    (hmem : ∀ i, 0 < i → i ≤ 8 → ∀ key,
      key ∈ (buckets i)[key % modulus]! ↔ key ∈ (packedJoinTable width i)[i]!)
    (splits : List ℕ) (hs : ∀ i ∈ splits, 0 < i ∧ i < 9)
    (keys : List ℕ) (hkeys : ∀ key ∈ keys, key ∈ (packedJoinTable width 8)[8]!)
    (hleft : row 1 = [List.replicate width 0])
    (hright : row 8 = keys.map (unpackWord (8*width))) :
    rootContributionOn width row ⟨1,8,true⟩
      (splits.map fun i => ⟨i,9-i,true⟩) (row 1) (row 8) =
      keys.countP (fun key =>
        packedShuffleSurvives width 9 modulus buckets splits (packedJoin width 1 8 0 key)[1]!) := by
  unfold rootContributionOn
  rw [hleft, hright]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    List.countP_map, Function.comp_def, List.any_map]
  apply List.countP_congr
  intro key hk
  obtain ⟨right, hr, rfl⟩ := (mem_packedJoinTable hw 8 (by decide) (by decide) key).mp (hkeys key hk)
  have hdecode : unpackWord (8*width) (packWord right) = right := by
    rw [← fullLabelWords_length hw hr.1]
    exact unpack_pack (fun _ ha => (generated_label_lt hw hr.1.1 ha).trans_le (by decide))
  let left := List.replicate width 0
  have hl : left ∈ canonicalFullWords 1 width := singleBlock_canonicalFullWords width
  have hword : canonicalRootOutput 1 true left right ∈ canonicalFullWords 9 width := by
    apply joinPatterns_canonicalFullWords hw hl hr
    have he := (canonicalRootOutput_data hw true (fun _ => Or.inl (one_dvd _)) hl hr).2.2.2
    simp [joinPatterns, he]
  have hpack := packedFirstShuffleKey_eq hw hr
  have hout : unpackWord (9*width) (packWord (canonicalRootOutput 1 true left right)) =
      canonicalRootOutput 1 true left right := by
    rw [← fullLabelWords_length hw hword.1]
    exact unpack_pack (fun _ ha => (generated_label_lt hw hword.1.1 ha).trans_le (by decide))
  rw [hdecode, hpack]
  unfold packedShuffleSurvives
  dsimp only
  rw [hout]
  refine Bool.eq_iff_iff.mp (congrArg Bool.not (Bool.eq_iff_iff.mpr ?_))
  simp only [List.any_eq_true]
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  obtain ⟨hp, hn⟩ := hs i hi
  have hj : 0 < 9-i := by omega
  have hm (n : ℕ) (hn : 0 < n) (word : List ℕ) :=
    (hrow n).mem_iff.trans (mem_patternTable hw n hn word)
  rw [rootAcceptedFrom_eq hw hp hj true true (hm i hp) (hm _ hj),
    rootAcceptedOn_congr width i (9-i) true (hrow _) (hrow _),
    rootAcceptedPackedOn_eq hw hp hj (by omega) (by omega) _ _ _
      (hmem i hp (by omega)) (hmem (9-i) hj (by omega))]
  rfl

/-- Each child rectangle can be partitioned into any list of smaller rectangles. -/
theorem rootContributionOn_flatten (width : ℕ) (row : ℕ → List (List ℕ))
    (root : RootChoice) (later : List RootChoice) (lefts rights : List (List (List ℕ))) :
    rootContributionOn width row root later lefts.flatten rights.flatten =
      (lefts.map fun lb =>
        (rights.map fun rb => rootContributionOn width row root later lb rb).sum).sum := by
  have happend (lb rb rc : List (List ℕ)) :
      rootContributionOn width row root later lb (rb ++ rc) =
        rootContributionOn width row root later lb rb +
          rootContributionOn width row root later lb rc := by
    induction lb with
    | nil => rfl
    | cons left tail ih =>
      simp only [rootContributionOn, List.map_cons, List.sum_cons, List.countP_append] at ih ⊢
      rw [ih]
      ac_rfl
  have hright (lb : List (List ℕ)) :
      rootContributionOn width row root later lb rights.flatten =
        (rights.map fun rb => rootContributionOn width row root later lb rb).sum := by
    induction rights with
    | nil => simp [rootContributionOn]
    | cons rb rest ih =>
      simp only [List.flatten_cons, List.map_cons, List.sum_cons, happend, ih]
  calc
    _ = (lefts.map fun lb => rootContributionOn width row root later lb rights.flatten).sum := by
      simp only [rootContributionOn, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]
    _ = _ := by simp only [hright]

/-- Independently checked packed rectangles add up to the full decoded contribution. -/
theorem rootContributionOn_eq_packedBatches {width modulus bound : ℕ} (hw : 0 < width)
    (hb : bound ≤ 16) (row : ℕ → List (List ℕ)) (buckets : ℕ → Array (List ℕ))
    (hrow : ∀ n, (row n).Perm (patternTable width n)[n]!)
    (hkeys : ∀ n, 0 < n → n ≤ bound → ∀ key,
      key ∈ (buckets n)[key % modulus]! ↔ key ∈ (packedJoinTable width n)[n]!)
    (root : RootChoice) (later : List RootChoice)
    (hlegal : ∀ other ∈ later, other.legal ∧ other.left ≤ bound ∧ other.right ≤ bound)
    (lefts rights : List (List (List ℕ)))
    (hl : lefts.flatten = row root.left) (hr : rights.flatten = row root.right) :
    rootContributionOn width row root later (row root.left) (row root.right) =
      (lefts.map fun lb =>
        (rights.map fun rb => rootContributionPacked width modulus buckets root later lb rb).sum).sum := by
  rw [← hl, ← hr, rootContributionOn_flatten]
  simp only [rootContributionPacked_eq hw hb row buckets hrow hkeys root later hlegal]

/-- Compute each pruned contribution using previously certified child rows. -/
def rootCountsOn (width : ℕ) (row : ℕ → List (List ℕ)) : List RootChoice → List ℕ
  | [] => []
  | root :: rest =>
    rootContributionOn width row root (rest.filter (rootPairCompatible width root))
      (row root.left) (row root.right) :: rootCountsOn width row rest

theorem rootContributionOn_no_later (width : ℕ) (row : ℕ → List (List ℕ))
    (root : RootChoice) (lefts rights : List (List ℕ)) :
    rootContributionOn width row root [] lefts rights = lefts.length * rights.length := by
  simp only [rootContributionOn, List.any_nil, Bool.not_false, List.countP_true]
  change (lefts.map (Function.const _ rights.length)).sum = _
  rw [List.map_const, List.sum_replicate]
  rfl

theorem rootCountsOn_drop (width : ℕ) (row : ℕ → List (List ℕ))
    (roots : List RootChoice) (n : ℕ) :
    (rootCountsOn width row roots).drop n = rootCountsOn width row (roots.drop n) := by
  induction n generalizing roots with
  | zero => rfl
  | succ n ih =>
    cases roots with
    | nil => simp [rootCountsOn]
    | cons root rest => exact ih rest

/-- Assemble a prefix of the count list from independently checked roots. -/
theorem rootCountsOn_prefix_of_checked (width : ℕ) (row : ℕ → List (List ℕ))
    (roots : List RootChoice) (values : List ℕ)
    (hcheck : ∀ i < values.length, ∃ root rest, roots.drop i = root :: rest ∧
      rootContributionOn width row root (rest.filter (rootPairCompatible width root))
        (row root.left) (row root.right) = values[i]!) :
    (rootCountsOn width row roots).take values.length = values := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take]
  split
  · rename_i hi
    obtain ⟨root, rest, hdrop, hvalue⟩ := hcheck i hi
    rw [← List.head?_drop, rootCountsOn_drop, hdrop]
    simp only [rootCountsOn, List.head?_cons, hvalue, getElem!_pos values i hi,
      List.getElem?_eq_getElem hi]
  · rename_i hi
    exact (List.getElem?_eq_none (Nat.le_of_not_lt hi)).symm

section

local instance : DecidableEq RootChoice := fun ⟨i,j,s⟩ ⟨a,b,t⟩ =>
  if h : i = a ∧ j = b ∧ s = t then isTrue (by obtain ⟨rfl, rfl, rfl⟩ := h; rfl)
  else isFalse (by intro he; cases he; simp at h)

theorem nineBlock_splitOneConcat_later {width : ℕ} (hw : width = 6 ∨ width = 7) :
    ((rootsFor 9).drop 1).filter (rootPairCompatible width ⟨1,8,false⟩) =
      (List.range 7).map (fun j => ⟨j+2,7-j,false⟩) := by
  rcases hw with rfl | rfl <;> decide +kernel

/-- At widths six and seven, only later concatenations can reject the 2-by-7 root. -/
theorem nineBlock_splitTwo_later {width : ℕ} (hw : width = 6 ∨ width = 7) :
    ((rootsFor 9).drop 3).filter (rootPairCompatible width ⟨2,7,false⟩) =
      (List.range 6).map (fun j => ⟨2+(j+1),7-(j+1),false⟩) := by
  rcases hw with rfl | rfl <;> decide +kernel

theorem nineBlock_splitSeven_later {width : ℕ} (hw : width = 6 ∨ width = 7) :
    ((rootsFor 9).drop 10).filter (rootPairCompatible width ⟨7,2,false⟩) =
      [⟨8,1,false⟩] := by
  rcases hw with rfl | rfl <;> decide +kernel

theorem nineBlock_middleConcat_later {width i : ℕ} (hw : width = 6 ∨ width = 7)
    (hi : i = 4 ∨ i = 5) :
    ((rootsFor 9).drop (i+2)).filter (rootPairCompatible width ⟨i,9-i,false⟩) =
      (List.range (8-i)).map (fun j => ⟨i+(j+1),9-i-(j+1),false⟩) := by
  rcases hw with rfl | rfl <;> rcases hi with rfl | rfl <;> decide +kernel

end

theorem nineBlock_middleConcat_contribution {width i : ℕ} (hw : width = 6 ∨ width = 7)
    (hi : i = 4 ∨ i = 5) (row : ℕ → List (List ℕ))
    (hrow : ∀ n, (row n).Perm (patternTable width n)[n]!) :
    rootContributionOn width row ⟨i,9-i,false⟩
      (((rootsFor 9).drop (i+2)).filter (rootPairCompatible width ⟨i,9-i,false⟩))
      (row i) (row (9-i)) =
      (row i).length * (row (9-i)).countP (fun suffix =>
        !(List.range (8-i)).any (fun j => separatesAt ((j+1)*width) suffix)) := by
  have hwp : 0 < width := by omega
  have hmem (n : ℕ) (hn : 0 < n) (word : List ℕ) :=
    (hrow n).mem_iff.trans (mem_patternTable hwp n hn word)
  rw [nineBlock_middleConcat_later hw hi]
  have he : 9-i-1 = 8-i := by omega
  simpa only [he] using concatRoot_contribution_eq_suffix_scan (i := i) (n := 9-i)
    hw (by omega) (by omega) row hrow (row i) (row (9-i))
    (fun word hm => (hmem i (by omega) word).mp hm)
    (fun word hm => (hmem (9-i) (by omega) word).mp hm)

theorem nineBlock_splitSeven_contribution {width : ℕ} (hw : width = 6 ∨ width = 7)
    (row : ℕ → List (List ℕ)) (hrow : ∀ n, (row n).Perm (patternTable width n)[n]!) :
    rootContributionOn width row ⟨7,2,false⟩
      (((rootsFor 9).drop 10).filter (rootPairCompatible width ⟨7,2,false⟩))
      (row 7) (row 2) = (row 7).length := by
  have hwp : 0 < width := by omega
  have hmem (n : ℕ) (hn : 0 < n) (word : List ℕ) :=
    (hrow n).mem_iff.trans (mem_patternTable hwp n hn word)
  have hscan := concatRoot_contribution_eq_suffix_scan (i := 7) (n := 2)
    hw (by decide) (by omega) row hrow (row 7) (row 2)
    (fun word hm => (hmem 7 (by decide) word).mp hm)
    (fun word hm => (hmem 2 (by decide) word).mp hm)
  have hc : (row 2).countP (fun right =>
      !(List.range 1).any (fun j => separatesAt ((j+1)*width) right)) = 1 := by
    rw [(hrow 2).countP_eq]
    rcases hw with rfl | rfl <;> decide +kernel
  rw [nineBlock_splitSeven_later hw]
  have he : (List.range (2-1)).map (fun j => (⟨7+(j+1),2-(j+1),false⟩ : RootChoice)) =
      [⟨8,1,false⟩] := rfl
  rw [← he, hscan, hc, Nat.mul_one]

theorem nineBlock_splitTwo_widthSeven (row : ℕ → List (List ℕ))
    (hrow : ∀ n, (row n).Perm (patternTable 7 n)[n]!) :
    rootContributionOn 7 row ⟨2,7,false⟩
      (((rootsFor 9).drop 3).filter (rootPairCompatible 7 ⟨2,7,false⟩)) (row 2) (row 7) =
      2 * (row 7).countP (fun suffix =>
        !(List.range 6).any (fun j => separatesAt ((j+1)*7) suffix)) := by
  have hmem (n : ℕ) (hn : 0 < n) (word : List ℕ) :=
    (hrow n).mem_iff.trans (mem_patternTable (by decide : 0 < 7) n hn word)
  have hleft : (row 2).length = 2 := (hrow 2).length_eq
  rw [nineBlock_splitTwo_later (Or.inr rfl)]
  have hscan := concatRoot_contribution_eq_suffix_scan (width := 7) (i := 2) (n := 7)
    (Or.inr rfl) (by decide) (by decide) row hrow (row 2) (row 7)
    (fun word hm => (hmem 2 (by decide) word).mp hm)
    (fun word hm => (hmem 7 (by decide) word).mp hm)
  exact hscan.trans (congrArg (· * _) hleft)

/-- The last two nine-block roots have no compatible later root. -/
theorem nineBlock_terminalRootCounts {width : ℕ} (hw : width = 6 ∨ width = 7)
    (row : ℕ → List (List ℕ)) (hrow : ∀ n, (row n).Perm (patternTable width n)[n]!) :
    (rootCountsOn width row (rootsFor 9)).drop 10 =
      [patternCount 8 width, patternCount 8 width] := by
  have hroots : (rootsFor 9).drop 10 = [⟨8,1,false⟩, ⟨8,1,true⟩] := rfl
  have hno : rootPairCompatible width ⟨8,1,false⟩ ⟨8,1,true⟩ = false := by
    rcases hw with rfl | rfl <;> decide +kernel
  have hright : (row 1).length = 1 := (hrow 1).length_eq
  have hleft : (row 8).length = patternCount 8 width := (hrow 8).length_eq
  rw [rootCountsOn_drop, hroots]
  simp [rootCountsOn, hno, rootContributionOn_no_later, hright, hleft]

theorem nineBlock_count_eq_firstTen_add_terminal {width : ℕ} (hw : width = 6 ∨ width = 7)
    (row : ℕ → List (List ℕ)) (hrow : ∀ n, (row n).Perm (patternTable width n)[n]!) :
    (rootCountsOn width row (rootsFor 9)).sum =
      ((rootCountsOn width row (rootsFor 9)).take 10).sum + 2 * patternCount 8 width := by
  have hsplit := congrArg List.sum (List.take_append_drop 10 (rootCountsOn width row (rootsFor 9)))
  simp only [List.sum_append, nineBlock_terminalRootCounts hw row hrow, List.sum_cons,
    List.sum_nil, Nat.add_zero] at hsplit
  rw [← hsplit, two_mul]

theorem rootCountsOn_eq {width : ℕ} (hw : 0 < width) (row : ℕ → List (List ℕ))
    (hrow : ∀ n, (row n).Perm (patternTable width n)[n]!)
    (roots : List RootChoice) (hlegal : ∀ root ∈ roots, root.legal) :
    rootCountsOn width row roots = assignedRootCountsPruned width roots := by
  induction roots with
  | nil => rfl
  | cons root rest ih =>
    have hrest (other : RootChoice) (hm : other ∈ rest) := hlegal other (List.mem_cons_of_mem _ hm)
    simp only [rootCountsOn, assignedRootCountsPruned, ih hrest]
    congr 1
    exact rootContributionOn_eq_countP hw row root _ (fun other hm =>
      hrest other (List.mem_filter.mp hm).1) hrow

theorem patternCount_eq_rootCountsOn {width blocks : ℕ} (hw : 0 < width) (hn : 1 < blocks)
    (row : ℕ → List (List ℕ)) (hrow : ∀ n, (row n).Perm (patternTable width n)[n]!) :
    patternCount blocks width = (rootCountsOn width row (rootsFor blocks)).sum := by
  rw [rootCountsOn_eq hw row hrow _ (fun root hm => ((mem_rootsFor blocks root).mp hm).1)]
  exact patternCount_eq_sum_prunedRootCounts hw hn

/-- Use decoded keys for certified rows and the original table outside the checkpoint. -/
def contributionRows (width bound : ℕ) (keys : Array (List ℕ)) (n : ℕ) : List (List ℕ) :=
  if 0 < n ∧ n ≤ bound then (keys[n]!).map (unpackWord (n*width))
  else (patternTable width n)[n]!

theorem contributionRows_perm {width bound : ℕ} (hw : 0 < width) (hb : bound ≤ 16)
    (keys : Array (List ℕ))
    (hnd : ∀ n, 0 < n → n ≤ bound → (keys[n]!).Nodup)
    (hkeys : ∀ n key : ℕ, key ∈ (packedJoinTable width bound)[n]! ↔ key ∈ keys[n]!) (n : ℕ) :
    (contributionRows width bound keys n).Perm (patternTable width n)[n]! := by
  unfold contributionRows
  split
  · rename_i h
    refine checkpoint_decode_perm hw h.1 (h.2.trans hb) _ (hnd n h.1 h.2) ?_
    intro key
    rw [← packedJoinTable_entry width bound n h.2]
    exact (hkeys n key).symm
  · exact List.Perm.refl _

theorem refute_pending_statement_rootCounts
    (six seven : ℕ → List (List ℕ))
    (hsix : ∀ n, (six n).Perm (patternTable 6 n)[n]!)
    (hseven : ∀ n, (seven n).Perm (patternTable 7 n)[n]!)
    (he : (rootCountsOn 6 six (rootsFor 9)).sum = (rootCountsOn 7 seven (rootsFor 9)).sum) :
    ¬ (type_of% @OMA.S_oeis_a394819.main) := by
  apply refute_pending_statement
  rw [packedJoinCount_eq_patternCount (by decide) (by decide) (by decide),
    packedJoinCount_eq_patternCount (by decide) (by decide) (by decide)]
  exact (patternCount_eq_rootCountsOn (by decide) (by decide) six hsix).trans
    (he.trans (patternCount_eq_rootCountsOn (by decide) (by decide) seven hseven).symm)

/-- Once the eight-block difference is certified, only the first ten roots need comparison. -/
theorem refute_pending_statement_rootPrefix
    (six seven : ℕ → List (List ℕ))
    (hsix : ∀ n, (six n).Perm (patternTable 6 n)[n]!)
    (hseven : ∀ n, (seven n).Perm (patternTable 7 n)[n]!)
    (height : patternCount 8 7 = patternCount 8 6 + 86)
    (hprefix : ((rootCountsOn 6 six (rootsFor 9)).take 10).sum =
      ((rootCountsOn 7 seven (rootsFor 9)).take 10).sum + 172) :
    ¬ (type_of% @OMA.S_oeis_a394819.main) := by
  apply refute_pending_statement_rootCounts six seven hsix hseven
  rw [nineBlock_count_eq_firstTen_add_terminal (Or.inl rfl) six hsix,
    nineBlock_count_eq_firstTen_add_terminal (Or.inr rfl) seven hseven]
  omega

/-- Count the rejected candidates using the same root order and pruning as `rootCountsOn`. -/
def rootRejectionsOn (width : ℕ) (row : ℕ → List (List ℕ)) : List RootChoice → List ℕ
  | [] => []
  | root :: rest =>
    ((row root.left).length * (row root.right).length -
      rootContributionOn width row root (rest.filter (rootPairCompatible width root))
        (row root.left) (row root.right)) :: rootRejectionsOn width row rest

theorem rootRejectionsOn_drop (width : ℕ) (row : ℕ → List (List ℕ))
    (roots : List RootChoice) (n : ℕ) :
    (rootRejectionsOn width row roots).drop n = rootRejectionsOn width row (roots.drop n) := by
  induction n generalizing roots with
  | zero => rfl
  | succ n ih =>
    cases roots with
    | nil => simp [rootRejectionsOn]
    | cons root rest => exact ih rest

theorem nineBlock_splitTwo_rejections (width : ℕ) (row : ℕ → List (List ℕ)) :
    ((rootRejectionsOn width row (rootsFor 9)).drop 2).head! =
      (row 2).length * (row 7).length - rootContributionOn width row ⟨2,7,false⟩
        (((rootsFor 9).drop 3).filter (rootPairCompatible width ⟨2,7,false⟩))
        (row 2) (row 7) := by
  rw [rootRejectionsOn_drop]
  rfl

theorem rootContributionOn_le (width : ℕ) (row : ℕ → List (List ℕ))
    (root : RootChoice) (later : List RootChoice) (lefts rights : List (List ℕ)) :
    rootContributionOn width row root later lefts rights ≤ lefts.length * rights.length := by
  unfold rootContributionOn
  calc
    _ ≤ (lefts.map (Function.const _ rights.length)).sum :=
      List.sum_le_sum fun _ _ => List.countP_le_length
    _ = _ := by simp

theorem rootCountsOn_add_rejections (width : ℕ) (row : ℕ → List (List ℕ))
    (roots : List RootChoice) (n : ℕ) :
    ((rootCountsOn width row roots).take n).sum + ((rootRejectionsOn width row roots).take n).sum =
      ((roots.take n).map fun root => (row root.left).length * (row root.right).length).sum := by
  induction n generalizing roots with
  | zero => simp
  | succ n ih =>
    cases roots with
    | nil => simp [rootCountsOn, rootRejectionsOn]
    | cons root rest =>
      simp only [rootCountsOn, rootRejectionsOn, List.take_succ_cons, List.map_cons, List.sum_cons]
      have h := rootContributionOn_le width row root
        (rest.filter (rootPairCompatible width root)) (row root.left) (row root.right)
      have ht := ih rest
      omega

private theorem rootPrefix_arithmetic {s t rs rt cs ct : ℕ} (hs : s + rs = cs)
    (ht : t + rt = ct) (hc : ct = cs + 172) (hr : rt = rs + 344) : s = t + 172 := by
  omega

theorem nineBlock_candidatePrefix_difference (six seven : ℕ → ℕ)
    (hone : six 1 = 1) (hsmall : ∀ n, n ≤ 7 → six n = seven n)
    (height : seven 8 = six 8 + 86) :
    (((rootsFor 9).take 10).map fun root => seven root.left * seven root.right).sum =
    (((rootsFor 9).take 10).map fun root => six root.left * six root.right).sum + 172 := by
  let counts (size : ℕ → ℕ) :=
    [size 1 * size 8, size 1 * size 8, size 2 * size 7, size 3 * size 6, size 3 * size 6,
      size 4 * size 5, size 5 * size 4, size 6 * size 3, size 6 * size 3, size 7 * size 2]
  change (counts seven).sum = (counts six).sum + 172
  simp only [counts, List.sum_cons, List.sum_nil]
  rw [← hsmall 1 (by decide), ← hsmall 2 (by decide), ← hsmall 3 (by decide),
    ← hsmall 4 (by decide), ← hsmall 5 (by decide), ← hsmall 6 (by decide),
    ← hsmall 7 (by decide), hone, height]
  omega

theorem contributionRowLengths_eq_through_seven
    (six seven : ℕ → List (List ℕ))
    (hsix : ∀ n, (six n).Perm (patternTable 6 n)[n]!)
    (hseven : ∀ n, (seven n).Perm (patternTable 7 n)[n]!)
    (hsevenCount : patternCount 7 6 = patternCount 7 7)
    (n : ℕ) (hn : n ≤ 7) : (six n).length = (seven n).length := by
  have hcounts : patternCount n 6 = patternCount n 7 := by
    interval_cases n
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact patternCount_five_six.trans patternCount_five_seven.symm
    · exact patternCount_six_six.trans patternCount_six_seven.symm
    · exact hsevenCount
  exact (hsix n).length_eq.trans (hcounts.trans (hseven n).length_eq.symm)

/-- Recover the first-ten contribution difference from the candidate and rejection differences. -/
theorem refute_pending_statement_rootRejections
    (six seven : ℕ → List (List ℕ))
    (hsix : ∀ n, (six n).Perm (patternTable 6 n)[n]!)
    (hseven : ∀ n, (seven n).Perm (patternTable 7 n)[n]!)
    (height : patternCount 8 7 = patternCount 8 6 + 86)
    (hsmall : ∀ n, n ≤ 7 → (six n).length = (seven n).length)
    (hrejected : ((rootRejectionsOn 7 seven (rootsFor 9)).take 10).sum =
      ((rootRejectionsOn 6 six (rootsFor 9)).take 10).sum + 344) :
    ¬ (type_of% @OMA.S_oeis_a394819.main) := by
  have hlenEight : (seven 8).length = (six 8).length + 86 := calc
    _ = patternCount 8 7 := (hseven 8).length_eq
    _ = patternCount 8 6 + 86 := height
    _ = _ := congrArg (· + 86) (hsix 8).length_eq.symm
  have hcandidates := nineBlock_candidatePrefix_difference (fun n => (six n).length)
    (fun n => (seven n).length) (hsix 1).length_eq hsmall hlenEight
  exact refute_pending_statement_rootPrefix six seven hsix hseven height
    (rootPrefix_arithmetic (rootCountsOn_add_rejections 6 six (rootsFor 9) 10)
      (rootCountsOn_add_rejections 7 seven (rootsFor 9) 10) hcandidates hrejected)

end A394819
