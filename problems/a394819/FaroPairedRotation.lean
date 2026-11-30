import FaroRoot

namespace A394819

open OMA.S_oeis_a394819

private theorem raw_size_of_canonical {n width : ℕ} (hw : 0 < width) {word : List ℕ}
    (h : canonical word ∈ canonicalFullWords n width) :
    word.length = n*width ∧ word.eraseDups.length = n := by
  have hlen : word.length = n*width := by
    simpa only [canonical, List.length_map] using fullLabelWords_length hw h.1
  refine ⟨hlen, Nat.eq_of_mul_eq_mul_right hw ?_⟩
  rw [← canonical_eraseDups_length, ← subword_length hw h.1.1, ← hlen]
  · simp only [canonical, List.length_map]
  · intro a ha
    exact h.1.2 ⟨a, generated_label_lt hw h.1.1 ha⟩

theorem PairedPatterns.blockRaw (w w' a a' : ℕ) :
    PairedPatterns w w' 1
      (canonical (List.replicate w a), canonical (List.replicate w' a')) := by
  have h (width label : ℕ) :
      canonical (List.replicate width label) = List.replicate width 0 := by
    have hm := canonical_map (· + label) (fun _ _ e => Nat.add_right_cancel e)
      (List.replicate width 0)
    simpa only [List.map_replicate, Nat.zero_add, (singleBlock_canonicalFullWords width).2] using hm
  rw [h, h]
  exact .block

theorem PairedPatterns.concatRaw {w w' i j : ℕ} (hw : 0 < w) (hw' : 0 < w')
    {left right left' right' : List ℕ}
    (hl : PairedPatterns w w' i (canonical left, canonical left'))
    (hr : PairedPatterns w w' j (canonical right, canonical right'))
    (hd : left.Disjoint right) (hd' : left'.Disjoint right') :
    PairedPatterns w w' (i+j) (canonical (left ++ right), canonical (left' ++ right')) := by
  have hsize := (raw_size_of_canonical hw (hl.full hw hw').1).2
  have hsize' := (raw_size_of_canonical hw' (hl.full hw hw').2).2
  rw [canonical_append_disjoint _ _ hd, canonical_append_disjoint _ _ hd', hsize, hsize']
  apply PairedPatterns.join hl hr
  by_cases h : i ∣ j ∨ j ∣ i <;> simp [joinPatternPairs, joinPatterns, h]

theorem PairedPatterns.shuffleRaw {w w' i j : ℕ}
    (hw : 0 < w) (hw' : 0 < w') (hi : 0 < i) (hj : 0 < j)
    {left right left' right' : List ℕ}
    (hl : PairedPatterns w w' i (canonical left, canonical left'))
    (hr : PairedPatterns w w' j (canonical right, canonical right'))
    (hd : left.Disjoint right) (hd' : left'.Disjoint right')
    (hdiv : i ∣ j ∨ j ∣ i) :
    PairedPatterns w w' (i+j) (canonical (faro left right), canonical (faro left' right')) := by
  obtain ⟨hlen, hsize⟩ := raw_size_of_canonical hw (hl.full hw hw').1
  obtain ⟨hlen', hsize'⟩ := raw_size_of_canonical hw' (hl.full hw hw').2
  have hrlen := (raw_size_of_canonical hw (hr.full hw hw').1).1
  have hrlen' := (raw_size_of_canonical hw' (hr.full hw hw').2).1
  have hlengthDiv : left.length ∣ right.length ∨ right.length ∣ left.length := by
    rwa [hlen, hrlen, Nat.mul_dvd_mul_iff_right hw, Nat.mul_dvd_mul_iff_right hw]
  have hlengthDiv' : left'.length ∣ right'.length ∨ right'.length ∣ left'.length := by
    rwa [hlen', hrlen', Nat.mul_dvd_mul_iff_right hw', Nat.mul_dvd_mul_iff_right hw']
  rw [canonical_faro_join _ _ hd (by rw [hlen]; positivity)
      (by rw [hrlen]; positivity) hlengthDiv,
    canonical_faro_join _ _ hd' (by rw [hlen']; positivity)
      (by rw [hrlen']; positivity) hlengthDiv', hsize, hsize']
  apply PairedPatterns.join hl hr
  simp [joinPatternPairs, joinPatterns, hdiv]

private theorem marker_disjoint {word : List ℕ} {label : ℕ} (width : ℕ) (h : label ∉ word) :
    (List.replicate width label).Disjoint word := by
  intro a ha hb
  exact h ((List.eq_of_mem_replicate ha) ▸ hb)

private theorem mem_singleton_shuffle {width n short a : ℕ} (hw : 0 < width) (hn : 0 < n)
    {word : List ℕ} (hlen : word.length = n*width)
    (ha : a ∈ faro (List.replicate width short) word) :
    a = short ∨ a ∈ word := by
  have hp := faro_perm (List.replicate width short) word
    (by simpa using hw) (by rw [hlen]; positivity)
    (Or.inl (by simp only [List.length_replicate, hlen]; exact dvd_mul_left _ _))
  rcases List.mem_append.mp (hp.mem_iff.mp ha) with h | h
  · exact Or.inl (List.eq_of_mem_replicate h)
  · exact Or.inr h

/-- The prepend form of the rotation applies the same expression at both widths. -/
theorem PairedPatterns.rotationPrepend {w w' n : ℕ} (hw : 0 < w) (hw' : 0 < w')
    {body body' : List ℕ} (hbody : PairedPatterns w w' n (body, body')) :
    PairedPatterns w w' (n+3)
      (canonical (rotationWord w n (n+1) (n+2) body false),
       canonical (rotationWord w' n (n+1) (n+2) body' false)) := by
  have hbl := (hbody.full hw hw').1
  have hbr := (hbody.full hw hw').2
  have hbounds {width : ℕ} (hp : 0 < width) {word : List ℕ}
      (h : word ∈ canonicalFullWords n width) :
      ∀ a ∈ word, a < n := fun _ ha => generated_label_lt hp h.1.1 ha
  have hbase : PairedPatterns w w' n (canonical body, canonical body') := by
    rwa [hbl.2, hbr.2]
  have stemDisjoint {width : ℕ} {word : List ℕ} (h : ∀ a ∈ word, a < n) :
      word.Disjoint (List.replicate width (n+2)) :=
    (marker_disjoint width (fun hm => by have := h _ hm; omega)).symm
  have hstem := hbase.concatRaw hw hw' (PairedPatterns.blockRaw w w' (n+2) (n+2))
    (stemDisjoint (hbounds hw hbl)) (stemDisjoint (hbounds hw' hbr))
  have shortDisjoint {width : ℕ} {word : List ℕ} (h : ∀ a ∈ word, a < n) :
      (List.replicate width (n+1)).Disjoint (word ++ List.replicate width (n+2)) := by
    apply marker_disjoint
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · have := h _ hm
      omega
    · have := List.eq_of_mem_replicate hm
      omega
  have hshuffle := PairedPatterns.shuffleRaw hw hw' (by decide : 0 < 1) (by omega)
    (PairedPatterns.blockRaw w w' (n+1) (n+1)) hstem
    (shortDisjoint (hbounds hw hbl)) (shortDisjoint (hbounds hw' hbr))
    (Or.inl (one_dvd _))
  have firstDisjoint {width : ℕ} (hp : 0 < width) {word : List ℕ}
      (h : word ∈ canonicalFullWords n width) :
      (List.replicate width n).Disjoint
        (faro (List.replicate width (n+1)) (word ++ List.replicate width (n+2))) := by
    apply marker_disjoint
    intro hm
    have hlen : (word ++ List.replicate width (n+2)).length = (n+1)*width := by
      simp [fullLabelWords_length hp h.1, Nat.succ_mul]
    rcases mem_singleton_shuffle hp (by omega) hlen hm with he | hm
    · omega
    · rcases List.mem_append.mp hm with hm | hm
      · have := hbounds hp h _ hm
        omega
      · have := List.eq_of_mem_replicate hm
        omega
  have h := (PairedPatterns.blockRaw w w' n n).concatRaw hw hw' hshuffle
    (firstDisjoint hw hbl) (firstDisjoint hw' hbr)
  simpa only [rotationWord, Bool.false_eq_true, if_false, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    using h

/-- The append form of the rotation applies the same expression at both widths. -/
theorem PairedPatterns.rotationAppend {w w' n : ℕ} (hw : 0 < w) (hw' : 0 < w')
    {body body' : List ℕ} (hbody : PairedPatterns w w' n (body, body')) :
    PairedPatterns w w' (n+3)
      (canonical (rotationWord w n (n+1) (n+2) body true),
       canonical (rotationWord w' n (n+1) (n+2) body' true)) := by
  have hbl := (hbody.full hw hw').1
  have hbr := (hbody.full hw hw').2
  have hbounds {width : ℕ} (hp : 0 < width) {word : List ℕ}
      (h : word ∈ canonicalFullWords n width) :
      ∀ a ∈ word, a < n := fun _ ha => generated_label_lt hp h.1.1 ha
  have hbase : PairedPatterns w w' n (canonical body, canonical body') := by
    rwa [hbl.2, hbr.2]
  have stemDisjoint {width : ℕ} {word : List ℕ} (h : ∀ a ∈ word, a < n) :
      (List.replicate width n).Disjoint word :=
    marker_disjoint width (fun hm => by have := h _ hm; omega)
  have hstem := (PairedPatterns.blockRaw w w' n n).concatRaw hw hw' hbase
    (stemDisjoint (hbounds hw hbl)) (stemDisjoint (hbounds hw' hbr))
  have shortDisjoint {width : ℕ} {word : List ℕ} (h : ∀ a ∈ word, a < n) :
      (List.replicate width n ++ word).Disjoint (List.replicate width (n+1)) := by
    apply List.Disjoint.symm
    apply marker_disjoint
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · have := List.eq_of_mem_replicate hm
      omega
    · have := h _ hm
      omega
  have hshuffle := PairedPatterns.shuffleRaw hw hw' (by omega) (by decide : 0 < 1)
    hstem (PairedPatterns.blockRaw w w' (n+1) (n+1))
    (shortDisjoint (hbounds hw hbl)) (shortDisjoint (hbounds hw' hbr))
    (Or.inr (one_dvd _))
  have lastDisjoint {width : ℕ} (hp : 0 < width) {word : List ℕ}
      (h : word ∈ canonicalFullWords n width) :
      (faro (List.replicate width n ++ word) (List.replicate width (n+1))).Disjoint
        (List.replicate width (n+2)) := by
    apply List.Disjoint.symm
    apply marker_disjoint
    intro hm
    have hlen : (List.replicate width n ++ word).length = (n+1)*width := by
      simp [fullLabelWords_length hp h.1, Nat.succ_mul, Nat.add_comm]
    have hp' := faro_perm (List.replicate width n ++ word) (List.replicate width (n+1))
      (by rw [hlen]; positivity) (by simpa using hp)
      (Or.inr (by simp only [List.length_replicate, hlen]; exact dvd_mul_left _ _))
    rcases List.mem_append.mp (hp'.mem_iff.mp hm) with hl | hr
    · rcases List.mem_append.mp hl with hf | hb
      · have := List.eq_of_mem_replicate hf
        omega
      · have := hbounds hp h _ hb
        omega
    · have := List.eq_of_mem_replicate hr
      omega
  have h := hshuffle.concatRaw hw hw' (PairedPatterns.blockRaw w w' (n+2) (n+2))
    (lastDisjoint hw hbl) (lastDisjoint hw' hbr)
  simpa only [rotationWord, if_true, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

/-- Each six-block parameter yields a width-seven word with two distinct
width-six neighbors in the shared-expression relation. -/
theorem widthSevenRotation_two_neighbors {body : List ℕ} (hbody : body ∈ canonicalFullWords 6 7) :
    ∃ first second : List ℕ, first ≠ second ∧
      PairedPatterns 6 7 9 (first, canonical (rotationWord 7 6 7 8 body false)) ∧
      PairedPatterns 6 7 9 (second, canonical (rotationWord 7 6 7 8 body false)) := by
  obtain ⟨other, hpair⟩ := (pairedPatterns_right (by decide : 0 < 6)
    (by decide : 0 < 7) body).mpr hbody
  have ho := (hpair.full (by decide) (by decide)).1
  have hlen := fullLabelWords_length (by decide) hbody.1
  have hrot : rotationWord 7 6 7 8 body false = rotationWord 7 6 7 8 body true :=
    faro_rotate_constant_blocks 6 6 7 8 (by decide) body hlen
  refine ⟨_, _, widthSixRotation_distinct 6 7 8 ho
    (fullLabelWords_length (by decide) ho.1), hpair.rotationPrepend (by decide) (by decide), ?_⟩
  rw [hrot]
  exact hpair.rotationAppend (by decide) (by decide)

theorem widthSeven_twoNeighbor_lowerBound :
    (canonicalFullWords 6 7).encard ≤
      {word | ∃ first second : List ℕ, first ≠ second ∧
        PairedPatterns 6 7 9 (first, word) ∧ PairedPatterns 6 7 9 (second, word)}.encard := by
  let build (body : List ℕ) := canonical (rotationWord 7 6 7 8 body false)
  have hinj : Set.InjOn build (canonicalFullWords 6 7) :=
    rotation_injOn_canonicalFullWords (by decide) 6 7 8
  rw [← hinj.encard_image]
  apply Set.encard_mono
  rintro _ ⟨body, hb, rfl⟩
  exact widthSevenRotation_two_neighbors hb

/-- Each five-block parameter supplies the eight-block split at width six. -/
theorem widthSixEightBlockRotation_two_neighbors {body : List ℕ}
    (hbody : body ∈ canonicalFullWords 5 6) :
    ∃ first second : List ℕ, first ≠ second ∧
      PairedPatterns 6 7 8 (canonical (rotationWord 6 5 6 7 body false), first) ∧
      PairedPatterns 6 7 8 (canonical (rotationWord 6 5 6 7 body false), second) := by
  obtain ⟨other, hpair⟩ := (pairedPatterns_left (by decide : 0 < 6)
    (by decide : 0 < 7) body).mpr hbody
  have ho := (hpair.full (by decide) (by decide)).2
  have hlen := fullLabelWords_length (by decide) hbody.1
  have hoLen := fullLabelWords_length (by decide) ho.1
  have hrot : rotationWord 6 5 6 7 body false = rotationWord 6 5 6 7 body true :=
    faro_rotate_constant_blocks 5 5 6 7 (by decide) body hlen
  refine ⟨_, _, widthSevenEightBlockRotation_distinct 5 6 7 (by decide) hoLen hoLen,
    hpair.rotationPrepend (by decide) (by decide), ?_⟩
  rw [hrot]
  exact hpair.rotationAppend (by decide) (by decide)

theorem widthSixEightBlock_twoNeighbor_lowerBound :
    (canonicalFullWords 5 6).encard ≤
      {word | ∃ first second : List ℕ, first ≠ second ∧
        PairedPatterns 6 7 8 (word, first) ∧ PairedPatterns 6 7 8 (word, second)}.encard := by
  let build (body : List ℕ) := canonical (rotationWord 6 5 6 7 body false)
  have hinj : Set.InjOn build (canonicalFullWords 5 6) :=
    rotation_injOn_canonicalFullWords (by decide) 5 6 7
  rw [← hinj.encard_image]
  apply Set.encard_mono
  rintro _ ⟨body, hb, rfl⟩
  exact widthSixEightBlockRotation_two_neighbors hb

end A394819
