import FaroLargeSlice

namespace A394819

open OMA.S_oeis_a394819

theorem selectByMask_mem {word mask : List ℕ} {marker a : ℕ}
    (h : a ∈ selectByMask word mask marker) : a ∈ word := by
  induction word generalizing mask with
  | nil =>
    simp [selectByMask] at h
  | cons head tail ih =>
    cases mask with
    | nil => simp [selectByMask] at h
    | cons tag rest =>
      by_cases he : tag = marker
      · have hm : a = head ∨ a ∈ selectByMask tail rest marker := by
          simpa [selectByMask, he] using h
        rcases hm with rfl | ht
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih ht)
      · have ht : a ∈ selectByMask tail rest marker := by
          simpa [selectByMask, he] using h
        exact List.mem_cons_of_mem _ (ih ht)

private theorem canonical_selectByMask (word mask : List ℕ) (tag : ℕ) :
    canonical (selectByMask (canonical word) mask tag) =
      canonical (selectByMask word mask tag) := by
  change canonical (selectByMask (word.map word.eraseDups.idxOf) mask tag) = _
  rw [selectByMask_map]
  exact canonical_map_on _ _ (fun _ ha _ hb he =>
    normalization_injective word (selectByMask_mem ha) (selectByMask_mem hb) he)

/-- A valid root mask recovers both canonical child words from its output. -/
theorem canonical_root_select {width i j : ℕ} {left right : List ℕ}
    (hl : left.length = i*width) (hr : right.length = j*width)
    (hlpos : 0 < left.length) (hrpos : 0 < right.length)
    (hd : left.Disjoint right) (shuffle : Bool)
    (hdiv : shuffle = true → left.length ∣ right.length ∨ right.length ∣ left.length) :
    let raw := if shuffle then faro left right else left ++ right
    let mask := rootMask i j width shuffle
    canonical (selectByMask (canonical raw) mask 0) = canonical left ∧
      canonical (selectByMask (canonical raw) mask 1) = canonical right := by
  let raw := if shuffle then faro left right else left ++ right
  let mask := rootMask i j width shuffle
  let tag (a : ℕ) : ℕ := if a ∈ left then 0 else 1
  have rightNotLeft (a : ℕ) (ha : a ∈ right) : a ∉ left :=
    fun hb => hd hb ha
  have hleft : left.map tag = List.replicate (i*width) 0 := by
    rw [← hl]
    exact List.map_eq_replicate_iff.mpr fun a ha => if_pos ha
  have hright : right.map tag = List.replicate (j*width) 1 := by
    rw [← hr]
    exact List.map_eq_replicate_iff.mpr fun a ha => if_neg (rightNotLeft a ha)
  have hmap : raw.map tag = mask := by
    cases shuffle <;> simp [raw, mask, rootMask, List.map_append, map_faro, hleft, hright]
  let keepL (a : ℕ) := tag a == 0
  let keepR (a : ℕ) := tag a == 1
  have hLL : left.filter keepL = left := List.filter_eq_self.mpr fun a ha => by
    simp [keepL, tag, ha]
  have hRL : right.filter keepL = [] := List.filter_eq_nil_iff.mpr fun a ha => by
    simp [keepL, tag, rightNotLeft a ha]
  have hRR : right.filter keepR = right := List.filter_eq_self.mpr fun a ha => by
    simp [keepR, tag, rightNotLeft a ha]
  have hLR : left.filter keepR = [] := List.filter_eq_nil_iff.mpr fun a ha => by
    simp [keepR, tag, ha]
  have hfilters : raw.filter keepL = left ∧ raw.filter keepR = right := by
    cases shuffle
    · change (left ++ right).filter keepL = left ∧ (left ++ right).filter keepR = right
      simp [List.filter_append, hLL, hRL, hRR, hLR]
    · have hf := faro_filter left right hlpos hrpos (hdiv rfl)
      exact ⟨((hf keepL).1 hRL).trans hLL, ((hf keepR).2 hLR).trans hRR⟩
  change canonical (selectByMask (canonical raw) mask 0) = canonical left ∧
    canonical (selectByMask (canonical raw) mask 1) = canonical right
  simp only [canonical_selectByMask, ← hmap, selectByMask_labelMap]
  exact ⟨congrArg canonical hfilters.1, congrArg canonical hfilters.2⟩

def canonicalRootOutput (i : ℕ) (shuffle : Bool) (left right : List ℕ) : List ℕ :=
  let shifted := right.map (· + i)
  if shuffle then canonicalSequential (faroSequential left shifted) else left ++ shifted

/-- The recovered children agree with the inputs used to build the root. -/
theorem canonicalRoot_children {width i j : ℕ} (hw : 0 < width) (hi : 0 < i) (hj : 0 < j)
    (shuffle : Bool) (hd : shuffle = true → i ∣ j ∨ j ∣ i)
    {left right : List ℕ} (hl : left ∈ canonicalFullWords i width)
    (hr : right ∈ canonicalFullWords j width) :
    let word := canonicalRootOutput i shuffle left right
    let mask := rootMask i j width shuffle
    canonical (selectByMask word mask 0) = left ∧
      canonical (selectByMask word mask 1) = right := by
  let shifted := right.map (· + i)
  have hllen := fullLabelWords_length hw hl.1
  have hrlen : shifted.length = j*width := by
    simpa only [shifted, List.length_map] using fullLabelWords_length hw hr.1
  have hdisj : left.Disjoint shifted := by
    intro a ha hb
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hb
    have := generated_label_lt hw hl.1.1 ha
    omega
  let word := canonicalRootOutput i shuffle left right
  have he : word = canonicalRootOutput i shuffle left right := rfl
  have hmem : word ∈ joinPatterns i j left right := by
    rw [he]
    cases shuffle
    · by_cases h : i ∣ j ∨ j ∣ i <;> simp [canonicalRootOutput, joinPatterns, h]
    · have h := hd rfl
      simp [canonicalRootOutput, canonicalSequential_eq, faroSequential_eq, joinPatterns, h]
  have hfull := joinPatterns_canonicalFullWords hw hl hr hmem
  have hraw : word = canonical (if shuffle then faro left shifted else left ++ shifted) := by
    cases shuffle
    · exact hfull.2.symm.trans (congrArg canonical he)
    · simp [word, canonicalRootOutput, canonicalSequential_eq, faroSequential_eq, shifted]
  have hdiv (hs : shuffle = true) : left.length ∣ shifted.length ∨ shifted.length ∣ left.length := by
    rw [hllen, hrlen, Nat.mul_dvd_mul_iff_right hw, Nat.mul_dvd_mul_iff_right hw]
    exact hd hs
  have hrec := canonical_root_select hllen hrlen
    (hllen ▸ Nat.mul_pos hi hw) (hrlen ▸ Nat.mul_pos hj hw) hdisj shuffle hdiv
  dsimp only at hrec
  rw [← hraw] at hrec
  have hright : canonical shifted = right := by
    exact (canonical_map (· + i) (fun _ _ h => Nat.add_right_cancel h) right).trans hr.2
  exact ⟨hrec.1.trans hl.2, hrec.2.trans hright⟩

/-- A proposed root can be verified using just its two extracted words. -/
theorem canonicalRoot_recoverable {width i j : ℕ} (hw : 0 < width) (hi : 0 < i) (hj : 0 < j)
    (shuffle : Bool) (hd : shuffle = true → i ∣ j ∨ j ∣ i) (word : List ℕ) :
    let mask := rootMask i j width shuffle
    let l := canonical (selectByMask word mask 0)
    let r := canonical (selectByMask word mask 1)
    (∃ left ∈ canonicalFullWords i width, ∃ right ∈ canonicalFullWords j width,
      word = canonicalRootOutput i shuffle left right) ↔
      l ∈ canonicalFullWords i width ∧ r ∈ canonicalFullWords j width ∧
        word = canonicalRootOutput i shuffle l r := by
  dsimp only
  constructor
  · rintro ⟨left, hl, right, hr, he⟩
    have hrec := canonicalRoot_children hw hi hj shuffle hd hl hr
    rw [he, hrec.1, hrec.2]
    exact ⟨hl, hr, rfl⟩
  · rintro ⟨hl, hr, he⟩
    exact ⟨_, hl, _, hr, he⟩

/-- Check a root by extracting its two children and reconstructing the word. -/
def rootAcceptedOn (width i j : ℕ) (shuffle : Bool) (lefts rights : List (List ℕ))
    (word : List ℕ) : Bool :=
  let mask := rootMask i j width shuffle
  let left := canonicalSequential (selectByMask word mask 0)
  let right := canonicalSequential (selectByMask word mask 1)
  decide (shuffle = true → i ∣ j ∨ j ∣ i) &&
    (word == canonicalRootOutput i shuffle left right) &&
    lefts.contains left && rights.contains right

def rootAccepted (width i j : ℕ) (shuffle : Bool) (word : List ℕ) : Bool :=
  rootAcceptedOn width i j shuffle (patternTable width i)[i]! (patternTable width j)[j]! word

theorem rootAccepted_spec {width i j : ℕ} (hw : 0 < width) (hi : 0 < i) (hj : 0 < j)
    (shuffle : Bool) (word : List ℕ) :
    rootAccepted width i j shuffle word = true ↔
      (shuffle = true → i ∣ j ∨ j ∣ i) ∧
        ∃ left ∈ canonicalFullWords i width, ∃ right ∈ canonicalFullWords j width,
          word = canonicalRootOutput i shuffle left right := by
  simp only [rootAccepted, rootAcceptedOn, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.contains_iff_mem, canonicalSequential_eq, mem_patternTable hw i hi,
    mem_patternTable hw j hj]
  rw [and_assoc, and_assoc]
  apply and_congr_right
  intro hd
  have h := canonicalRoot_recoverable hw hi hj shuffle hd word
  dsimp only at h
  rw [h]
  exact ⟨fun ⟨he, hl, hr⟩ => ⟨hl, hr, he⟩, fun ⟨hl, hr, he⟩ => ⟨he, hl, hr⟩⟩

end A394819
