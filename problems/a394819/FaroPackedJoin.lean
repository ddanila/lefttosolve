import FaroFast

namespace A394819

open OMA.S_oeis_a394819

private def packedOnes : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + 16 * packedOnes n

theorem packWord_append (left right : List ℕ) :
    packWord (left ++ right) = packWord left + 16^left.length * packWord right := by
  induction left with
  | nil => simp [packWord]
  | cons label tail ih =>
    simp only [List.cons_append, packWord, List.length_cons, ih, pow_succ]
    ring

private theorem packWord_shift (word : List ℕ) (offset : ℕ) :
    packWord (word.map (· + offset)) = packWord word + offset * packedOnes word.length := by
  induction word with
  | nil => simp [packWord, packedOnes]
  | cons label tail ih =>
    simp only [List.map_cons, packWord, List.length_cons, packedOnes, ih]
    ring

theorem packWord_bound {word : List ℕ} (h : ∀ a ∈ word, a < 16) :
    packWord word < 16^word.length := by
  induction word with
  | nil => decide
  | cons a tail ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [packWord, List.length_cons, pow_succ']
    omega

private theorem packWord_split {word : List ℕ} (h : ∀ a ∈ word, a < 16)
    (k : ℕ) (hk : k ≤ word.length) :
    packWord (word.take k) = packWord word % 16^k ∧
      packWord (word.drop k) = packWord word / 16^k := by
  have ht : (word.take k).length = k := List.length_take_of_le hk
  have hbound := packWord_bound (word := word.take k) (fun a ha => h a (List.mem_of_mem_take ha))
  rw [ht] at hbound
  have hsplit := congrArg packWord (List.take_append_drop k word)
  rw [packWord_append, ht] at hsplit
  constructor
  · rw [← hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbound]
  · rw [← hsplit, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hbound,
      Nat.zero_add]

/-- Process packed digits in the same order as the sequential shuffle. -/
def packedWeave (ratio : ℕ) (shortFirst : Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | count+1, short, long =>
    let base := 16^ratio
    let card := short % 16
    let chunk := long % base
    let chunkKey := if shortFirst then card + 16*chunk else chunk + base*card
    chunkKey + (16*base) * packedWeave ratio shortFirst count (short/16) (long/base)

private theorem packedWeave_eq (ratio : ℕ) (shortFirst : Bool)
    {short long : List ℕ} (hlen : long.length = short.length * ratio)
    (hshort : ∀ a ∈ short, a < 16) (hlong : ∀ a ∈ long, a < 16) :
    packedWeave ratio shortFirst short.length (packWord short) (packWord long) =
      packWord (weaveSequential ratio shortFirst short long) := by
  induction short generalizing long with
  | nil => rfl
  | cons a tail ih =>
    have ha := hshort a (List.mem_cons_self ..)
    have htail (b : ℕ) (hb : b ∈ tail) : b < 16 := hshort b (List.mem_cons_of_mem _ hb)
    have hlen' : long.length = tail.length*ratio + ratio := by
      simpa only [List.length_cons, Nat.succ_mul] using hlen
    have hle : ratio ≤ long.length := by omega
    have hd : (long.drop ratio).length = tail.length*ratio := by
      rw [List.length_drop, hlen']
      omega
    obtain ⟨hmod, hdiv⟩ := packWord_split hlong ratio hle
    have hrest := ih hd htail (fun b hb => hlong b (List.mem_of_mem_drop hb))
    have ht : (long.take ratio).length = ratio := List.length_take_of_le hle
    simp only [List.length_cons, packedWeave, packWord, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ (by decide : 0 < 16),
      Nat.div_eq_of_lt ha, Nat.zero_add, ← hmod, ← hdiv, hrest]
    rw [weaveSequential]
    cases shortFirst <;> simp [packWord, packWord_append, ht] <;> ring

def packedFaro (leftLength rightLength left right : ℕ) : ℕ :=
  if leftLength ≤ rightLength then
    packedWeave (rightLength/leftLength) true leftLength left right
  else
    packedWeave (leftLength/rightLength) false rightLength right left

theorem packedFaro_eq {left right : List ℕ} (hl : 0 < left.length) (hr : 0 < right.length)
    (hdiv : left.length ∣ right.length ∨ right.length ∣ left.length)
    (hleft : ∀ a ∈ left, a < 16) (hright : ∀ a ∈ right, a < 16) :
    packedFaro left.length right.length (packWord left) (packWord right) =
      packWord (faro left right) := by
  rw [← faroSequential_eq]
  by_cases h : left.length ≤ right.length
  · have hd : left.length ∣ right.length := by
      rcases hdiv with hd | hd
      · exact hd
      · rw [le_antisymm h (Nat.le_of_dvd hl hd)]
    simp only [packedFaro, faroSequential, if_pos h]
    exact packedWeave_eq _ true (Nat.mul_div_cancel' hd).symm hleft hright
  · have hd : right.length ∣ left.length :=
      hdiv.resolve_left fun hd => h (Nat.le_of_dvd hr hd)
    simp only [packedFaro, faroSequential, if_neg h]
    exact packedWeave_eq _ false (Nat.mul_div_cancel' hd).symm hright hleft

/-- Normalize packed digits without building the full input or output list. -/
private def packedCanonicalFrom (seen : List ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | length+1, value =>
    let label := value % 16
    let index := seen.idxOf label
    let next := if index = seen.length then seen ++ [label] else seen
    index + 16 * packedCanonicalFrom next length (value / 16)

def packedCanonical (length value : ℕ) : ℕ := packedCanonicalFrom [] length value

private theorem packedCanonicalFrom_eq (seen word : List ℕ) (h : ∀ a ∈ word, a < 16) :
    packedCanonicalFrom seen word.length (packWord word) = packWord (canonicalFrom seen word) := by
  induction word generalizing seen with
  | nil => rfl
  | cons a tail ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht (b : ℕ) (hb : b ∈ tail) : b < 16 := h b (List.mem_cons_of_mem _ hb)
    simp only [List.length_cons, packedCanonicalFrom, packWord, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ (by decide : 0 < 16),
      Nat.div_eq_of_lt ha, Nat.zero_add, canonicalFrom, ih _ ht]

theorem packedCanonical_eq (word : List ℕ) (h : ∀ a ∈ word, a < 16) :
    packedCanonical word.length (packWord word) = packWord (canonical word) := by
  rw [← canonicalSequential_eq]
  exact packedCanonicalFrom_eq [] word h

/-- Pack a concatenation of two child keys with disjoint label ranges. -/
def packedConcatKey (width i j left right : ℕ) : ℕ :=
  left + 16^(i*width) * (right + i*packedOnes (j*width))

private theorem packedOnes_add (a b : Nat) :
    packedOnes (a + b) = packedOnes a + 16^a * packedOnes b := by
  induction a with
  | zero => simp [packedOnes]
  | succ a ih =>
    rw [Nat.succ_add, packedOnes, ih, packedOnes, pow_succ]
    ring

/-- Reassociate packed concatenation without expanding any of the child keys. -/
theorem packedConcatKey_assoc (width a b c x y z : Nat) :
    packedConcatKey width (a+b) c (packedConcatKey width a b x y) z =
      packedConcatKey width a (b+c) x (packedConcatKey width b c y z) := by
  simp only [packedConcatKey, Nat.add_mul, pow_add, packedOnes_add]
  ring

/-- The packed 1-by-8 shuffle before canonical relabeling. -/
def packedFirstShuffleRaw (width right : ℕ) : ℕ :=
  packedFaro width (8*width) 0 (right + packedOnes (8*width))

theorem packedFirstShuffleRaw_eq {width : ℕ} (hw : 0 < width)
    {right : List ℕ} (hrlen : right.length = 8*width) (hbound : ∀ a ∈ right, a < 8) :
    packedFirstShuffleRaw width (packWord right) =
      packWord (faro (List.replicate width 0) (right.map (· + 1))) := by
  have hlen : (right.map (· + 1)).length = 8*width := by simpa using hrlen
  have hdiv : width ∣ 8*width := ⟨8, Nat.mul_comm _ _⟩
  have h := packedFaro_eq (left := List.replicate width 0) (right := right.map (· + 1))
    (by simpa) (by rw [hlen]; omega) (Or.inl (by simp [hlen, hdiv]))
    (by simp) (by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      have := hbound b hb
      omega)
  have hz (length : ℕ) : packWord (List.replicate length 0) = 0 := by
    induction length with
    | zero => rfl
    | succ length ih => simp [List.replicate_succ, packWord, ih]
  simpa only [List.length_replicate, hlen, hz, packWord_shift, hrlen,
    Nat.one_mul, packedFirstShuffleRaw] using h

theorem packedConcatKey_eq (width i j : ℕ) (left right : List ℕ)
    (hl : left.length = i*width) (hr : right.length = j*width) :
    packedConcatKey width i j (packWord left) (packWord right) =
      packWord (left ++ right.map (· + i)) := by
  rw [packWord_append, packWord_shift, hl, hr]
  rfl

/-- Extract the packed child keys when the tail has room for the label shift. -/
def packedConcatChildren (width i j key : ℕ) : Option (ℕ × ℕ) :=
  let base := 16^(i*width)
  let upper := key / base
  let offset := i*packedOnes (j*width)
  if offset ≤ upper then some (key % base, upper - offset) else none

theorem packedConcatChildren_spec {width i j key left right : ℕ}
    (hl : left < 16^(i*width)) :
    packedConcatChildren width i j key = some (left,right) ↔
      key = packedConcatKey width i j left right := by
  constructor
  · intro h
    dsimp only [packedConcatChildren] at h
    split at h
    · rename_i hoff
      obtain ⟨hleft, hright⟩ := Prod.mk.inj (Option.some.inj h)
      unfold packedConcatKey
      rw [← hleft, ← hright, Nat.sub_add_cancel hoff, Nat.mod_add_div]
    · contradiction
  · rintro rfl
    have hp : 0 < 16^(i*width) := by positivity
    dsimp only [packedConcatChildren, packedConcatKey]
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hl, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl, Nat.add_sub_cancel]
    simp

/-- Both concatenation and shuffle operate directly on packed keys. -/
def packedJoin (width i j left right : ℕ) : List ℕ :=
  let leftLength := i*width
  let rightLength := j*width
  let shifted := right + i*packedOnes rightLength
  let appendKey := left + 16^leftLength * shifted
  if i ∣ j ∨ j ∣ i then
    let shuffled := packedFaro leftLength rightLength left shifted
    [appendKey, packedCanonical (leftLength+rightLength) shuffled]
  else [appendKey]

theorem packedJoin_eq (width i j : ℕ) (hw : 0 < width) (hi : 0 < i) (hj : 0 < j)
    (left right : List ℕ) (hl : left.length = i*width) (hr : right.length = j*width)
    (hleft : ∀ a ∈ left, a < 16) (hright : ∀ a ∈ right, a+i < 16) :
    packedJoin width i j (packWord left) (packWord right) =
      (joinPatterns i j left right).map packWord := by
  let shifted := right.map (· + i)
  have hs : shifted.length = j*width := by simpa [shifted] using hr
  have hkey : packWord shifted = packWord right + i*packedOnes (j*width) := by
    change packWord (right.map (· + i)) = _
    rw [packWord_shift, hr]
  by_cases hd : i ∣ j ∨ j ∣ i
  · have hdiv : left.length ∣ shifted.length ∨ shifted.length ∣ left.length := by
      rwa [hl, hs, Nat.mul_dvd_mul_iff_right hw, Nat.mul_dvd_mul_iff_right hw]
    have hp : 0 < left.length := hl ▸ Nat.mul_pos hi hw
    have hp' : 0 < shifted.length := hs ▸ Nat.mul_pos hj hw
    have hlabels : ∀ a ∈ shifted, a < 16 := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact hright b hb
    have hpack := packedFaro_eq hp hp' hdiv hleft hlabels
    rw [hl, hs, hkey] at hpack
    have hperm := faro_perm left shifted hp hp' hdiv
    have hcanon := packedCanonical_eq (faro left shifted) fun a ha => by
      rcases List.mem_append.mp (hperm.mem_iff.mp ha) with ha | ha
      · exact hleft a ha
      · exact hlabels a ha
    have hlen : (faro left shifted).length = i*width+j*width := by
      rw [hperm.length_eq, List.length_append, hl, hs]
    rw [hlen] at hcanon
    simp only [packedJoin, joinPatterns, if_pos hd, hpack, hcanon,
      List.map_cons, List.map_nil, packWord_append, hl, packWord_shift, hr]
    rfl
  · simp [packedJoin, joinPatterns, hd, packWord_append, hl, packWord_shift, hr]

/-- Bottom-up enumeration with a packed concatenation path. -/
def packedJoinTable (width : ℕ) : ℕ → Array (List ℕ)
  | 0 => #[[]]
  | 1 => #[[], [0]]
  | n+2 =>
    let previous := packedJoinTable width (n+1)
    let seen := (List.range (n+1)).foldl (fun (seen : Std.TreeSet ℕ) k =>
      let i := k+1
      let j := n+2-i
      previous[i]!.foldl (fun seen left =>
        previous[j]!.foldl (fun seen right =>
          (packedJoin width i j left right).foldl (fun keys key => keys.insert key) seen)
          seen) seen) {}
    previous.push seen.toList

def packedJoinCount (n width : ℕ) : ℕ := ((packedJoinTable width n)[n]!).length

end A394819
