import FaroPaired
import FaroFast

namespace A394819

open OMA.S_oeis_a394819

private theorem map_decoded_canonical {word other : List ℕ}
    (he : canonical word = canonical other) :
    word.map (fun a => other.eraseDups[word.eraseDups.idxOf a]!) = other := by
  change word.map ((fun i => other.eraseDups[i]!) ∘ word.eraseDups.idxOf) = other
  rw [← List.map_map]
  change (canonical word).map _ = other
  rw [he, canonical_decode]

theorem canonical_eq_relabel {word other : List ℕ} (he : canonical word = canonical other) :
    ∃ f : ℕ → ℕ, word.map f = other ∧ Set.InjOn f {a | a ∈ word} := by
  let f (a : ℕ) := other.eraseDups[word.eraseDups.idxOf a]!
  let g (a : ℕ) := word.eraseDups[other.eraseDups.idxOf a]!
  have hf : word.map f = other := map_decoded_canonical he
  have hg : other.map g = word := map_decoded_canonical he.symm
  refine ⟨f, hf, ?_⟩
  have hinv : word.map (g ∘ f) = word.map id := by
    rw [← List.map_map, hf, hg, List.map_id]
  intro a ha b hb e
  exact (List.map_inj_left.mp hinv a ha).symm.trans
    ((congrArg g e).trans (List.map_inj_left.mp hinv b hb))

/-- Equal canonical shuffle words at a fixed split have equal
canonical left inputs and equal canonical right inputs. -/
theorem canonical_faro_eq_inputs {left right left' right' : List ℕ}
    (hl : 0 < left.length) (hr : 0 < right.length)
    (hle : left.length = left'.length) (hre : right.length = right'.length)
    (hd : left.length ∣ right.length ∨ right.length ∣ left.length)
    (he : canonical (faro left right) = canonical (faro left' right')) :
    canonical left = canonical left' ∧ canonical right = canonical right' := by
  obtain ⟨f, hf, hinj⟩ := canonical_eq_relabel he
  rw [map_faro] at hf
  have ⟨hleft, hright⟩ := faro_eq_inputs
    (left := left.map f) (right := right.map f)
    (by simpa using hl) (by simpa using hr)
    (by simpa using hle) (by simpa using hre) (by simpa using hd) hf
  have hp := faro_perm left right hl hr hd
  constructor
  · rw [← hleft]
    symm
    exact canonical_map_on f left fun _ ha _ hb h =>
      hinj (hp.mem_iff.mpr (List.mem_append_left _ ha))
        (hp.mem_iff.mpr (List.mem_append_left _ hb)) h
  · rw [← hright]
    symm
    exact canonical_map_on f right fun _ ha _ hb h =>
      hinj (hp.mem_iff.mpr (List.mem_append_right _ ha))
        (hp.mem_iff.mpr (List.mem_append_right _ hb)) h


/-- Canonical inputs to a concatenation are determined by its split. -/
theorem canonical_append_eq_inputs {left right left' right' : List ℕ}
    (hlen : left.length = left'.length)
    (he : canonical (left ++ right) = canonical (left' ++ right')) :
    canonical left = canonical left' ∧ canonical right = canonical right' := by
  obtain ⟨f, hf, hinj⟩ := canonical_eq_relabel he
  rw [List.map_append] at hf
  obtain ⟨hl, hr⟩ := List.append_inj hf (by simpa using hlen)
  constructor
  · rw [← hl]
    symm
    exact canonical_map_on f left fun _ ha _ hb h =>
      hinj (List.mem_append_left _ ha) (List.mem_append_left _ hb) h
  · rw [← hr]
    symm
    exact canonical_map_on f right fun _ ha _ hb h =>
      hinj (List.mem_append_right _ ha) (List.mem_append_right _ hb) h

private theorem canonical_faro_replicate_eq_right {width short : ℕ} (hw : 0 < width)
    {right right' : List ℕ} (hr : 0 < right.length)
    (hlen : right.length = right'.length) (hd : width ∣ right.length)
    (he : canonical (faro (List.replicate width short) right) =
      canonical (faro (List.replicate width short) right')) :
    canonical right = canonical right' :=
  (canonical_faro_eq_inputs (by simpa using hw) hr rfl hlen (Or.inl (by simpa using hd)) he).2

/-- A rotation output determines the canonical inner word at a fixed size. -/
theorem canonical_rotation_eq_inner {width first short last : ℕ} (hw : 0 < width)
    {inner inner' : List ℕ} (hlen : inner.length = inner'.length)
    (hd : width ∣ inner.length)
    (he :
      canonical (List.replicate width first ++
        faro (List.replicate width short) (inner ++ List.replicate width last)) =
      canonical (List.replicate width first ++
        faro (List.replicate width short) (inner' ++ List.replicate width last))) :
    canonical inner = canonical inner' := by
  have hm := (canonical_append_eq_inputs rfl he).2
  have hright : 0 < (inner ++ List.replicate width last).length := by
    simp [List.length_append, hw]
  have hd' : width ∣ (inner ++ List.replicate width last).length := by
    simpa only [List.length_append, List.length_replicate] using dvd_add hd (dvd_refl width)
  have hlong := canonical_faro_replicate_eq_right hw hright (by simp [hlen]) hd' hm
  exact (canonical_append_eq_inputs hlen hlong).1

/-- A nested rotation output also determines its canonical inner word. -/
theorem canonical_nested_rotation_eq_inner {width first outer short last : ℕ} (hw : 0 < width)
    {inner inner' : List ℕ} (hlen : inner.length = inner'.length)
    (hd : width ∣ inner.length)
    (he : canonical (List.replicate width first ++ faro (List.replicate width outer)
        (faro (List.replicate width short) (inner ++ List.replicate width last))) =
      canonical (List.replicate width first ++ faro (List.replicate width outer)
        (faro (List.replicate width short) (inner' ++ List.replicate width last)))) :
    canonical inner = canonical inner' := by
  let stem (word : List ℕ) := word ++ List.replicate width last
  let shuffle (word : List ℕ) := faro (List.replicate width short) (stem word)
  have hs : (List.replicate width short).length = width := List.length_replicate
  have hp (word : List ℕ) : 0 < (stem word).length := by simp [stem, hw]
  have hd' (word : List ℕ) (h : width ∣ word.length) : width ∣ (stem word).length := by
    simpa only [stem, List.length_append, List.length_replicate] using dvd_add h (dvd_refl width)
  have hshuffle (word : List ℕ) (h : width ∣ word.length) :
      (shuffle word).length = width + (stem word).length := by
    have hperm := faro_perm _ (stem word) (by rwa [hs]) (hp word)
      (Or.inl (by rw [hs]; exact hd' word h))
    simpa only [List.length_append, hs] using hperm.length_eq
  have hl := hshuffle inner hd
  have hr := hshuffle inner' (hlen ▸ hd)
  have hm := (canonical_append_eq_inputs rfl he).2
  have hright : 0 < (shuffle inner).length := by omega
  have hdiv : width ∣ (shuffle inner).length := hl ▸ dvd_add (dvd_refl width) (hd' inner hd)
  have hlen' : (shuffle inner).length = (shuffle inner').length := by
    simp [hl, hr, stem, hlen]
  have hlong := canonical_faro_replicate_eq_right hw hright hlen' hdiv hm
  have hstem := canonical_faro_replicate_eq_right hw (hp inner) (by simp [stem, hlen])
    (hd' inner hd) hlong
  exact (canonical_append_eq_inputs hlen hstem).1

theorem rotation_injOn_canonicalFullWords {n width : ℕ} (hw : 0 < width)
    (first short last : ℕ) :
    Set.InjOn
      (fun inner => canonical (List.replicate width first ++
        faro (List.replicate width short) (inner ++ List.replicate width last)))
      (canonicalFullWords n width) := by
  intro inner hi inner' hi' he
  have hl := fullLabelWords_length hw hi.1
  have hr := fullLabelWords_length hw hi'.1
  have hd : width ∣ inner.length := hl ▸ dvd_mul_left width n
  simpa only [hi.2, hi'.2] using canonical_rotation_eq_inner hw (hl.trans hr.symm) hd he

theorem nested_rotation_injOn_canonicalFullWords {n width : ℕ} (hw : 0 < width)
    (first outer short last : ℕ) :
    Set.InjOn
      (fun inner => canonical (List.replicate width first ++ faro (List.replicate width outer)
        (faro (List.replicate width short) (inner ++ List.replicate width last))))
      (canonicalFullWords n width) := by
  intro inner hi inner' hi' he
  have hl := fullLabelWords_length hw hi.1
  have hr := fullLabelWords_length hw hi'.1
  have hd : width ∣ inner.length := hl ▸ dvd_mul_left width n
  simpa only [hi.2, hi'.2] using
    canonical_nested_rotation_eq_inner hw (hl.trans hr.symm) hd he

/-- Renumbering labels preserves whether a cut separates their occurrences. -/
theorem canonical_cut_disjoint (word : List ℕ) (cut : ℕ) :
    ((canonical word).take cut).Disjoint ((canonical word).drop cut) ↔
      (word.take cut).Disjoint (word.drop cut) := by
  simp only [canonical, ← List.map_take, ← List.map_drop, List.disjoint_left]
  constructor
  · intro h a ha hb
    exact h (List.mem_map_of_mem ha) (List.mem_map_of_mem hb)
  · intro h i hi hj
    obtain ⟨a, ha, ea⟩ := List.mem_map.mp hi
    obtain ⟨b, hb, eb⟩ := List.mem_map.mp hj
    have hab := normalization_injective word (List.mem_of_mem_take ha) (List.mem_of_mem_drop hb)
      (ea.trans eb.symm)
    exact h ha (hab.symm ▸ hb)

/-- A label-disjoint cut of the canonical shuffle pulls back to the input slices. -/
theorem canonical_faro_aligned_cut_disjoint {ratio k : ℕ} (hr : 0 < ratio)
    (shortFirst : Bool) (horder : shortFirst = false → 1 < ratio) {short long : List ℕ}
    (hk : 0 < k) (hk' : k < short.length) (hlen : long.length = short.length*ratio) :
    let output := canonical (if shortFirst then faro short long else faro long short)
    (output.take (k*(ratio+1))).Disjoint (output.drop (k*(ratio+1))) ↔
      (short.take k ++ long.take (k*ratio)).Disjoint
        (short.drop k ++ long.drop (k*ratio)) := by
  dsimp only
  rw [canonical_cut_disjoint]
  exact faro_aligned_cut_disjoint hr shortFirst horder hk hk' hlen

/-- Label masks for disjoint children compose through either root operation. -/
theorem canonical_join_mask {left right leftMask rightMask : List ℕ}
    (hdisj : left.Disjoint right) (shuffle : Bool)
    (hl : ∃ f : ℕ → ℕ, left.map f = leftMask)
    (hr : ∃ f : ℕ → ℕ, right.map f = rightMask) :
    ∃ tag : ℕ → ℕ,
      (canonical (if shuffle then faro left right else left ++ right)).map tag =
        (if shuffle then faro leftMask rightMask else leftMask ++ rightMask) := by
  obtain ⟨f, hf⟩ := hl
  obtain ⟨g, hg⟩ := hr
  let labelTag (a : ℕ) : ℕ := if a ∈ left then f a else g a
  let output := if shuffle then faro left right else left ++ right
  have hleft : left.map labelTag = leftMask := by
    rw [← hf]
    exact List.map_congr_left fun a ha => if_pos ha
  have hright : right.map labelTag = rightMask := by
    rw [← hg]
    exact List.map_congr_left fun a ha => if_neg (fun h => hdisj h ha)
  refine ⟨labelTag ∘ (fun i => output.eraseDups[i]!), ?_⟩
  change (canonical output).map _ = _
  rw [← List.map_map, canonical_decode]
  cases shuffle <;> simp [output, List.map_append, map_faro, hleft, hright]

/-- A root mask identifies the output positions belonging to each child. -/
def rootMask (leftCount rightCount width : ℕ) (shuffle : Bool) : List ℕ :=
  let left := List.replicate (leftCount * width) 0
  let right := List.replicate (rightCount * width) 1
  if shuffle then faro left right else left ++ right

theorem canonical_join_rootMask {leftCount rightCount width : ℕ} {left right : List ℕ}
    (hlen : left.length = leftCount * width) (hren : right.length = rightCount * width)
    (hdisj : left.Disjoint right) (shuffle : Bool) :
    ∃ tag : ℕ → ℕ,
      (canonical (if shuffle then faro left right else left ++ right)).map tag =
        rootMask leftCount rightCount width shuffle := by
  exact canonical_join_mask hdisj shuffle
    ⟨fun _ => 0, by rw [List.map_const', hlen]⟩
    ⟨fun _ => 1, by rw [List.map_const', hren]⟩

/-- A nontrivial canonical full word admits a root mask at a positive split. -/
theorem canonicalFullWords_has_rootMask {n width : ℕ} (hw : 0 < width) (hn : 1 < n)
    {word : List ℕ} (hword : word ∈ canonicalFullWords n width) :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i+j = n ∧
      ∃ shuffle : Bool, (shuffle = true → i ∣ j ∨ j ∣ i) ∧
        ∃ tag : ℕ → ℕ, word.map tag = rootMask i j width shuffle := by
  rcases canonicalFullWords_decompose hw hword with ⟨he, _⟩ |
    ⟨i, j, hi, hj, hij, left, hl, right, hr, hm⟩
  · omega
  let shifted := right.map (· + i)
  have hleft := fullLabelWords_length hw hl.1
  have hright : shifted.length = j * width := by
    simpa only [shifted, List.length_map] using fullLabelWords_length hw hr.1
  have hdisj : left.Disjoint shifted := List.disjoint_left.mpr fun a ha hb => by
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hb
    have := generated_label_lt hw hl.1.1 ha
    omega
  have hconcat (he : word = left ++ shifted) :
      ∃ tag : ℕ → ℕ, word.map tag = rootMask i j width false := by
    have ht := canonical_join_rootMask hleft hright hdisj false
    have hc : canonical (left ++ shifted) = word := by rw [← he, hword.2]
    simpa only [if_false, Bool.false_eq_true, hc] using ht
  refine ⟨i, j, hi, hj, hij, ?_⟩
  by_cases hd : i ∣ j ∨ j ∣ i
  · simp only [joinPatterns, if_pos hd, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with he | he
    · exact ⟨false, by simp, hconcat he⟩
    · refine ⟨true, fun _ => hd, ?_⟩
      have ht := canonical_join_rootMask hleft hright hdisj true
      rw [he]
      simpa only [if_true] using ht
  · have he : word = left ++ shifted := by simpa [joinPatterns, hd] using hm
    exact ⟨false, by simp, hconcat he⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rootMask_endpoints_check :
    ∀ (widthIndex : Fin 2) (n i : Fin 10) (shuffle : Bool),
      1 < n.val → 0 < i.val → i.val < n.val →
      (shuffle = true → i.val ∣ n.val-i.val ∨ n.val-i.val ∣ i.val) →
      (rootMask i.val (n.val-i.val) (widthIndex.val+6) shuffle)[0]? ≠
        (rootMask i.val (n.val-i.val) (widthIndex.val+6) shuffle)[n.val*(widthIndex.val+6)-1]? := by
  decide +kernel

/-- In the supported range, the two endpoints of a full word have distinct labels. -/
theorem canonicalFullWords_distinct_endpoints {n width : ℕ}
    (hw : width = 6 ∨ width = 7) (hn : 1 < n) (hn' : n ≤ 9)
    {word : List ℕ} (hword : word ∈ canonicalFullWords n width) :
    word[0]? ≠ word[n*width-1]? := by
  obtain ⟨i, j, hi, hj, hij, shuffle, hdiv, tag, htag⟩ :=
    canonicalFullWords_has_rootMask (by omega) hn hword
  have hj' : j = n-i := by omega
  subst j
  have hwi : width-6 < 2 := by omega
  have hwe : width-6+6 = width := by omega
  have ht := rootMask_endpoints_check ⟨width-6, hwi⟩ ⟨n, by omega⟩ ⟨i, by omega⟩
    shuffle hn hi (show i < n by omega) hdiv
  change (rootMask i (n-i) (width-6+6) shuffle)[0]? ≠
    (rootMask i (n-i) (width-6+6) shuffle)[n*(width-6+6)-1]? at ht
  rw [hwe, ← htag, List.getElem?_map, List.getElem?_map] at ht
  intro he
  exact ht (congrArg (Option.map tag) he)

theorem sixBlock_widthSix_distinct_endpoints {word : List ℕ}
    (hword : word ∈ canonicalFullWords 6 6) : word[0]? ≠ word[35]? :=
  canonicalFullWords_distinct_endpoints (Or.inl rfl) (by decide) (by decide) hword

def rotationWord (width first short last : ℕ) (body : List ℕ) (turned : Bool) :
    List ℕ :=
  let a := List.replicate width first
  let b := List.replicate width short
  let c := List.replicate width last
  if turned then faro (a ++ body) b ++ c else a ++ faro b (body ++ c)

private theorem rotationWord_map (width first short last : ℕ)
    (body : List ℕ) (turned : Bool) (f : ℕ → ℕ) :
    (rotationWord width first short last body turned).map f =
      rotationWord width (f first) (f short) (f last) (body.map f) turned := by
  cases turned <;> simp [rotationWord, map_faro, List.map_append]

private def rotationDecode (size first short last : ℕ) (body : List ℕ) (i : ℕ) : ℕ :=
  if i < size then body[i]! else
    if i = size then first else if i = size+1 then short else last

private theorem rotationWord_index_map (width size first short last : ℕ)
    (body : List ℕ) (hb : body.length = size) (turned : Bool) :
    (rotationWord width size (size+1) (size+2) (List.range size) turned).map
        (rotationDecode size first short last body) =
      rotationWord width first short last body turned := by
  let decode := rotationDecode size first short last body
  have hbody : (List.range size).map decode = body := by
    apply List.ext_getElem?
    intro i
    by_cases h : i < size
    · rw [List.getElem?_map, List.getElem?_range h, getElem?_pos body i (by omega)]
      simp only [Option.map_some, decode, rotationDecode, if_pos h,
        getElem!_pos body i (by omega)]
    · have hi : (List.range size).length ≤ i := by simpa using (Nat.le_of_not_gt h)
      rw [List.getElem?_map, List.getElem?_eq_none hi, List.getElem?_eq_none (by omega)]
      rfl
  change (rotationWord width size (size+1) (size+2) (List.range size) turned).map decode = _
  rw [rotationWord_map, hbody]
  have h0 : ¬ size < size := Nat.lt_irrefl _
  have h1 : ¬ size+1 < size := by omega
  have h2 : ¬ size+2 < size := by omega
  have hn1 : size+1 ≠ size := by omega
  have hn2 : size+2 ≠ size := by omega
  have hn3 : size+2 ≠ size+1 := by omega
  simp only [decode, rotationDecode, if_neg h0, if_neg h1, if_neg h2, if_true,
    if_neg hn1, if_neg hn2, if_neg hn3]

private theorem widthSixRotation_positions (body : List ℕ) (hb : body.length = 36)
    (first short last : ℕ) :
    (rotationWord 6 first short last body false)[7]? = body[0]? ∧
    (rotationWord 6 first short last body false)[47]? = body[35]? ∧
    (rotationWord 6 first short last body true)[7]? =
      (rotationWord 6 first short last body true)[47]? := by
  let indices := List.range 36
  have hmap (turned : Bool) :
      (rotationWord 6 36 37 38 indices turned).map (rotationDecode 36 first short last body) =
        rotationWord 6 first short last body turned :=
    rotationWord_index_map 6 36 first short last body hb turned
  have h₀ : (rotationWord 6 36 37 38 indices false)[7]? = some 0 := by decide +kernel
  have h₁ : (rotationWord 6 36 37 38 indices false)[47]? = some 35 := by decide +kernel
  have h₂ : (rotationWord 6 36 37 38 indices true)[7]? =
      (rotationWord 6 36 37 38 indices true)[47]? := by decide +kernel
  rw [← hmap false, ← hmap true]
  simp only [List.getElem?_map, h₀, h₁, h₂, Option.map_some, and_true]
  constructor
  · simp [rotationDecode, getElem?_pos body 0 (by omega)]
  · simp [rotationDecode, getElem?_pos body 35 (by omega)]

/-- The width-six branches of the nine-block rotation have disjoint canonical images. -/
theorem widthSixRotation_distinct (first short last : ℕ) {body other : List ℕ}
    (hb : body ∈ canonicalFullWords 6 6) (ho : other.length = 36) :
    canonical (rotationWord 6 first short last body false) ≠
      canonical (rotationWord 6 first short last other true) := by
  intro he
  obtain ⟨f, hf, hinj⟩ := canonical_eq_relabel he
  have hbody : body.length = 36 := fullLabelWords_length (by decide) hb.1
  obtain ⟨hfirst, hlast, _⟩ := widthSixRotation_positions body hbody first short last
  obtain ⟨_, _, hsame⟩ := widthSixRotation_positions other ho first short last
  rw [← hf, List.getElem?_map, List.getElem?_map, hfirst, hlast] at hsame
  have h₀ : 0 < body.length := by omega
  have h₁ : 35 < body.length := by omega
  rw [getElem?_pos body 0 h₀, getElem?_pos body 35 h₁] at hsame
  have hmem₀ : body[0] ∈ rotationWord 6 first short last body false :=
    List.mem_of_getElem? (hfirst.trans (getElem?_pos body 0 h₀))
  have hmem₁ : body[35] ∈ rotationWord 6 first short last body false :=
    List.mem_of_getElem? (hlast.trans (getElem?_pos body 35 h₁))
  apply sixBlock_widthSix_distinct_endpoints hb
  rw [getElem?_pos body 0 h₀, getElem?_pos body 35 h₁]
  exact congrArg some (hinj hmem₀ hmem₁ (Option.some.inj hsame))

private theorem widthSevenEightBlock_positions (body : List ℕ) (hb : body.length = 35)
    (first short last : ℕ) :
    (rotationWord 7 first short last body false)[0]? =
      (rotationWord 7 first short last body false)[6]? ∧
    (rotationWord 7 first short last body true)[0]? = some first ∧
    (rotationWord 7 first short last body true)[6]? = some short := by
  rw [← rotationWord_index_map 7 35 first short last body hb false,
    ← rotationWord_index_map 7 35 first short last body hb true]
  have ha : (rotationWord 7 35 36 37 (List.range 35) false)[0]? =
      (rotationWord 7 35 36 37 (List.range 35) false)[6]? := by decide +kernel
  have hb : (rotationWord 7 35 36 37 (List.range 35) true)[0]? = some 35 := by decide +kernel
  have hc : (rotationWord 7 35 36 37 (List.range 35) true)[6]? = some 36 := by decide +kernel
  simp [List.getElem?_map, ha, hb, hc, rotationDecode]

/-- At width seven, the eight-block rotation branches give distinct canonical words. -/
theorem widthSevenEightBlockRotation_distinct (first short last : ℕ) (hlabels : first ≠ short)
    {body other : List ℕ} (hb : body.length = 35) (ho : other.length = 35) :
    canonical (rotationWord 7 first short last body false) ≠
      canonical (rotationWord 7 first short last other true) := by
  intro he
  obtain ⟨f, hf, _⟩ := canonical_eq_relabel he
  have ha := (widthSevenEightBlock_positions body hb first short last).1
  have ⟨h₀, h₆⟩ := (widthSevenEightBlock_positions other ho first short last).2
  have heq : (rotationWord 7 first short last other true)[0]? =
      (rotationWord 7 first short last other true)[6]? := by
    rw [← hf, List.getElem?_map, List.getElem?_map, ha]
  rw [h₀, h₆] at heq
  exact hlabels (Option.some.inj heq)

/-- A label-compatible pair of root masks has intersections of whole blocks. -/
theorem rootMask_intersection_dvd {n width : ℕ} (hw : 0 < width)
    {word leftMask rightMask : List ℕ} (hword : word ∈ fullLabelWords n width)
    (hleft : ∃ tag : ℕ → ℕ, word.map tag = leftMask)
    (hright : ∃ tag : ℕ → ℕ, word.map tag = rightMask) (a b : ℕ) :
    width ∣ (List.zipWith (fun x y => x == a && y == b) leftMask rightMask).count true := by
  obtain ⟨f, rfl⟩ := hleft
  obtain ⟨g, rfl⟩ := hright
  let p (x : ℕ) : Bool := f x == a && g x == b
  rw [List.zipWith_map]
  have hzip : List.zipWith (fun x y => f x == a && g y == b) word word = word.map p := by
    clear hword
    induction word with
    | nil => rfl
    | cons x rest ih =>
      change _ :: _ = _ :: _
      rw [ih]
  rw [hzip]
  have hcount : (word.map p).count true = word.countP p := by
    simp [List.count_eq_countP, List.countP_map, Function.comp_def]
  have hsum := Finset.sum_filter_count_eq_countP (fun x => p x) word
  have hp : (fun x => decide (p x = true)) = p := by
    funext x
    cases p x <;> rfl
  rw [hp] at hsum
  rw [hcount, ← hsum]
  apply Finset.dvd_sum
  intro x hx
  have hmem := List.mem_toFinset.mp (Finset.mem_filter.mp hx).1
  have hc := hword.2 ⟨x, generated_label_lt hw hword.1 hmem⟩
  exact hc.symm ▸ dvd_refl width

private def nineBlockRootChoices : List (ℕ × Bool) :=
  [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false),
   (7, false), (8, false), (1, true), (3, true), (6, true), (8, true)]

private def zeroOverlap (width : ℕ) (left right : ℕ × Bool) : ℕ :=
  let mask (root : ℕ × Bool) := rootMask root.1 (9-root.1) width root.2
  (List.zipWith (fun x y => x == 0 && y == 0) (mask left) (mask right)).count true

def nineBlockExcludedRoots (width : ℕ) : List ((ℕ × Bool) × (ℕ × Bool)) :=
  (nineBlockRootChoices.zipIdx.flatMap fun (left, i) =>
    (nineBlockRootChoices.drop (i+1)).filterMap fun right =>
      if zeroOverlap width left right % width = 0 then none else some (left, right))

theorem nineBlockExcludedRoots_counts :
    (nineBlockExcludedRoots 6).length = 26 ∧ (nineBlockExcludedRoots 7).length = 26 := by
  decide +kernel

theorem nineBlockExcludedRoots_incompatible {width : ℕ} (hw : 0 < width)
    {left right : ℕ × Bool} (hex : (left, right) ∈ nineBlockExcludedRoots width)
    {word : List ℕ} (hword : word ∈ fullLabelWords 9 width)
    (hleft : ∃ tag : ℕ → ℕ, word.map tag = rootMask left.1 (9-left.1) width left.2)
    (hright : ∃ tag : ℕ → ℕ, word.map tag = rootMask right.1 (9-right.1) width right.2) :
    False := by
  have hd : width ∣ zeroOverlap width left right :=
    rootMask_intersection_dvd hw hword hleft hright 0 0
  obtain ⟨⟨candidate, i⟩, _, hfiltered⟩ := List.mem_flatMap.mp hex
  obtain ⟨other, _, he⟩ := List.mem_filterMap.mp hfiltered
  split at he
  · contradiction
  · rename_i hnonzero
    have hpair := Option.some.inj he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    exact hnonzero (Nat.mod_eq_zero_of_dvd hd)

end A394819
