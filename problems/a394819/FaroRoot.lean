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

private theorem canonical_eq_relabel {word other : List ℕ} (he : canonical word = canonical other) :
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
