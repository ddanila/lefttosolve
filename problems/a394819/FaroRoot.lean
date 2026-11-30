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
  let labelTag (a : ℕ) : ℕ := if a ∈ left then 0 else 1
  let output := if shuffle then faro left right else left ++ right
  have hl : left.map labelTag = List.replicate (leftCount * width) 0 := by
    rw [← hlen]
    exact List.map_eq_replicate_iff.mpr (fun a ha => if_pos ha)
  have hr : right.map labelTag = List.replicate (rightCount * width) 1 := by
    rw [← hren]
    exact List.map_eq_replicate_iff.mpr (fun a ha => if_neg (fun h => hdisj h ha))
  refine ⟨labelTag ∘ (fun i => output.eraseDups[i]!), ?_⟩
  change (canonical output).map _ = _
  rw [← List.map_map, canonical_decode]
  cases shuffle <;> simp [output, rootMask, List.map_append, map_faro, hl, hr]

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
