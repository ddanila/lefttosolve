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

end A394819
