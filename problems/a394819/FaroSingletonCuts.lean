import FaroRoot

namespace A394819

/-- Root positions of a shuffle between one block and all remaining blocks. -/
def singletonShuffleMask (n width : ℕ) (shortFirst : Bool) : List ℕ :=
  if shortFirst then rootMask 1 (n-1) width true else rootMask (n-1) 1 width true

private def cutOverlap (n width cut : ℕ) (shortFirst : Bool) : ℕ :=
  (List.zipWith (fun x y => x == 0 && y == 0)
    (singletonShuffleMask n width shortFirst) (rootMask cut (n-cut) width false)).count true

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem singletonCut_mask_check :
    ∀ (widthIndex : Fin 2) (n cut : Fin 10) (shortFirst : Bool),
      2 ≤ n.val → 0 < cut.val → cut.val < n.val →
      cutOverlap n.val (widthIndex.val+6) cut.val shortFirst % (widthIndex.val+6) = 0 →
      widthIndex.val+6 < n.val ∧ cut.val = (if shortFirst then n.val-1 else 1) := by
  decide +kernel

/-- At the two widths in question, a concatenation cut compatible with
a singleton shuffle can only isolate one block at the long-input end. -/
theorem singletonShuffle_concat_cut {n width cut : ℕ}
    (hw : width = 6 ∨ width = 7) (hn : 2 ≤ n) (hn' : n ≤ 9)
    (hc : 0 < cut) (hc' : cut < n) (shortFirst : Bool) {word : List ℕ}
    (hword : word ∈ fullLabelWords n width)
    (hshuffle : ∃ tag : ℕ → ℕ, word.map tag = singletonShuffleMask n width shortFirst)
    (hconcat : ∃ tag : ℕ → ℕ, word.map tag = rootMask cut (n-cut) width false) :
    width < n ∧ cut = (if shortFirst then n-1 else 1) := by
  have hw' : 0 < width := by omega
  have hd : width ∣ cutOverlap n width cut shortFirst :=
    rootMask_intersection_dvd hw' hword hshuffle hconcat 0 0
  have hmod := Nat.mod_eq_zero_of_dvd hd
  have hcut : cut < 10 := by omega
  have hsize : n < 10 := by omega
  have hwidth : width-6 < 2 := by omega
  have he : width - 6 + 6 = width := by omega
  have h := singletonCut_mask_check ⟨width-6, hwidth⟩ ⟨n, hsize⟩ ⟨cut, hcut⟩ shortFirst hn hc hc'
  change (cutOverlap n (width-6+6) cut shortFirst % (width-6+6) = 0) →
    width-6+6 < n ∧ cut = (if shortFirst then n-1 else 1) at h
  rw [he] at h
  exact h hmod

private def balancedCutOverlap (n width split cut : ℕ) : ℕ :=
  (List.zipWith (fun x y => x == 0 && y == 0)
    (rootMask split (n-split) width true) (rootMask cut (n-cut) width false)).count true

private def balancedRatio (n split : ℕ) : ℕ :=
  max split (n-split) / min split (n-split)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem balancedCut_mask_check :
    ∀ (widthIndex : Fin 2) (n split cut : Fin 10),
      2 ≤ split.val → 2 ≤ n.val-split.val →
      (split.val ∣ n.val-split.val ∨ n.val-split.val ∣ split.val) →
      0 < cut.val → cut.val < n.val →
      balancedCutOverlap n.val (widthIndex.val+6) split.val cut.val % (widthIndex.val+6) = 0 →
      cut.val % (balancedRatio n.val split.val+1) = 0 := by
  decide +kernel

/-- A compatible concatenation cut in a shuffle with two non-singleton
inputs occurs after an integral number of block groups. -/
theorem balancedShuffle_concat_cut {n width split cut : ℕ}
    (hw : width = 6 ∨ width = 7) (hn : n ≤ 9)
    (hs : 2 ≤ split) (hs' : 2 ≤ n-split)
    (hd : split ∣ n-split ∨ n-split ∣ split)
    (hc : 0 < cut) (hc' : cut < n) {word : List ℕ}
    (hword : word ∈ fullLabelWords n width)
    (hshuffle : ∃ tag : ℕ → ℕ, word.map tag = rootMask split (n-split) width true)
    (hconcat : ∃ tag : ℕ → ℕ, word.map tag = rootMask cut (n-cut) width false) :
    cut % (max split (n-split) / min split (n-split) + 1) = 0 := by
  have hw' : 0 < width := by omega
  have hmod : balancedCutOverlap n width split cut % width = 0 :=
    Nat.mod_eq_zero_of_dvd (rootMask_intersection_dvd hw' hword hshuffle hconcat 0 0)
  have hwidth : width-6 < 2 := by omega
  have he : width-6+6 = width := by omega
  have h := balancedCut_mask_check ⟨width-6, hwidth⟩ ⟨n, by omega⟩
      ⟨split, by omega⟩ ⟨cut, by omega⟩ hs hs' hd hc hc'
  change (balancedCutOverlap n (width-6+6) split cut % (width-6+6) = 0) →
    cut % (balancedRatio n split+1) = 0 at h
  rw [he] at h
  exact h hmod

theorem nineBlock_balancedShuffle_concat_cut {width split cut : ℕ} (hw : width = 6 ∨ width = 7)
    (hs : 2 ≤ split) (hs' : 2 ≤ 9-split)
    (hd : split ∣ 9-split ∨ 9-split ∣ split) (hc : 0 < cut) (hc' : cut < 9)
    {word : List ℕ} (hword : word ∈ fullLabelWords 9 width)
    (hshuffle : ∃ tag : ℕ → ℕ, word.map tag = rootMask split (9-split) width true)
    (hconcat : ∃ tag : ℕ → ℕ, word.map tag = rootMask cut (9-cut) width false) :
    (split = 3 ∨ split = 6) ∧ (cut = 3 ∨ cut = 6) := by
  have hsmax : split ≤ 7 := by omega
  have hsplit : split = 3 ∨ split = 6 := by
    interval_cases split <;> norm_num at hd <;> omega
  have h := balancedShuffle_concat_cut hw (by decide) hs hs' hd hc hc' hword hshuffle hconcat
  refine ⟨hsplit, ?_⟩
  have hmod : cut % 3 = 0 := by
    rcases hsplit with rfl | rfl <;> exact h
  omega

end A394819
