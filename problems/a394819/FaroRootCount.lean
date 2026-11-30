import FaroRootSelection

namespace A394819

/-- The words produced by one valid root, before any cross-root deduplication. -/
def rootWords (width i j : ℕ) (shuffle : Bool) : List (List ℕ) :=
  (((patternTable width i)[i]!).product ((patternTable width j)[j]!)).map
    fun inputs => canonicalRootOutput i shuffle inputs.1 inputs.2

theorem mem_rootWords {width i j : ℕ} (hw : 0 < width) (hi : 0 < i) (hj : 0 < j)
    (shuffle : Bool) (word : List ℕ) :
    word ∈ rootWords width i j shuffle ↔
      ∃ left ∈ canonicalFullWords i width, ∃ right ∈ canonicalFullWords j width,
        word = canonicalRootOutput i shuffle left right := by
  simp only [rootWords, List.mem_map]
  constructor
  · rintro ⟨⟨left, right⟩, hm, he⟩
    have hm' := List.mem_product.mp hm
    exact ⟨left, (mem_patternTable hw i hi _).mp hm'.1,
      right, (mem_patternTable hw j hj _).mp hm'.2, he.symm⟩
  · rintro ⟨left, hl, right, hr, he⟩
    exact ⟨(left, right), List.mem_product.mpr
      ⟨(mem_patternTable hw i hi _).mpr hl, (mem_patternTable hw j hj _).mpr hr⟩, he.symm⟩

theorem rootWords_nodup {width i j : ℕ} (hw : 0 < width) (hi : 0 < i) (hj : 0 < j)
    (shuffle : Bool) (hd : shuffle = true → i ∣ j ∨ j ∣ i) :
    (rootWords width i j shuffle).Nodup := by
  unfold rootWords
  apply List.Nodup.map_on _ ((patternTable_last_nodup width i).product
    (patternTable_last_nodup width j))
  intro a ha b hb he
  rw [List.mem_product] at ha hb
  have recover (inputs : List ℕ × List ℕ)
      (hl : inputs.1 ∈ (patternTable width i)[i]!)
      (hr : inputs.2 ∈ (patternTable width j)[j]!) :=
    canonicalRoot_children hw hi hj shuffle hd
      ((mem_patternTable hw i hi _).mp hl) ((mem_patternTable hw j hj _).mp hr)
  have ea := recover a ha.1 ha.2
  have eb := recover b hb.1 hb.2
  dsimp only at ea eb he
  rw [he] at ea
  exact Prod.ext (ea.1.symm.trans eb.1) (ea.2.symm.trans eb.2)

/-- Count common words by checking the second root on each output of the first. -/
def rootOverlap (width i j k l : ℕ) (first second : Bool) : List (List ℕ) :=
  (rootWords width i j first).filter (rootAccepted width k l second)

theorem rootOverlap_length {width i j k l : ℕ} (hw : 0 < width)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (first second : Bool) (hfirst : first = true → i ∣ j ∨ j ∣ i)
    (hsecond : second = true → k ∣ l ∨ l ∣ k) :
    ((↑(rootWords width i j first).toFinset : Set (List ℕ)) ∩
      ↑(rootWords width k l second).toFinset).encard =
        ((rootOverlap width i j k l first second).length : ℕ∞) := by
  let common := rootOverlap width i j k l first second
  have he : (↑common.toFinset : Set (List ℕ)) =
      (↑(rootWords width i j first).toFinset : Set (List ℕ)) ∩
        ↑(rootWords width k l second).toFinset := by
    ext word
    simp only [common, rootOverlap, Finset.mem_coe, List.mem_toFinset,
      List.mem_filter, Set.mem_inter_iff, rootAccepted_spec hw hk hl, ← mem_rootWords hw hk hl]
    exact and_congr_right fun _ => and_iff_right hsecond
  rw [← he, Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup]
  exact (rootWords_nodup hw hi hj first hfirst).filter _

end A394819
