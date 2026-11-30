import FaroEightSplitBuckets

namespace A394819

/-- A reference identifies a bucket and a slot in the forward table. -/
def readSwappedPair (stride : ℕ) (forward : Array (List PackedPair)) (ref : ℕ) : PackedPair :=
  ((forward[ref / stride]!)[ref % stride]!).swap

def reindexedPairBuckets (stride : ℕ) (forward : Array (List PackedPair))
    (references : Array (List ℕ)) : Array (List PackedPair) :=
  references.map (List.map (readSwappedPair stride forward))

theorem reindexedPairBuckets_entry (stride : ℕ) (forward : Array (List PackedPair))
    (references : Array (List ℕ)) (b : ℕ) :
    (reindexedPairBuckets stride forward references)[b]! =
      references[b]!.map (readSwappedPair stride forward) := by
  simp only [reindexedPairBuckets, getElem!_def, Array.getElem?_map]
  cases references[b]? <;> rfl

/-- Each forward entry has its reference in the bucket selected by its first key. -/
def pairReindexCovered (modulus stride source : ℕ) (forward : Array (List PackedPair))
    (references : Array (List ℕ)) : Bool :=
  let row := forward[source]!
  (List.range row.length).all fun slot =>
    (references[(row[slot]!).1 % modulus]!).contains (stride*source+slot)

theorem mem_reindexedPairBuckets_of_covered {modulus stride source : ℕ}
    (hs : 0 < stride) (forward : Array (List PackedPair)) (references : Array (List ℕ))
    (hlen : (forward[source]!).length ≤ stride)
    (h : pairReindexCovered modulus stride source forward references = true)
    (key : PackedPair) (hk : key ∈ forward[source]!) :
    key.swap ∈ (reindexedPairBuckets stride forward references)[key.1 % modulus]! := by
  obtain ⟨slot, hslot, he⟩ := List.mem_iff_getElem.mp hk
  have hkey : (forward[source]!)[slot]! = key :=
    (getElem!_pos (forward[source]!) slot hslot).trans he
  have href := (List.all_eq_true.mp h) slot (List.mem_range.mpr hslot)
  simp only [hkey, List.contains_iff_mem] at href
  rw [reindexedPairBuckets_entry]
  apply List.mem_map.mpr
  refine ⟨stride*source+slot, href, ?_⟩
  have hlow : slot < stride := hslot.trans_le hlen
  unfold readSwappedPair
  rw [Nat.mul_add_div hs, Nat.div_eq_of_lt hlow, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hlow, hkey]

/-- The native paired relation is symmetric, so a forward cover gives a reverse cover. -/
theorem packedPairTable_reverse_cover_of_reindex {width width' n modulus stride : ℕ}
    (hw : 0 < width) (hw' : 0 < width') (hn : 0 < n) (hb : n ≤ 16)
    (hm : 0 < modulus) (hs : 0 < stride)
    (forward : Array (List PackedPair)) (references : Array (List ℕ))
    (hlen : ∀ source < modulus, (forward[source]!).length ≤ stride)
    (hreindex : ∀ source < modulus,
      pairReindexCovered modulus stride source forward references = true)
    (hcover : ∀ key ∈ (packedPairTable width width' n)[n]!,
      key ∈ forward[key.2 % modulus]!) :
    ∀ key ∈ (packedPairTable width' width n)[n]!,
      key ∈ (reindexedPairBuckets stride forward references)[key.2 % modulus]! := by
  intro key hk
  obtain ⟨pair, hp, rfl⟩ := (mem_packedPairTable hw' hw n hn hb key).mp hk
  have hf := (mem_packedPairTable hw hw' n hn hb (packPair pair.swap)).mpr ⟨_,hp.swap,rfl⟩
  have hidx := Nat.mod_lt (packPair pair.swap).2 hm
  have hr := mem_reindexedPairBuckets_of_covered hs forward references (hlen _ hidx)
    (hreindex _ hidx) _ (hcover _ hf)
  cases pair
  exact hr

theorem eightBlock_count_difference_of_reindex {modulus stride : ℕ}
    (hm : 0 < modulus) (hs : 0 < stride)
    (forward : Array (List PackedPair)) (references : Array (List ℕ))
    (allowed : List ℕ) (hallowed : allowed = eightRotationKeys)
    (hlen : ∀ source < modulus, (forward[source]!).length ≤ stride)
    (hreindex : ∀ source < modulus,
      pairReindexCovered modulus stride source forward references = true)
    (hf_sorted : ∀ bucket < modulus, rightKeysIncreasing forward[bucket]! = true)
    (hr_safe : ∀ bucket < modulus,
      pairBucketSplitsSafe allowed (reindexedPairBuckets stride forward references)[bucket]! = true)
    (hf : ∀ key ∈ (packedPairTable 6 7 8)[8]!, key ∈ forward[key.2 % modulus]!) :
    patternCount 8 7 = patternCount 8 6 + 86 := by
  apply eightBlock_count_difference_of_bucket_covers hm forward _ allowed hallowed
    hf_sorted hr_safe hf
  exact packedPairTable_reverse_cover_of_reindex (by decide) (by decide) (by decide)
    (by decide) hm hs forward references hlen hreindex hf

end A394819
