import FaroPackedPairCoverage
import FaroEightSplitCount

namespace A394819

/-- Bound each fiber and require a known split key for any fiber above one. -/
def pairBucketSplitsSafe (allowed : List ℕ) (row : List PackedPair) : Bool :=
  row.all fun pair =>
    let count := row.countP fun other => other.2 == pair.2
    (count ≤ 2) && ((count ≤ 1) || allowed.contains pair.2)

theorem pairBucketSplitsSafe_spec (allowed : List ℕ) (row : List PackedPair) :
    pairBucketSplitsSafe allowed row = true ↔
      ∀ pair ∈ row, let count := (row.filter fun other => other.2 == pair.2).length
        count ≤ 2 ∧ (count ≤ 1 ∨ pair.2 ∈ allowed) := by
  simp only [pairBucketSplitsSafe, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.contains_iff_mem, List.countP_eq_length_filter]

def eightRotationKeys : List ℕ :=
  ((patternTable 6 5)[5]!).map fun body => packWord (canonical (rotationWord 6 5 6 7 body false))

private theorem packEight_inj {width : ℕ} (hw : 0 < width)
    {a b : List ℕ} (ha : a ∈ canonicalFullWords 8 width) (hb : b ∈ canonicalFullWords 8 width)
    (he : packWord a = packWord b) : a = b :=
  packWord_injective_of_length
    (fun _ h => (generated_label_lt hw ha.1.1 h).trans_le (by decide : 8 ≤ 16))
    (fun _ h => (generated_label_lt hw hb.1.1 h).trans_le (by decide : 8 ≤ 16))
    ((fullLabelWords_length hw ha.1).trans (fullLabelWords_length hw hb.1).symm) he

theorem eightRotationKeys_sound {a : List ℕ} (ha : a ∈ canonicalFullWords 8 6)
    (hm : packWord a ∈ eightRotationKeys) : a ∈ eightBlockRotationImage := by
  obtain ⟨body, hbody, he⟩ := List.mem_map.mp hm
  have hbody' := (mem_patternTable (by decide : 0 < 6) 5 (by decide) body).mp hbody
  have h := widthSixEightBlockRotation_two_neighbors hbody'
  obtain ⟨b, _, _, hab, _⟩ := h
  have hrot := (hab.full (by decide) (by decide)).1
  exact ⟨body, hbody', packEight_inj (by decide) hrot ha he⟩

/-- An overapproximation suffices. Each native fiber injects into its covered bucket. -/
theorem eightBlock_splitConditions_of_buckets {modulus : ℕ} (hm : 0 < modulus)
    (buckets : Array (List PackedPair)) (allowed : List ℕ) (hallowed : allowed = eightRotationKeys)
    (hrows : ∀ bucket < modulus, pairBucketSplitsSafe allowed buckets[bucket]! = true)
    (hcover : ∀ key ∈ (packedPairTable 7 6 8)[8]!, key ∈ buckets[key.2 % modulus]!) :
    (∀ a, (pairedNeighbors 6 7 8 a).length ≤ 2) ∧
    (∀ a b c, b ≠ c → PairedPatterns 6 7 8 (a,b) →
      PairedPatterns 6 7 8 (a,c) → a ∈ eightBlockRotationImage) := by
  have hit (a b : List ℕ) (hp : PairedPatterns 6 7 8 (a,b)) :
      (packWord b, packWord a) ∈ buckets[packWord a % modulus]! := by
    apply hcover (packWord b, packWord a)
    exact (mem_packedPairTable (by decide : 0 < 7) (by decide : 0 < 6) 8 (by decide)
      (by decide) _).mpr ⟨(b,a), hp.swap, rfl⟩
  have fiber (a : List ℕ) (b : List ℕ) (hab : PairedPatterns 6 7 8 (a,b)) :
      let row := buckets[packWord a % modulus]!
      let selected := row.filter fun key => key.2 == packWord a
      selected.length ≤ 2 ∧ (selected.length ≤ 1 ∨ packWord a ∈ allowed) := by
    exact (pairBucketSplitsSafe_spec allowed _).mp (hrows _ (Nat.mod_lt _ hm)) _
      (hit a b hab)
  constructor
  · intro a
    let neighbors := pairedNeighbors 6 7 8 a
    by_cases hnil : neighbors = []
    · change neighbors.length ≤ 2
      simp [hnil]
    · obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil neighbors hnil
      have hab := (mem_pairedNeighbors 6 7 8 a b).mp hb
      let selected := (buckets[packWord a % modulus]!).filter fun key => key.2 == packWord a
      have hcap : selected.length ≤ 2 := (fiber a b hab).1
      have hinj : neighbors.toFinset.card ≤ selected.toFinset.card := by
        apply Finset.card_le_card_of_injOn (fun b => (packWord b, packWord a))
        · intro word hword
          have hp := (mem_pairedNeighbors 6 7 8 a word).mp (List.mem_toFinset.mp hword)
          exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hit a word hp, by simp⟩)
        · intro x hx y hy he
          have hp := (mem_pairedNeighbors 6 7 8 a x).mp (List.mem_toFinset.mp hx)
          have hq := (mem_pairedNeighbors 6 7 8 a y).mp (List.mem_toFinset.mp hy)
          exact packEight_inj (by decide) (hp.full (by decide) (by decide)).2
            (hq.full (by decide) (by decide)).2 (congrArg Prod.fst he)
      rw [List.toFinset_card_of_nodup (pairedNeighbors_nodup 6 7 8 a)] at hinj
      exact hinj.trans ((List.toFinset_card_le selected).trans hcap)
  · intro a b c hne hab hac
    have he : (packWord b, packWord a) ≠ (packWord c, packWord a) := by
      intro h
      exact hne (packEight_inj (by decide) (hab.full (by decide) (by decide)).2
        (hac.full (by decide) (by decide)).2 (congrArg Prod.fst h))
    let selected := (buckets[packWord a % modulus]!).filter fun key => key.2 == packWord a
    have hcount : 1 < selected.toFinset.card := Finset.one_lt_card.mpr
      ⟨_, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hit a b hab, by simp⟩),
       _, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hit a c hac, by simp⟩), he⟩
    have hl : 1 < selected.length := hcount.trans_le (List.toFinset_card_le selected)
    have hkey := ((fiber a b hab).2).resolve_left (not_le_of_gt hl)
    exact eightRotationKeys_sound (hab.full (by decide) (by decide)).1 (hallowed ▸ hkey)

theorem eightBlock_count_difference_of_bucket_covers {modulus : ℕ} (hm : 0 < modulus)
    (forward reverse : Array (List PackedPair)) (allowed : List ℕ) (hallowed : allowed = eightRotationKeys)
    (hf_sorted : ∀ bucket < modulus, rightKeysIncreasing forward[bucket]! = true)
    (hr_safe : ∀ bucket < modulus, pairBucketSplitsSafe allowed reverse[bucket]! = true)
    (hf : ∀ key ∈ (packedPairTable 6 7 8)[8]!, key ∈ forward[key.2 % modulus]!)
    (hr : ∀ key ∈ (packedPairTable 7 6 8)[8]!, key ∈ reverse[key.2 % modulus]!) :
    patternCount 8 7 = patternCount 8 6 + 86 := by
  have hu := packedPairTable_rightUnique_of_buckets (by decide : 0 < 6) (by decide : 0 < 7)
    (by decide : 0 < 8) (by decide) hm forward hf_sorted hf
  obtain ⟨hc, hs⟩ := eightBlock_splitConditions_of_buckets hm reverse allowed hallowed hr_safe hr
  exact eightBlock_count_difference_of_splits hu hc hs

end A394819
