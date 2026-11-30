import FaroPackedPaired

namespace A394819

/-- Only the target's matching residue bucket is searched for each candidate pair. -/
def pairChunkCovered (width width' i j modulus : ℕ) (lefts rights : List PackedPair)
    (buckets : Array (List PackedPair)) : Bool :=
  lefts.all fun left => rights.all fun right => (packedPairJoin width width' i j left right).all
    fun key => (buckets[key.2 % modulus]!).contains key

theorem pairChunkCovered_spec (width width' i j modulus : ℕ) (lefts rights : List PackedPair)
    (buckets : Array (List PackedPair)) :
    pairChunkCovered width width' i j modulus lefts rights buckets = true ↔
      ∀ left ∈ lefts, ∀ right ∈ rights, ∀ key ∈ packedPairJoin width width' i j left right,
        key ∈ buckets[key.2 % modulus]! := by
  simp only [pairChunkCovered, List.all_eq_true, List.contains_iff_mem]

/-- Strict increase of the projected keys is a linear-time uniqueness certificate. -/
def rightKeysIncreasing : List PackedPair → Bool
  | first :: second :: rest =>
    decide (first.2 < second.2) && rightKeysIncreasing (second :: rest)
  | _ => true

theorem rightKeysIncreasing_nodup (row : List PackedPair) (h : rightKeysIncreasing row = true) :
    (row.map Prod.snd).Nodup := by
  have hchain : (row.map Prod.snd).IsChain (· < ·) := by
    induction row using List.twoStepInduction with
    | nil => exact .nil
    | singleton => exact .singleton _
    | cons_cons first second rest _ ih =>
      simp only [rightKeysIncreasing, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [List.map_cons, List.isChain_cons_cons]
      exact ⟨h.1, ih second h.2⟩
  exact hchain.sortedLT.nodup

/-- A cover of the two child rows at each split covers all native paired outputs. -/
theorem packedPairTable_mem_bucket_of_chunks (width width' n modulus : ℕ)
    (chunks : Array (List (List PackedPair))) (buckets : Array (List PackedPair))
    (hprevious : ∀ (i : ℕ) (key : PackedPair),
      key ∈ (packedPairTable width width' (n+1))[i]! → key ∈ (chunks[i]!).flatten)
    (hchecks : ∀ k < n+1, ∀ lefts ∈ chunks[k+1]!, ∀ rights ∈ chunks[n+2-(k+1)]!,
      pairChunkCovered width width' (k+1) (n+2-(k+1)) modulus lefts rights buckets = true)
    (key : PackedPair) (hk : key ∈ (packedPairTable width width' (n+2))[n+2]!) :
    key ∈ buckets[key.2 % modulus]! := by
  rw [packedPairTable_last, mem_collectPackedPairs] at hk
  simp only [packedPairCandidates, List.mem_flatMap, List.mem_range] at hk
  obtain ⟨k, hk, left, hl, right, hr, hm⟩ := hk
  obtain ⟨lefts, hls, hlm⟩ := List.mem_flatten.mp (hprevious _ _ hl)
  obtain ⟨rights, hrs, hrm⟩ := List.mem_flatten.mp (hprevious _ _ hr)
  exact (pairChunkCovered_spec width width' (k+1) (n+2-(k+1)) modulus lefts rights buckets).mp
    (hchecks k hk lefts hls rights hrs) left hlm right hrm key hm

/-- A checkpoint can reuse its nonempty buckets as source chunks. -/
def pairBucketChunks (bound : ℕ) (buckets : ℕ → Array (List PackedPair)) :
    Array (List (List PackedPair)) :=
  ((List.range (bound+1)).map fun i => (buckets i).toList.filter fun row => !row.isEmpty).toArray

theorem mem_pairBucketChunks (bound i : ℕ) (hi : i ≤ bound)
    (buckets : ℕ → Array (List PackedPair)) (b : ℕ) (key : PackedPair)
    (hm : key ∈ (buckets i)[b]!) :
    key ∈ ((pairBucketChunks bound buckets)[i]!).flatten := by
  have hi' : i < (pairBucketChunks bound buckets).size := by
    simpa [pairBucketChunks] using (show i < bound+1 by omega)
  rw [getElem!_pos (pairBucketChunks bound buckets) i hi']
  have he : (pairBucketChunks bound buckets)[i] =
      (buckets i).toList.filter fun row => !row.isEmpty := by
    simp [pairBucketChunks]
  rw [he]
  have hp : b < (buckets i).size := by
    by_contra h
    rw [getElem!_neg (buckets i) b h] at hm
    exact List.not_mem_nil hm
  rw [getElem!_pos (buckets i) b hp] at hm
  apply List.mem_flatten.mpr
  refine ⟨(buckets i)[b], List.mem_filter.mpr ⟨Array.getElem_mem_toList hp, ?_⟩, hm⟩
  simpa using (List.ne_nil_of_mem hm)

def pairSplitCovered (width width' i j modulus : ℕ) (chunks : Array (List (List PackedPair)))
    (buckets : Array (List PackedPair)) : Bool :=
  (chunks[i]!).all fun lefts => (chunks[j]!).all fun rights =>
    pairChunkCovered width width' i j modulus lefts rights buckets

def pairRowCovered (width width' n modulus : ℕ) (chunks : Array (List (List PackedPair)))
    (buckets : Array (List PackedPair)) : Bool :=
  (List.range (n+1)).all fun k =>
    pairSplitCovered width width' (k+1) (n+2-(k+1)) modulus chunks buckets

theorem pairRowCovered_of_splits (width width' n modulus : ℕ)
    (chunks : Array (List (List PackedPair))) (buckets : Array (List PackedPair))
    (h : ∀ k < n+1,
      pairSplitCovered width width' (k+1) (n+2-(k+1)) modulus chunks buckets = true) :
    pairRowCovered width width' n modulus chunks buckets = true := by
  simp only [pairRowCovered, List.all_eq_true, List.mem_range]
  exact h

theorem pairRowCovered_spec (width width' n modulus : ℕ)
    (chunks : Array (List (List PackedPair))) (buckets : Array (List PackedPair)) :
    pairRowCovered width width' n modulus chunks buckets = true ↔
      ∀ k < n+1, ∀ lefts ∈ chunks[k+1]!, ∀ rights ∈ chunks[n+2-(k+1)]!,
        pairChunkCovered width width' (k+1) (n+2-(k+1)) modulus lefts rights buckets = true := by
  simp only [pairRowCovered, pairSplitCovered, List.all_eq_true, List.mem_range]

/-- Certify a prefix by checking each row against its own proposed buckets. -/
theorem packedPairTable_bucket_checkpoint (width width' modulus bound : ℕ)
    (chunks : Array (List (List PackedPair))) (buckets : ℕ → Array (List PackedPair))
    (hbase : (0,0) ∈ (buckets 1)[0]!)
    (hlink : ∀ i ≤ bound, ∀ key : PackedPair,
      key ∈ (buckets i)[key.2 % modulus]! → key ∈ (chunks[i]!).flatten)
    (hchecks : ∀ n, n+2 ≤ bound → ∀ k < n+1,
      ∀ lefts ∈ chunks[k+1]!, ∀ rights ∈ chunks[n+2-(k+1)]!,
        pairChunkCovered width width' (k+1) (n+2-(k+1)) modulus lefts rights
          (buckets (n+2)) = true) :
    ∀ i ≤ bound, ∀ key ∈ (packedPairTable width width' i)[i]!,
      key ∈ (buckets i)[key.2 % modulus]! := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hb key hm
    cases i with
    | zero =>
      change key ∈ [] at hm
      simp at hm
    | succ i =>
      cases i with
      | zero =>
        change key ∈ [(0,0)] at hm
        rw [List.mem_singleton] at hm
        subst key
        simpa using hbase
      | succ n =>
        apply packedPairTable_mem_bucket_of_chunks width width' n modulus chunks
          (buckets (n+2)) _ (hchecks n hb) key hm
        intro child key hm
        by_cases hc : child ≤ n+1
        · rw [packedPairTable_entry width width' (n+1) child hc] at hm
          exact hlink child (by omega) key (ih child (by omega) (by omega) key hm)
        · have hout : ¬ child < (packedPairTable width width' (n+1)).size := by
            rw [packedPairTable_size]
            omega
          rw [getElem!_neg _ child hout] at hm
          exact False.elim (List.not_mem_nil hm)

/-- Each candidate's right key selects its bucket, so uniqueness is local to that bucket. -/
theorem packedPairTable_rightUnique_of_buckets {width width' n modulus : ℕ}
    (hw : 0 < width) (hw' : 0 < width') (hn : 0 < n) (hb : n ≤ 16) (hm : 0 < modulus)
    (buckets : Array (List PackedPair))
    (hrows : ∀ b < modulus, rightKeysIncreasing buckets[b]! = true)
    (hcover : ∀ key ∈ (packedPairTable width width' n)[n]!, key ∈ buckets[key.2 % modulus]!) :
    PairedRightUnique width width' n := by
  intro a b c ha hc
  have mem (pair : WordPair) (h : PairedPatterns width width' n pair) :
      packPair pair ∈ buckets[(packPair pair).2 % modulus]! :=
    hcover _ ((mem_packedPairTable hw hw' n hn hb _).mpr ⟨pair, h, rfl⟩)
  have hnd := rightKeysIncreasing_nodup _ (hrows (packWord c % modulus) (Nat.mod_lt _ hm))
  have hinj := (List.nodup_map_iff_inj_on (f := Prod.snd) (hnd.of_map Prod.snd)).mp hnd
  have he := congrArg Prod.fst (hinj _ (mem (a,c) ha) _ (mem (b,c) hc) rfl)
  have hx := (ha.full hw hw').1
  have hy := (hc.full hw hw').1
  exact packWord_injective_of_length
    (fun _ h => (generated_label_lt hw hx.1.1 h).trans_le hb)
    (fun _ h => (generated_label_lt hw hy.1.1 h).trans_le hb)
    ((fullLabelWords_length hw hx.1).trans (fullLabelWords_length hw hy.1).symm) he

/-- A cover of the paired outputs covers the right projection. Its size can certify exactness. -/
theorem packedJoin_rightProjection_exact {width width' n modulus : ℕ}
    (hw : 0 < width) (hw' : 0 < width') (hn : 0 < n) (hb : n ≤ 16)
    (buckets : Array (List PackedPair)) (row : List ℕ)
    (hcover : ∀ pair ∈ (packedPairTable width width' n)[n]!,
      pair ∈ buckets[pair.2 % modulus]!)
    (hproj : ∀ key, ∀ pair ∈ buckets[key % modulus]!, pair.2 = key → key ∈ row)
    (hlen : row.length = packedJoinCount n width') :
    ∀ key, key ∈ (packedJoinTable width' n)[n]! ↔ key ∈ row := by
  let original := (packedJoinTable width' n)[n]!
  have hsubset : original.toFinset ⊆ row.toFinset := by
    intro key hm
    obtain ⟨word, hwmem, rfl⟩ :=
      (mem_packedJoinTable hw' n hn hb key).mp (List.mem_toFinset.mp hm)
    obtain ⟨other, hp⟩ := (pairedPatterns_right hw hw' word).mpr hwmem
    let pair := packPair (other,word)
    have hpair : pair ∈ (packedPairTable width width' n)[n]! :=
      (mem_packedPairTable hw hw' n hn hb pair).mpr ⟨_, hp, rfl⟩
    exact List.mem_toFinset.mpr (hproj _ pair (hcover pair hpair) rfl)
  have hcard : row.toFinset.card ≤ original.toFinset.card := by
    rw [List.toFinset_card_of_nodup (packedJoinTable_nodup width' n)]
    exact (List.toFinset_card_le row).trans_eq hlen
  have he := Finset.eq_of_subset_of_card_le hsubset hcard
  intro key
  simpa only [List.mem_toFinset] using Iff.of_eq (congrArg (fun s : Finset ℕ => key ∈ s) he)

end A394819
