import FaroPairedRoots
import FaroPackedTableProof

namespace A394819

attribute [local instance] lexOrd

abbrev PackedPair := ℕ × ℕ

def packPair (words : WordPair) : PackedPair := (packWord words.1, packWord words.2)

def packedPairJoin (width width' i j : ℕ) (left right : PackedPair) : List PackedPair :=
  (packedJoin width i j left.1 right.1).zip (packedJoin width' i j left.2 right.2)

theorem packedPairJoin_eq {width width' i j : ℕ} (hw : 0 < width) (hw' : 0 < width')
    (hb : i+j ≤ 16) {left right : WordPair} (hl : PairedPatterns width width' i left)
    (hr : PairedPatterns width width' j right) :
    packedPairJoin width width' i j (packPair left) (packPair right) =
      (joinPatternPairs i j left right).map packPair := by
  have ⟨hll, hlr⟩ := hl.full hw hw'
  have ⟨hrl, hrr⟩ := hr.full hw hw'
  unfold packedPairJoin
  simp only [packPair, packedJoin_of_full hw hl.positive hr.positive hb hll hrl,
    packedJoin_of_full hw' hl.positive hr.positive hb hlr hrr, joinPatternPairs, List.zip_map]
  rfl

def packedPairCandidates (width width' n : ℕ) (rows : Array (List PackedPair)) : List PackedPair :=
  (List.range (n+1)).flatMap fun k =>
    let i := k+1
    let j := n+2-i
    rows[i]!.flatMap fun left =>
      rows[j]!.flatMap fun right => packedPairJoin width width' i j left right

def collectPackedPairs (keys : List PackedPair) : List PackedPair :=
  (keys.foldl (fun (seen : Std.TreeSet PackedPair) key => seen.insert key) {}).toList

theorem mem_collectPackedPairs (keys : List PackedPair) (key : PackedPair) :
    key ∈ collectPackedPairs keys ↔ key ∈ keys := by
  have h (rest : List PackedPair) (seen : Std.TreeSet PackedPair) :
      key ∈ rest.foldl (fun s k => s.insert k) seen ↔ key ∈ seen ∨ key ∈ rest := by
    induction rest generalizing seen with
    | nil => simp
    | cons head tail ih =>
      rw [List.foldl_cons, ih, Std.TreeSet.mem_insert]
      simp only [List.mem_cons, Std.LawfulEqCmp.compare_eq_iff_eq, eq_comm (a := head)]
      tauto
  simp [collectPackedPairs, Std.TreeSet.mem_toList, h]

def packedPairTable (width width' : ℕ) : ℕ → Array (List PackedPair)
  | 0 => #[[]]
  | 1 => #[[], [(0,0)]]
  | n+2 =>
    let rows := packedPairTable width width' (n+1)
    rows.push (collectPackedPairs (packedPairCandidates width width' n rows))

theorem packedPairTable_size (width width' n : ℕ) :
    (packedPairTable width width' n).size = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n => simp only [packedPairTable.eq_3, Array.size_push, ih]

theorem packedPairTable_entry (width width' n j : ℕ) (hj : j ≤ n) :
    (packedPairTable width width' n)[j]! = (packedPairTable width width' j)[j]! := by
  induction n with
  | zero =>
    have : j = 0 := by omega
    subst j
    rfl
  | succ n ih =>
    by_cases h : j = n+1
    · subst j
      rfl
    · have hj' : j ≤ n := by omega
      apply Eq.trans _ (ih hj')
      cases n with
      | zero =>
        have : j = 0 := by omega
        subst j
        rfl
      | succ n =>
        have hlt : j < (packedPairTable width width' (n+1)).size := by
          rw [packedPairTable_size]
          omega
        simp only [getElem!_def]
        rw [packedPairTable.eq_3, Array.getElem?_push_lt hlt,
          getElem?_pos (packedPairTable width width' (n+1)) j hlt]

theorem packedPairTable_last (width width' n : ℕ) :
    (packedPairTable width width' (n+2))[n+2]! =
      collectPackedPairs (packedPairCandidates width width' n (packedPairTable width width' (n+1))) := by
  rw [packedPairTable.eq_3]
  simp only [getElem!_def, Array.getElem?_push, packedPairTable_size, if_true]

theorem mem_packedPairTable {width width' : ℕ} (hw : 0 < width) (hw' : 0 < width')
    (n : ℕ) (hn : 0 < n) (hb : n ≤ 16) (key : PackedPair) :
    key ∈ (packedPairTable width width' n)[n]! ↔
      ∃ pair, PairedPatterns width width' n pair ∧ packPair pair = key := by
  induction n using Nat.strong_induction_on generalizing key with
  | h n ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero =>
        change key ∈ [(0,0)] ↔ _
        have hkey : packPair (List.replicate width 0, List.replicate width' 0) = (0,0) := by
          simp [packPair, packWord_replicate_zero]
        constructor
        · intro h
          exact ⟨_, .block, hkey.trans (List.mem_singleton.mp h).symm⟩
        · rintro ⟨pair, hp, rfl⟩
          rcases hp.decompose with ⟨_, rfl⟩ | ⟨i,j,hi,hj,he,_⟩
          · exact List.mem_singleton.mpr hkey
          · omega
      | succ n =>
        rw [packedPairTable_last, mem_collectPackedPairs]
        simp only [packedPairCandidates, List.mem_flatMap, List.mem_range]
        constructor
        · rintro ⟨k,hk,l,hl,r,hr,hkey⟩
          let i := k+1
          let j := n+2-i
          have hi : 0 < i := by dsimp [i]; omega
          have hj : 0 < j := by dsimp [i,j]; omega
          have he : i+j = n+2 := by dsimp [i,j]; omega
          change l ∈ (packedPairTable width width' (n+1))[i]! at hl
          change r ∈ (packedPairTable width width' (n+1))[j]! at hr
          change key ∈ packedPairJoin width width' i j l r at hkey
          rw [packedPairTable_entry width width' (n+1) i (by omega)] at hl
          rw [packedPairTable_entry width width' (n+1) j (by omega)] at hr
          obtain ⟨left,hleft,rfl⟩ := (ih i (by omega) hi (by omega) l).mp hl
          obtain ⟨right,hright,rfl⟩ := (ih j (by omega) hj (by omega) r).mp hr
          rw [packedPairJoin_eq hw hw' (by omega) hleft hright] at hkey
          obtain ⟨pair,hp,rfl⟩ := List.mem_map.mp hkey
          exact ⟨pair, he ▸ PairedPatterns.join hleft hright hp, rfl⟩
        · rintro ⟨pair,hp,rfl⟩
          rcases hp.decompose with ⟨he,_⟩ | ⟨i,j,hi,hj,he,left,right,hl,hr,hm⟩
          · omega
          have hleft : i-1+1 = i := by omega
          have hright : n+2-i = j := by omega
          refine ⟨i-1, by omega, packPair left, ?_, packPair right, ?_, ?_⟩
          · rw [hleft, packedPairTable_entry width width' (n+1) i (by omega)]
            exact (ih i (by omega) hi (by omega) _).mpr ⟨left,hl,rfl⟩
          · rw [hleft, hright, packedPairTable_entry width width' (n+1) j (by omega)]
            exact (ih j (by omega) hj (by omega) _).mpr ⟨right,hr,rfl⟩
          · rw [hleft, hright, packedPairJoin_eq hw hw' (by omega) hl hr]
            exact List.mem_map_of_mem hm

theorem packedPairTable_nodup (width width' n : ℕ) :
    ((packedPairTable width width' n)[n]!).Nodup := by
  cases n with
  | zero => simp [packedPairTable]
  | succ n =>
    cases n with
    | zero => simp [packedPairTable]
    | succ n =>
      rw [packedPairTable_last, collectPackedPairs]
      exact Std.TreeSet.distinct_toList.imp (fun h he => h (by simp [he]))

/-- A verified cover with unique right keys suffices, even if its order differs. -/
theorem packedPairTable_rightUnique_of_cover {width width' n : ℕ}
    (hw : 0 < width) (hw' : 0 < width') (hn : 0 < n) (hb : n ≤ 16)
    (row : List PackedPair) (hrow : row.Nodup) (hproj : (row.map Prod.snd).Nodup)
    (hcover : ∀ key ∈ (packedPairTable width width' n)[n]!, key ∈ row) :
    PairedRightUnique width width' n := by
  have hinj := (List.nodup_map_iff_inj_on (f := Prod.snd)
    hrow).mp hproj
  intro a b c ha hbc
  have hp (pair : WordPair) (h : PairedPatterns width width' n pair) :
      packPair pair ∈ row := hcover _ ((mem_packedPairTable hw hw' n hn hb _).mpr ⟨pair, h, rfl⟩)
  have he := congrArg Prod.fst (hinj _ (hp (a,c) ha) _ (hp (b,c) hbc) rfl)
  have hf := (ha.full hw hw').1
  have hg := (hbc.full hw hw').1
  exact packWord_injective_of_length
    (fun _ hm => (generated_label_lt hw hf.1.1 hm).trans_le hb)
    (fun _ hm => (generated_label_lt hw hg.1.1 hm).trans_le hb)
    ((fullLabelWords_length hw hf.1).trans (fullLabelWords_length hw hg.1).symm) he

/-- Reuse certified child rows and check coverage of the final candidates before deduplication. -/
theorem packedPairTable_rightUnique_of_candidate_cover {width width' n : ℕ}
    (hw : 0 < width) (hw' : 0 < width') (hb : n+2 ≤ 16)
    (previous : Array (List PackedPair))
    (hprevious : ∀ (i : ℕ) (key : PackedPair), key ∈ (packedPairTable width width' (n+1))[i]! ↔ key ∈ previous[i]!)
    (row : List PackedPair) (hrow : row.Nodup) (hproj : (row.map Prod.snd).Nodup)
    (hcover : ∀ key ∈ packedPairCandidates width width' n previous, key ∈ row) :
    PairedRightUnique width width' (n+2) := by
  apply packedPairTable_rightUnique_of_cover hw hw' (by omega) hb row hrow hproj
  intro key hk
  rw [packedPairTable_last, mem_collectPackedPairs] at hk
  simp only [packedPairCandidates, List.mem_flatMap, List.mem_range] at hk
  obtain ⟨k, hk, left, hl, right, hr, hm⟩ := hk
  apply hcover key
  simp only [packedPairCandidates, List.mem_flatMap, List.mem_range]
  exact ⟨k, hk, left, (hprevious _ _).mp hl, right, (hprevious _ _).mp hr, hm⟩

/-- The numerical right-projection check implies uniqueness of full paired words. -/
theorem packedPairTable_rightUnique {width width' n : ℕ}
    (hw : 0 < width) (hw' : 0 < width') (hn : 0 < n) (hb : n ≤ 16)
    (hcount : let row := (packedPairTable width width' n)[n]!
      (collectKeys (row.map Prod.snd)).toList.length = row.length) :
    PairedRightUnique width width' n := by
  let row := (packedPairTable width width' n)[n]!
  let projection := row.map Prod.snd
  have hset : (collectKeys projection).toList.toFinset = projection.toFinset := by
    ext key
    simp only [List.mem_toFinset, mem_collectKeys]
  have hproj : projection.Nodup := by
    apply (Multiset.toFinset_card_eq_card_iff_nodup (m := (projection : Multiset ℕ))).mp
    change projection.toFinset.card = projection.length
    have hnd : (collectKeys projection).toList.Nodup :=
      Std.TreeSet.distinct_toList.imp (fun h he => h (by simp [he]))
    rw [← hset, List.toFinset_card_of_nodup hnd, List.length_map]
    exact hcount
  exact packedPairTable_rightUnique_of_cover hw hw' hn hb row
    (packedPairTable_nodup width width' n) hproj (fun _ h => h)

end A394819
