import SymbolicNodeLookup
open OMA.S_oeis_a383586

theorem packedDagLookup_lt (i : ℕ) (node : AffineMemoNode)
    (present : packedDagLookup i = some node) : i < 3398 := by
  unfold packedDagLookup at present
  cases h : packedDagBlocks[i / 32]? with
  | none => simp [h] at present
  | some block =>
    have outer := (Array.getElem?_eq_some_iff.mp h).1
    have size : packedDagBlocks.size = 107 := by decide +kernel
    rw [size] at outer
    by_cases earlier : i / 32 < 106
    · omega
    · have last : i / 32 = 106 := by omega
      rw [last] at h
      have lastSize : Option.map Array.size packedDagBlocks[106]? = some 6 := by decide +kernel
      rw [h] at lastSize
      have length : block.size = 6 := Option.some.inj lastSize
      cases inner : block[i % 32]? with
      | none => simp [h, last, inner] at present
      | some code =>
        have offset := (Array.getElem?_eq_some_iff.mp inner).1
        rw [length] at offset
        omega

theorem packedDagBatch_sound (start count i : ℕ) (node : AffineMemoNode)
    (checked : (List.range' start count).all (fun index =>
      (packedDagLookup index).any (affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup)) = true)
    (lo : start ≤ i) (hi : i < start + count)
    (present : packedDagLookup i = some node) :
    affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup node = true := by
  have found := List.all_eq_true.mp checked i (List.mem_range'_1.mpr ⟨lo, hi⟩)
  simpa [present] using found
