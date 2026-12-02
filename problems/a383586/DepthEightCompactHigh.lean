namespace OMA.S_oeis_a383586

inductive EightPathCode where
  | leaf (delta : ℕ)
  | branch (left right : EightPathCode)

def readEightPathTree (bits : ℕ) : ℕ → ℕ → Option (EightPathCode × ℕ)
  | 0, _ => none
  | fuel + 1, cursor =>
    if bits.testBit cursor then
      some (.leaf ((bits >>> (cursor + 1)) % (2 ^ 34)), cursor + 35)
    else do
      let (left, next) ← readEightPathTree bits fuel (cursor + 1)
      let (right, endCursor) ← readEightPathTree bits fuel next
      pure (.branch left right, endCursor)

def readEightPathDelta (bits : ℕ) : EightPathCode → ℕ → ℕ × ℕ
  | .leaf delta, cursor => (delta, cursor)
  | .branch left right, cursor =>
    if bits.testBit cursor then readEightPathDelta bits right (cursor + 1)
    else readEightPathDelta bits left (cursor + 1)

def readEightPathKeys (bits : ℕ) (tree : EightPathCode) :
    ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, keys => keys.reverse
  | count + 1, cursor, previous, keys =>
    let (delta, next) := readEightPathDelta bits tree cursor
    let key := previous + delta
    readEightPathKeys bits tree count next key (key :: keys)

def decodeEightPathKeys (bits count : ℕ) : List ℕ :=
  match readEightPathTree bits 64 0 with
  | none => []
  | some (tree, cursor) => readEightPathKeys bits tree count cursor 0 []

-- A root with two leaves storing deltas 2 and 5, followed by codes 0, 1, 0.
example : decodeEightPathKeys
    (2 + 2 * 4 + 2^36 + 5 * 2^37 + 2^72) 3 = [2, 7, 9] := by decide +kernel

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

def eightDictionaryPairs (keys : List ℕ) : List (ℕ × Fin 4) :=
  keys.map fun key => (key / 4, ⟨key % 4, Nat.mod_lt _ (by decide)⟩)

def eightDictionaryRowCheck (a b : ℕ) (keys : List ℕ) : Bool :=
  inferredRowCoverSinglePass 2876 a b 8 (eightDictionaryPairs keys)

theorem eightDictionaryRow_sound (a b : ℕ) (keys : List ℕ)
    (row : (a, b) ∈ boundaryRows 2876)
    (index : Fin (boundaryRowWidth 2876 a b))
    (checked : eightDictionaryRowCheck a b keys = true) :
    canEmptyWithin 8 ![a, b, b + index.val, 2876 - a - b - (b + index.val)] :=
  inferredRowCoverSinglePass_sound 2876 a b 8 _ row index checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

def eightDictionaryBandCheck (lo hi : ℕ) (keys : ℕ → ℕ → List ℕ) : Bool :=
  (List.range' lo (hi + 1 - lo)).all fun a =>
    (List.range' a ((2876 - a) / 3 + 1 - a)).all fun b =>
      eightDictionaryRowCheck a b (keys a b)

theorem eightDictionaryBand_sound (lo hi : ℕ) (keys : ℕ → ℕ → List ℕ)
    (checked : eightDictionaryBandCheck lo hi keys = true) :
    boundaryRowsCovered 2876 8 lo hi := by
  intro a b ha hb row index
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 2876 a b).mp row
  have withinA : a ∈ List.range' lo (hi + 1 - lo) :=
    List.mem_range'_1.mpr ⟨ha, by omega⟩
  have withinB : b ∈ List.range' a ((2876 - a) / 3 + 1 - a) :=
    List.mem_range'_1.mpr ⟨ordered, by omega⟩
  exact eightDictionaryRow_sound a b _ row index
    (List.all_eq_true.mp (List.all_eq_true.mp checked a withinA) b withinB)

theorem eightDictionaryMinimum719 : boundaryRowsCovered 2876 8 719 719 :=
  eightDictionaryBand_sound 719 719 (fun _ _ => [5]) (by decide +kernel)

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

def packedEightPaths : ℕ := 0x9006ebce3f6dd65e7e9c61faeda6eaacac1798669f27147e107e7ae3a3f6f59930dd435515925105e528e000000079002c7aef2000008b84000041d6400000de8800000a4e200000470400000028400000f50800004da24000014e0800000ba480000048900000006e2000015a44000000204000000808000006004000e5a40800000900800006c8100000a000400000e68800001e94800017f8900000bcbc80005868b00001000100002e212000022c00e0000177e400063a204000008008000005e24000003c8800000458800001d510000069a0400000e6c800001f50800007ebb0000000a080002ae8f0000022d9000000ff6000000c17c000000058000000c0800000015802a74ef300000040080000b0110030c4ffe0

def eightPaths : List ℕ := decodeEightPathKeys packedEightPaths 61

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightPackedDictionaryBandSample : boundaryRowsCovered 2876 8 710 719 :=
  eightDictionaryBand_sound 710 719 (fun _ _ => eightPaths) (by decide +kernel)

end OMA.S_oeis_a383586
