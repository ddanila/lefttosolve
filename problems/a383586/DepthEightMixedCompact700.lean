namespace OMA.S_oeis_a383586

def eightRowCandidates (a : ℕ) (entry : EightDictionaryEntry) : List ℕ :=
  let limit := (2876 - a) / 3
  let offset := entry.first * a + entry.constant
  if entry.third = 0 then
    if entry.second = 0 then
      if offset = 0 then List.range' a (limit + 1 - a) else []
    else
      let b := -offset / entry.second
      if offset % entry.second = 0 ∧ (a : ℤ) ≤ b ∧ b ≤ (limit : ℤ) then [b.toNat] else []
  else
    let divisor := Int.gcd entry.second entry.third
    if offset % (divisor : ℤ) ≠ 0 then []
    else
      let stride := entry.third.natAbs / divisor
      let residue := (-offset / (divisor : ℤ)) * Int.gcdA entry.second entry.third
      let first := a + ((residue - (a : ℤ)) % (stride : ℤ)).toNat
      if first ≤ limit then
        (List.range' first ((limit - first) / stride + 1) stride).filter
          fun b => eightEntryMeetsRow a b entry
      else []

def eightPointInterval (a b packed offset : ℕ) : Option (ℕ × ℕ) :=
  if offset < boundaryRowWidth 2876 a b &&
      replaySevenTuple 8 a b (b + offset) (2876 - a - b - (b + offset)) packed then
    some (offset, offset)
  else none

theorem eightPointInterval_sound (a b packed offset i : ℕ) (p : ℕ × ℕ)
    (found : eightPointInterval a b packed offset = some p)
    (lo : p.1 ≤ i) (hi : i ≤ p.2) :
    canEmptyWithin 8 ![a, b, b + i, 2876 - a - b - (b + i)] := by
  unfold eightPointInterval at found
  split at found
  · rename_i checked
    have eq := Option.some.inj found
    subst p
    have eqIndex : i = offset := by simpa using Nat.le_antisymm hi lo
    subst i
    simp only [Bool.and_eq_true] at checked
    exact replaySevenPackedPours_sound _ _ _
      (by simpa only [replaySevenTuple_eq] using checked.2)
  · contradiction

end OMA.S_oeis_a383586
namespace OMA.S_oeis_a383586

def eightCandidateInterval (a b : ℕ) (entry : EightDictionaryEntry) : Option (ℕ × ℕ) :=
  if entry.third = 0 then
    (inferCheckedRowInterval 2876 a b 8 (entry.key / 4) (Fin.ofNat 4 entry.key)).map
      fun cert => (cert.low, cert.high)
  else
    let offset := entry.first * a + entry.second * b + entry.constant
    let c := -offset / entry.third
    if (b : ℤ) ≤ c then eightPointInterval a b (entry.key / 4) (c - b).toNat else none

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

theorem eightCandidateInterval_sound (a b : ℕ) (entry : EightDictionaryEntry)
    (row : (a, b) ∈ boundaryRows 2876)
    (index : Fin (boundaryRowWidth 2876 a b)) (p : ℕ × ℕ)
    (found : eightCandidateInterval a b entry = some p)
    (lo : p.1 ≤ index.val) (hi : index.val ≤ p.2) :
    canEmptyWithin 8 ![a, b, b + index.val, 2876 - a - b - (b + index.val)] := by
  unfold eightCandidateInterval at found
  split at found
  · cases h : inferCheckedRowInterval 2876 a b 8 (entry.key / 4) (Fin.ofNat 4 entry.key) with
    | none => rw [h] at found; simp only [Option.map_none, reduceCtorEq] at found
    | some cert =>
      simp only [h, Option.map_some, Option.some.injEq] at found
      subst p
      have valid := inferCheckedRowInterval_valid 2876 a b 8 _ _ cert h
      obtain ⟨_, rowBound⟩ := (mem_boundaryRows_iff 2876 a b).mp row
      have colBound := ((boundaryRowEquiv 2876 a b rowBound).symm index).property.2
      change a + b + 2 * (b + index.val) ≤ 2876 at colBound
      let moves := unpackPourMoves 8 cert.packed
      have reached := boundaryAffineInterval_sound 2876 a b (b + index.val)
        (b + cert.low) (b + cert.high) cert.emptyVessel moves valid (by omega) (by omega) (by omega)
      have lengthBound : moves.length ≤ 8 := unpackPourMoves_length 8 cert.packed
      have larger (n : ℕ) : canEmptyWithin (moves.length + n)
          ![a, b, b + index.val, 2876 - a - b - (b + index.val)] := by
        induction n with
        | zero => exact reached
        | succ n ih => exact canEmptyWithin_succ ih
      have full := larger (8 - moves.length)
      rwa [Nat.add_sub_of_le lengthBound] at full
  · dsimp only at found
    split at found
    · exact eightPointInterval_sound a b _ _ _ p found lo hi
    · simp only [reduceCtorEq] at found

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

def eightMixedRowCheck (a b : ℕ) (entries : List EightDictionaryEntry) : Bool :=
  let width := boundaryRowWidth 2876 a b
  decide (intervalCoverMask width (entries.filterMap (eightCandidateInterval a b)) =
    BitVec.allOnes width)

theorem eightMixedRow_sound (a b : ℕ) (entries : List EightDictionaryEntry)
    (row : (a, b) ∈ boundaryRows 2876)
    (index : Fin (boundaryRowWidth 2876 a b))
    (checked : eightMixedRowCheck a b entries = true) :
    canEmptyWithin 8 ![a, b, b + index.val, 2876 - a - b - (b + index.val)] := by
  obtain ⟨p, hp, _, _, lo, hi⟩ := intervalCoverMask_complete _ _ _
    (of_decide_eq_true checked) index.isLt
  obtain ⟨entry, _, found⟩ := List.mem_filterMap.mp hp
  exact eightCandidateInterval_sound a b entry row index p found lo hi

def eightMixedRows (entries : List EightDictionaryEntry) (a : ℕ) :
    Array (List EightDictionaryEntry) :=
  entries.foldl (fun rows entry =>
    (eightRowCandidates a entry).foldl (fun rows b => rows.modify (b-a) (entry :: ·)) rows)
    (Array.replicate ((2876-a)/3+1-a) [])

def eightMixedBandCheck (lo hi : ℕ) (keys : List ℕ) : Bool :=
  let entries := keys.filterMap eightDictionaryEntry
  (List.range' lo (hi + 1 - lo)).all fun a =>
    let rows := eightMixedRows entries a
    (List.range' a ((2876 - a) / 3 + 1 - a)).all fun b =>
      eightMixedRowCheck a b ((rows[b-a]?).getD [])

theorem eightMixedBand_sound (lo hi : ℕ) (keys : List ℕ)
    (checked : eightMixedBandCheck lo hi keys = true) :
    boundaryRowsCovered 2876 8 lo hi := by
  intro a b ha hb row index
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 2876 a b).mp row
  have withinA : a ∈ List.range' lo (hi + 1 - lo) :=
    List.mem_range'_1.mpr ⟨ha, by omega⟩
  have withinB : b ∈ List.range' a ((2876 - a) / 3 + 1 - a) :=
    List.mem_range'_1.mpr ⟨ordered, by omega⟩
  exact eightMixedRow_sound a b _ row index
    (List.all_eq_true.mp (List.all_eq_true.mp checked a withinA) b withinB)

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

def mixedPackedEightPaths700 : ℕ := 0xffb6b73637e7b1cecccf4d4e4c4f8d8e8d723c3437ebc3b3f0607fafb7a7bbabaf275e0ef6b6dc7e72b4b7353636e6fa0e2f00d7e5324ff575b535d59f755df66eb264aac15e565a525c5458522f82cfba499617f2f23227822f8c9c25c9cecad66fadc4c98195f4b49fa929c94989093fe2e36263a2a32223c20c3424382830203fdd1fafba1f6f2f4f0f0fdd4375717676e9c3c7077b3b5b2e6dacacbcb0762dbda730ecdbda530e04c1d854a31a7af0ec2a505324f469f7490c0df4f512e827820e87ed2d6a68697d4b703c1a87d51565250450579395919692ea4bcf243ac3b01223898ac2e888b08c2141017e7fffbe00000002b0076c7002000000ff200000d90200000c5e4000000eb200004da24000000dc400001e948000000202000000084000000204000008008000002f12000678004002ff380800100c008013d890100000020040028220040ed0b08080369440180005df010000c000080356390100001df010017e71f201551495b80000112100000ff0100000a3220000039f900000830200005702200027f9e4000000547200002e9040000bb42400003afc800006e844000110ac800006cb4800002e890000007e040000007c80000a7808000029090000082ac80001bab10001396f10000044d2000002202400003ffc80000d808800034e79000012804800000701000047e810000014e200000fb8880013d8810000a0881000003e02001a525d1000001b02000000a6200002c804000007c804000183008000068c0800194b5900006ad94800000b8100001bd6100001392200000e4c0800015879000140801000014922000005a7100002de220000020f200005200400000da3480013d39900001000900075ec16000022081000004df20000082f200000fa24000014101000020002000016022000091c040002049620000003040000192240000ff7c8000002ff1200005c424000363a0400062c88800002fac40004b4a480000bffc80116580f000012ecc4000402108000039c0800000a8100011988880068000300013ab710000554d2000277566c000847a08001b788e80000028900000063c8000000e1000000a890000015c20000050fc800002ae10000021f9000000f12000001b3100000ad2200000faa20000862840000687504000000208000003b8800001151000000f048000008d90000013f9000030012000006994800014261000017979000080e0600001226900000ba420000144d200001766400000ab30800001aa900011600700000bbf2000006db9000000ec200030e552000001e440000008b1000003aa20000039b200000fa8400000fd760000aba3c000008b64000003fd8000000c17c0000000580000134c800000534800001ea1000000780800018001000000e01000000de200000803c800001bd10000011c1000002d52000000489000003002000000222000000244000000500800001cd100001a6810000002820000000a10000003020000000790

def mixedEightPaths700 : List ℕ := decodeEightPathKeys mixedPackedEightPaths700 268

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightMixedDictionaryBand700 : boundaryRowsCovered 2876 8 700 709 :=
  eightMixedBand_sound 700 709 mixedEightPaths700 (by decide +kernel)

end OMA.S_oeis_a383586
