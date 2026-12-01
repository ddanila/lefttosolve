namespace OMA.S_oeis_a383586

def sevenInferredPaths (dictionary : Array (Array ℕ)) (count packed : ℕ) :
    List (ℕ × Fin 4) :=
  (List.range count).map fun i =>
    let index := (packed >>> (12 * i)) % 4096
    let entry := (dictionary[index / 32]!)[index % 32]!
    (entry % 268435456, Fin.ofNat 4 (entry / 268435456))

def sevenInferredBlockCheck (S a fuel start : ℕ) (dictionary : Array (Array ℕ))
    (rows : Array (ℕ × ℕ)) : Bool :=
  (List.range' start rows.size).all fun b =>
    let (count, packed) := rows[b - start]!
    inferredRowCover S a b fuel (sevenInferredPaths dictionary count packed)

theorem sevenInferredBlock_sound (S a b fuel start : ℕ)
    (dictionary : Array (Array ℕ)) (rows : Array (ℕ × ℕ))
    (row : (a, b) ∈ boundaryRows S) (index : Fin (boundaryRowWidth S a b))
    (lower : start ≤ b) (upper : b < start + rows.size)
    (checked : sevenInferredBlockCheck S a fuel start dictionary rows = true) :
    canEmptyWithin fuel ![a, b, b + index.val, S - a - b - (b + index.val)] := by
  have hb : b ∈ List.range' start rows.size := List.mem_range'_1.mpr ⟨lower, upper⟩
  exact inferredRowCover_sound S a b fuel _ row index (List.all_eq_true.mp checked b hb)

private def firstSevenDictionary : Array (Array ℕ) := #[#[0x10000001, 0x10000012, 0x10000011, 0x10000122, 0x10000121, 0x10000112, 0x10000111, 0x10001222, 0x10001221, 0x10001212, 0x10001211, 0x10001122, 0x10001121, 0x10001112, 0x10001111, 0x10012222]]

private def firstSevenRows : Array (ℕ × ℕ) := #[(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13), (1, 14), (1, 15)]


set_option maxHeartbeats 0 in
theorem sevenFirstRows1To16 :
    sevenInferredBlockCheck 1180 1 7 1 firstSevenDictionary firstSevenRows = true := by decide +kernel

theorem sevenFirstRows_sound (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 16)
    (row : (1, b) ∈ boundaryRows 1180) (i : Fin (boundaryRowWidth 1180 1 b)) :
    canEmptyWithin 7 ![1, b, b + i.val, 1180 - 1 - b - (b + i.val)] :=
  sevenInferredBlock_sound 1180 1 b 7 1 firstSevenDictionary firstSevenRows row i
    lo (by change b < 17; omega) sevenFirstRows1To16

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def firstSevenDictionary17 : Array (Array ℕ) := #[
  #[0x10012221, 0x10012212, 0x10012211, 0x10012122, 0x10012121, 0x10012112, 0x10012111, 0x10011222, 0x10011221, 0x10011212, 0x10011211, 0x10011122, 0x10011121, 0x10011112, 0x10011111, 0x10122222],
]

private def firstSevenRows17 : Array (ℕ × ℕ) := #[
  (1, 0x0),
  (1, 0x1),
  (1, 0x2),
  (1, 0x3),
  (1, 0x4),
  (1, 0x5),
  (1, 0x6),
  (1, 0x7),
  (1, 0x8),
  (1, 0x9),
  (1, 0xa),
  (1, 0xb),
  (1, 0xc),
  (1, 0xd),
  (1, 0xe),
  (1, 0xf),
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem firstSevenChecked17 :
    sevenInferredBlockCheck 1180 1 7 17 firstSevenDictionary17
      firstSevenRows17 = true := by decide +kernel


theorem sevenFirstOneRows17 (b : ℕ) (lo : 17 ≤ b) (hi : b < 33)
    (row : (1, b) ∈ boundaryRows 1180) (index : Fin (boundaryRowWidth 1180 1 b)) :
    canEmptyWithin 7 ![1, b, b + index.val, 1180 - 1 - b - (b + index.val)] :=
  sevenInferredBlock_sound 1180 1 b 7 17 firstSevenDictionary17
    firstSevenRows17 row index lo (by change b < 33; exact hi) firstSevenChecked17

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def firstSevenDictionary33 : Array (Array ℕ) := #[
  #[0x10122221, 0x10122212, 0x10122211, 0x10122122, 0x10122121, 0x10122112, 0x10122111, 0x10121222, 0x10121221, 0x10121212, 0x10121211, 0x10121122, 0x10121121, 0x10121112, 0x10121111, 0x10112222],
]

private def firstSevenRows33 : Array (ℕ × ℕ) := #[
  (1, 0x0),
  (1, 0x1),
  (1, 0x2),
  (1, 0x3),
  (1, 0x4),
  (1, 0x5),
  (1, 0x6),
  (1, 0x7),
  (1, 0x8),
  (1, 0x9),
  (1, 0xa),
  (1, 0xb),
  (1, 0xc),
  (1, 0xd),
  (1, 0xe),
  (1, 0xf),
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem firstSevenChecked33 :
    sevenInferredBlockCheck 1180 1 7 33 firstSevenDictionary33
      firstSevenRows33 = true := by decide +kernel


theorem sevenFirstOneRows33 (b : ℕ) (lo : 33 ≤ b) (hi : b < 49)
    (row : (1, b) ∈ boundaryRows 1180) (index : Fin (boundaryRowWidth 1180 1 b)) :
    canEmptyWithin 7 ![1, b, b + index.val, 1180 - 1 - b - (b + index.val)] :=
  sevenInferredBlock_sound 1180 1 b 7 33 firstSevenDictionary33
    firstSevenRows33 row index lo (by change b < 49; exact hi) firstSevenChecked33

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def firstSevenDictionary49 : Array (Array ℕ) := #[
  #[0x10112221, 0x10112212, 0x10112211, 0x10112122, 0x10112121, 0x10112112, 0x10112111, 0x10111222, 0x10111221, 0x10111212, 0x10111211, 0x10111122, 0x10111121, 0x10111112, 0x10111111, 0x11222222],
]

private def firstSevenRows49 : Array (ℕ × ℕ) := #[
  (1, 0x0),
  (1, 0x1),
  (1, 0x2),
  (1, 0x3),
  (1, 0x4),
  (1, 0x5),
  (1, 0x6),
  (1, 0x7),
  (1, 0x8),
  (1, 0x9),
  (1, 0xa),
  (1, 0xb),
  (1, 0xc),
  (1, 0xd),
  (1, 0xe),
  (1, 0xf),
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem firstSevenChecked49 :
    sevenInferredBlockCheck 1180 1 7 49 firstSevenDictionary49
      firstSevenRows49 = true := by decide +kernel


theorem sevenFirstOneRows49 (b : ℕ) (lo : 49 ≤ b) (hi : b < 65)
    (row : (1, b) ∈ boundaryRows 1180) (index : Fin (boundaryRowWidth 1180 1 b)) :
    canEmptyWithin 7 ![1, b, b + index.val, 1180 - 1 - b - (b + index.val)] :=
  sevenInferredBlock_sound 1180 1 b 7 49 firstSevenDictionary49
    firstSevenRows49 row index lo (by change b < 65; exact hi) firstSevenChecked49

end OMA.S_oeis_a383586
