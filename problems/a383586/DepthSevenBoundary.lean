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
