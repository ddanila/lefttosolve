import FaroJoinOrdinals

namespace A394819

def ordinalEncodedKeyAtCached (width limit : Nat) (fields : Array (Nat × Nat × Nat))
    (cached : Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, blocks, index =>
    let (count, bits, payload) := fields[blocks]!
    if blocks ≤ 1 || index ≥ count then 0
    else if blocks ≤ limit then cached blocks index
    else
      packedJoinAtOrdinalWith width blocks (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAtCached width limit fields cached fuel)
        ((payload >>> (bits*index)) % (2^bits))

theorem ordinalEncodedKeyAtCached_eq (width limit : Nat) (fields : Array (Nat × Nat × Nat))
    (cached : Nat → Nat → Nat)
    (checked : ∀ b i, 1 < b → b ≤ limit → i < (fields[b]!).1 →
      cached b i = ordinalEncodedKeyAt width fields b b i)
    (fuel blocks index : Nat) (enough : blocks ≤ fuel) :
    ordinalEncodedKeyAtCached width limit fields cached fuel blocks index =
      ordinalEncodedKeyAt width fields fuel blocks index := by
  induction fuel generalizing blocks index with
  | zero => rfl
  | succ fuel ih =>
    simp only [ordinalEncodedKeyAtCached, ordinalEncodedKeyAt]
    generalize field : fields[blocks]! = row
    rcases row with ⟨count, bits, payload⟩
    dsimp only
    split
    · rfl
    rename_i active
    split
    · rename_i small
      have validBlock : 1 < blocks := by
        by_contra h
        simp [show blocks ≤ 1 by omega] at active
      have validIndex : index < count := by
        by_contra h
        simp [show index ≥ count by omega] at active
      have cachedEq := checked blocks index validBlock small (by simpa only [field] using validIndex)
      rw [cachedEq]
      rw [ordinalEncodedKeyAt_fuel_irrelevant width fields blocks blocks (fuel+1) (by omega) enough index]
      simp only [ordinalEncodedKeyAt, field, active]
      rfl
    · apply packedJoinAtOrdinalWith_key_congr
      intro child _ bounded position
      exact ih child position (by omega)

end A394819
