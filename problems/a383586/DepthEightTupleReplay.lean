namespace OMA.S_oeis_a383586

def eightTupleReplayBlockCheck (a start : ℕ) (rows : Array ℕ) : Bool :=
  (List.range' start rows.size).all fun b =>
    let packed := rows[b - start]!
    (List.finRange (boundaryRowWidth 2876 a b)).all fun j =>
      replaySevenTuple 8 a b (b + j.val) (2876 - a - b - (b + j.val))
        ((packed >>> (32 * j.val)) % 4294967296)

theorem eightTupleReplayBlock_sound (a b start : ℕ) (rows : Array ℕ)
    (j : Fin (boundaryRowWidth 2876 a b)) (lo : start ≤ b) (hi : b < start + rows.size)
    (checked : eightTupleReplayBlockCheck a start rows = true) :
    canEmptyWithin 8 ![a, b, b + j.val, 2876 - a - b - (b + j.val)] := by
  have hb : b ∈ List.range' start rows.size := List.mem_range'_1.mpr ⟨lo, hi⟩
  have checkedRow := List.all_eq_true.mp checked b hb
  have found := List.all_eq_true.mp checkedRow j (List.mem_finRange j)
  exact replaySevenPackedPours_sound _ _ _ (by simpa only [replaySevenTuple_eq] using found)

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

theorem depthEightBoundaryMinimum719 : boundaryRowsCovered 2876 8 719 719 := by
  intro a b lo hi row index
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 2876 a b).mp row
  have ha : a = 719 := by omega
  have hb : b = 719 := by omega
  subst a
  subst b
  exact eightTupleReplayBlock_sound 719 719 719 #[1] index
    (by decide) (by decide) (by decide +kernel)

end OMA.S_oeis_a383586
