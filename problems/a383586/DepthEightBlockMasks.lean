namespace OMA.S_oeis_a383586

theorem intervalCoverMask_append (width : ℕ) (left right : List (ℕ × ℕ)) :
    intervalCoverMask width (left ++ right) =
      intervalCoverMask width left ||| intervalCoverMask width right := by
  induction left with
  | nil => simp [intervalCoverMask]
  | cons pair tail ih =>
    obtain ⟨lo, hi⟩ := pair
    simp [intervalCoverMask, ih, BitVec.or_assoc]

def eightBlockMask (a b : ℕ) (entries : List EightDictionaryEntry) :
    BitVec (boundaryRowWidth 2876 a b) :=
  intervalCoverMask _ (entries.filterMap (eightCandidateInterval a b))

theorem eightBlockMasks_flatten (a b : ℕ) (blocks : List (List EightDictionaryEntry)) :
    eightBlockMask a b blocks.flatten =
      (blocks.map (eightBlockMask a b)).foldr (· ||| ·) 0 := by
  induction blocks with
  | nil => rfl
  | cons block tail ih =>
    simp only [List.flatten_cons, List.map_cons, List.foldr_cons]
    rw [← ih]
    simp [eightBlockMask, List.filterMap_append, intervalCoverMask_append]

theorem eightBlockMasks_sound (a b : ℕ) (blocks : List (List EightDictionaryEntry))
    (row : (a, b) ∈ boundaryRows 2876)
    (index : Fin (boundaryRowWidth 2876 a b))
    (covered : (blocks.map (eightBlockMask a b)).foldr (· ||| ·) 0 =
      BitVec.allOnes (boundaryRowWidth 2876 a b)) :
    canEmptyWithin 8 ![a, b, b + index.val, 2876 - a - b - (b + index.val)] := by
  apply eightMixedRow_sound a b blocks.flatten row index
  rw [← eightBlockMasks_flatten] at covered
  exact decide_eq_true covered

end OMA.S_oeis_a383586
