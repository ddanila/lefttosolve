import ConeCutoff

namespace A299898

def maxShift (axis : Vec) : ℤ :=
  (shifts.map fun shift => |axis.dot shift|).foldl max 0

private theorem le_foldl_max (values : List ℤ) (initial x : ℤ)
    (h : x ≤ initial ∨ x ∈ values) : x ≤ values.foldl max initial := by
  induction values generalizing initial with
  | nil => simpa using h
  | cons y ys ih =>
    apply ih
    rcases h with h | h
    · exact Or.inl (h.trans (le_max_left _ _))
    · rcases List.mem_cons.mp h with rfl | hr
      · exact Or.inl (le_max_right _ _)
      · exact Or.inr hr

theorem abs_shift_le (axis shift : Vec) (member : shift ∈ shifts) :
    |axis.dot shift| ≤ maxShift axis :=
  le_foldl_max _ _ _ (Or.inr (List.mem_map_of_mem member))

def boundingRows (sign : ℤ) (a b : Cone) (j : Fin 3) : Row :=
  let row := targetRows a b ⟨0, 0, 0⟩ j
  ⟨sign * maxShift (b.dual j), row.coefficient⟩

def checkGroup (a b : Cone) (i : Fin 3) : Bool :=
  let shared := a.shared b i
  refutes (boundedViolationRows (boundingRows 1 a b) (boundingRows (-1) a b) i shared) ||
    shifts.all fun shift => refutes (violationRows (targetRows a b shift) i shared)

def checkGroupedPair (a b : Cone) : Bool :=
  (List.finRange 3).all (checkGroup a b)

theorem grouped_pair_large_coordinate
    (a b : Cone) (checked : checkGroupedPair a b = true)
    (shift : Vec) (shiftMem : shift ∈ shifts) (i : Fin 3)
    (coordinates : Fin 3 → ℤ) (sourceNonneg : ∀ k, 0 ≤ coordinates k)
    (targetNonneg : ∀ k, 0 ≤ (targetRows a b shift k).value coordinates)
    (large : 4 ≤ coordinates i) :
    ∃ j, a.shared b i = some j ∧ 2 ≤ (targetRows a b shift j).value coordinates := by
  have passes := List.all_eq_true.mp checked i (List.mem_finRange i)
  rcases Bool.or_eq_true_iff.mp passes with bounded | individual
  · apply bounded_large_coordinate_shared _ _ _ _ _ bounded coordinates sourceNonneg targetNonneg
    · intro k
      have bound := (le_abs_self ((b.dual k).dot shift)).trans (abs_shift_le _ _ shiftMem)
      simpa only [targetRows, boundingRows, Row.value, one_mul] using
        add_le_add_left bound (∑ j, ((b.dual k).dot (a.ray j).vector) * coordinates j)
    · intro k
      have bound := (neg_le_neg (abs_shift_le (b.dual k) shift shiftMem)).trans (neg_abs_le _)
      simpa only [targetRows, boundingRows, Row.value, neg_one_mul] using
        add_le_add_left bound (∑ j, ((b.dual k).dot (a.ray j).vector) * coordinates j)
    · exact large
  · exact large_coordinate_shared _ _ _ (List.all_eq_true.mp individual shift shiftMem)
      coordinates sourceNonneg targetNonneg large

set_option maxHeartbeats 0 in
theorem grouped_first : (cones.all fun b => checkGroupedPair (cones[0]'(by decide)) b) = true := by
  decide +kernel

#print axioms grouped_pair_large_coordinate
#print axioms grouped_first

end A299898
