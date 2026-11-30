import FaroRootSelection

namespace A394819

private theorem lex_append_of_eq_length {left nextLeft : List ℕ}
    (ordered : List.Lex (· < ·) left nextLeft) (sameLength : left.length = nextLeft.length)
    (right nextRight : List ℕ) :
    List.Lex (· < ·) (left ++ right) (nextLeft ++ nextRight) := by
  induction ordered with
  | nil => simp at sameLength
  | rel step => exact .rel step
  | cons _ ih => exact .cons (ih (Nat.succ.inj sameLength))

private theorem lex_map_add {right nextRight : List ℕ}
    (ordered : List.Lex (· < ·) right nextRight) (offset : ℕ) :
    List.Lex (· < ·) (right.map (· + offset)) (nextRight.map (· + offset)) := by
  induction ordered with
  | nil => exact .nil
  | rel step => exact .rel (Nat.add_lt_add_right step offset)
  | cons _ ih => exact .cons ih

/-- At a fixed split, concatenation compares the left words before the right words. -/
theorem canonicalRootOutput_concat_lex {i : ℕ} {left nextLeft right nextRight : List ℕ}
    (sameLength : left.length = nextLeft.length)
    (ordered : List.Lex (· < ·) left nextLeft ∨
      left = nextLeft ∧ List.Lex (· < ·) right nextRight) :
    List.Lex (· < ·) (canonicalRootOutput i false left right)
      (canonicalRootOutput i false nextLeft nextRight) := by
  rcases ordered with hl | ⟨rfl, hr⟩
  · exact lex_append_of_eq_length hl sameLength _ _
  · exact List.Lex.append_left _ (lex_map_add hr i) _

end A394819
