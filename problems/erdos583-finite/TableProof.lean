import PackedCheck

/-! Composition lemmas for dense blocks of numerically encoded certificates. -/

namespace Erdos583Finite

def checkNumbers (n offset : Nat) : List Nat → Bool
  | [] => true
  | value :: rest =>
    checkRow n offset (unpackNumber 20 value) && checkNumbers n (offset + 1) rest

def CheckedRange (n offset count : Nat) : Prop :=
  ∀ i < count, ∃ row, checkRow n (offset + i) row = true

private theorem checkNumbers_range {n offset : Nat} {rows : List Nat}
    (checked : checkNumbers n offset rows = true) : CheckedRange n offset rows.length := by
  intro i hi
  induction rows generalizing offset i with
  | nil => simp at hi
  | cons value rows ih =>
    simp only [checkNumbers, Bool.and_eq_true] at checked
    cases i with
    | zero => exact ⟨_, by simpa using checked.1⟩
    | succ i =>
      obtain ⟨row, good⟩ := ih checked.2 i (by simpa using hi)
      exact ⟨row, by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using good⟩

theorem checkedBlock {n offset count : Nat} (rows : List Nat)
    (checked : (rows.length == count && checkNumbers n offset rows) = true) :
    CheckedRange n offset count := by
  simp only [Bool.and_eq_true, beq_iff_eq] at checked
  rw [← checked.1]
  exact checkNumbers_range checked.2

theorem joinRanges {n offset left right : Nat}
    (first : CheckedRange n offset left) (second : CheckedRange n (offset + left) right) :
    CheckedRange n offset (left + right) := by
  intro i hi
  by_cases small : i < left
  · exact first i small
  · obtain ⟨row, good⟩ := second (i - left) (by omega)
    have index : offset + left + (i - left) = offset + i := by omega
    exact ⟨row, index ▸ good⟩

end Erdos583Finite
