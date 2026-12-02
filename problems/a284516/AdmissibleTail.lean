import TermTail

namespace AdmissibleTail

open StreamReset

def decimal (value : ℕ) : List ℕ := (Nat.digits 10 value).reverse

def boundary (terms : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, (decimal (terms j)).length

def WordAt (digits : ℕ → ℕ) (start : ℕ) (word : List ℕ) : Prop :=
  ∀ i : Fin word.length, digits (start + i.val) = word[i]

def Admissible (terms : ℕ → ℕ) : Prop :=
  terms 0 = 1 ∧ (∀ n, 0 < terms n) ∧ Function.Injective terms ∧
    ∃ digits, LocalDigits.LeastCopy digits ∧ ∀ n, WordAt digits (boundary terms n) (decimal (terms n))

theorem boundary_succ (terms : ℕ → ℕ) (n : ℕ) :
    boundary terms (n + 1) = boundary terms n + (decimal (terms n)).length :=
  Finset.sum_range_succ _ _

theorem boundary_congr (left right : ℕ → ℕ) (n : ℕ) (agree : ∀ i < n, left i = right i) :
    boundary left n = boundary right n := by
  apply Finset.sum_congr rfl
  intro i member
  rw [agree i (Finset.mem_range.mp member)]

theorem wordAt_of_segment (digits : ℕ → ℕ) (decimalDigits : ∀ i, digits i < 10)
    (start length : ℕ) (word : List ℕ)
    (repr : word = (segment digits decimalDigits start length).map Fin.val) :
    WordAt digits start word := by
  subst word
  intro i
  have inside : i.val < (segment digits decimalDigits start length).length := by simpa using i.isLt
  change digits (start + i.val) = ((segment digits decimalDigits start length).map Fin.val)[i.val]
  rw [List.getElem_map]
  exact (segment_get digits decimalDigits start length i.val inside).symm

/-- Complete a finite term prefix whose ending digit boundary has a
nonzero next digit in an infinite legal stream. -/
theorem complete (terms : ℕ → ℕ) (n : ℕ) (nonempty : 0 < n)
    (first : terms 0 = 1) (positive : ∀ i < n, 0 < terms i)
    (distinct : ∀ i < n, ∀ j < n, terms i = terms j → i = j)
    (digits : ℕ → ℕ) (legal : LocalDigits.LeastCopy digits)
    (written : ∀ i < n, WordAt digits (boundary terms i) (decimal (terms i)))
    (next : digits (boundary terms n) ≠ 0)
    (frequent : ∀ bound, ∃ i ≥ bound, digits i ≠ 0) :
    ∃ extension, Admissible extension ∧ ∀ i < n, extension i = terms i := by
  let longest := (Finset.range n).sup (fun i => (Nat.digits 10 (terms i)).length)
  let bounded (i : ℕ) := (legal i).1
  obtain ⟨cuts, tail, firstCut, cutsGrow, tailDistinct, tailPositive, word⟩ :=
    TermTail.split digits bounded (boundary terms n) longest next frequent
  let extension (i : ℕ) := if i < n then terms i else tail (i - n)
  have before (i : ℕ) (hi : i < n) : extension i = terms i := if_pos hi
  have after (i : ℕ) (hi : n ≤ i) : extension i = tail (i - n) := if_neg (Nat.not_lt.mpr hi)
  have short (i : ℕ) (hi : i < n) : (Nat.digits 10 (terms i)).length ≤ longest :=
    Finset.le_sup (f := fun i => (Nat.digits 10 (terms i)).length) (Finset.mem_range.mpr hi)
  have beginTail (i : ℕ) : boundary extension (n + i) = cuts i := by
    induction i with
    | zero => exact (boundary_congr extension terms n before).trans firstCut.symm
    | succ i ih =>
      rw [show n + (i + 1) = (n + i) + 1 by omega, boundary_succ, ih, after _ (by omega),
        Nat.add_sub_cancel_left]
      have length := congrArg List.length (word i)
      simp only [List.length_reverse, List.length_map, segment_length] at length
      unfold decimal
      rw [List.length_reverse, length]
      have grows : cuts i < cuts (i + 1) := cutsGrow (Nat.lt_succ_self i)
      omega
  have injective : Function.Injective extension := by
    intro i j same
    by_cases hi : i < n <;> by_cases hj : j < n
    · exact distinct i hi j hj ((before i hi).symm.trans (same.trans (before j hj)))
    · have eq := (before i hi).symm.trans (same.trans (after j (by omega)))
      have tooLong := (tailPositive (j - n)).2
      rw [← eq] at tooLong
      exact False.elim (Nat.not_lt_of_ge (short i hi) tooLong)
    · have eq := (before j hj).symm.trans (same.symm.trans (after i (by omega)))
      have tooLong := (tailPositive (i - n)).2
      rw [← eq] at tooLong
      exact False.elim (Nat.not_lt_of_ge (short j hj) tooLong)
    · have equal := tailDistinct ((after i (by omega)).symm.trans (same.trans (after j (by omega))))
      omega
  refine ⟨extension, ⟨(before 0 nonempty).trans first, ?_, injective, digits, legal, ?_⟩, before⟩
  · intro i
    by_cases hi : i < n
    · rw [before i hi]
      exact positive i hi
    · rw [after i (by omega)]
      exact (tailPositive _).1
  · intro i
    by_cases hi : i < n
    · rw [before i hi, boundary_congr extension terms i (fun j hj => before j (by omega))]
      exact written i hi
    · have reindex : i = n + (i - n) := by omega
      obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, reindex⟩
      rw [beginTail, after _ (by omega), Nat.add_sub_cancel_left]
      exact wordAt_of_segment digits bounded _ _ _ (word j)

end AdmissibleTail
