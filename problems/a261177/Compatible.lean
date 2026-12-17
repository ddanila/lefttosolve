import Mathlib

/-! Independent minimum costs for the remaining Delacorte components.
Masks here contain only occupied seats. -/
namespace Delacorte.Compatible

abbrev Row := ℕ × ℕ

def bound (used fallback : ℕ) : List Row → ℕ
  | [] => fallback
  | (m,c) :: rest =>
    if used &&& m = 0 then min c (bound used fallback rest)
    else bound used fallback rest

theorem le_fallback (u f : ℕ) (rows : List Row) : bound u f rows ≤ f := by
  induction rows with
  | nil => exact le_rfl
  | cons head rest ih =>
    obtain ⟨m,c⟩ := head
    simp only [bound]
    split
    · exact (min_le_right _ _).trans ih
    · exact ih

theorem le_row {u f m c : ℕ} {rows : List Row}
    (free : u &&& m = 0) (mem : (m,c) ∈ rows) : bound u f rows ≤ c := by
  induction rows with
  | nil => simp at mem
  | cons head rest ih =>
    obtain ⟨x,v⟩ := head
    rcases List.mem_cons.mp mem with eq|tail
    · cases eq
      simp [bound, free]
    · simp only [bound]
      split
      · exact (min_le_right _ _).trans (ih tail)
      · exact ih tail

structure Index where
  rows : List Row
  fallback : ℕ

/-- A discarded choice is either expensive enough or represented by a
cheaper or equal row occupying exactly the same seats. -/
def Covers (idx : Index) (r : Row) : Prop :=
  idx.fallback ≤ r.2 ∨ ∃ c ≤ r.2, (r.1,c) ∈ idx.rows

theorem survives {ι : Type} [Fintype ι] (idx : ι → Index) (choice : ι → Row)
    (used cheap loss penalty budget : ℕ)
    (cover : ∀ i, Covers (idx i) (choice i))
    (free : ∀ i, used &&& (choice i).1 = 0)
    (hle : cheap ≤ loss)
    (feasible : loss + (∑ i, (choice i).2) + penalty ≤ budget) :
    cheap + (∑ i, bound used (idx i).fallback (idx i).rows) ≤ budget := by
  refine le_trans (Nat.add_le_add hle ?_) ((Nat.le_add_right _ penalty).trans feasible)
  apply Finset.sum_le_sum
  intro i _
  rcases cover i with h|⟨c,h,mem⟩
  · exact (le_fallback _ _ _).trans h
  · exact (le_row (free i) mem).trans h

#print axioms survives
end Delacorte.Compatible
