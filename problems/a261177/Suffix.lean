import Mathlib

/-! Necessary seat coverage for a suffix of the Delacorte packing search.
Each row gives a mask and its nonnegative loss. Free seats are singleton rows. -/

namespace Delacorte.Suffix

def available (budget : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (mask,cost) :: rest =>
    (if cost ≤ budget then mask else 0) ||| available budget rest

theorem includes {m c b i : ℕ} {rows : List (ℕ × ℕ)}
    (mem : (m,c) ∈ rows) (small : c ≤ b) (bit : m.testBit i = true) :
    (available b rows).testBit i = true := by
  induction rows with
  | nil => simp at mem
  | cons head rest ih =>
    obtain ⟨x,v⟩ := head
    rcases List.mem_cons.mp mem with eq|tail
    · cases eq
      simp [available,small,bit]
    · simp [available,ih tail]

/-- Every unfinished seat can be supplied by a remaining component
or a free label at a cost no greater than the residual budget. -/
def CanFill (full used budget : ℕ) (rows : List (ℕ × ℕ)) : Prop :=
  ∀ i, full.testBit i = true → used.testBit i = false →
    ∃ m c, (m,c) ∈ rows ∧ c ≤ budget ∧ m.testBit i = true

def required (full budget : ℕ) (rows : List (ℕ × ℕ)) : ℕ :=
  full ^^^ (full &&& available budget rows)

theorem required_subset {full used budget : ℕ} {rows : List (ℕ × ℕ)}
    (fill : CanFill full used budget rows) :
    required full budget rows &&& used = required full budget rows := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases f : full.testBit i = true
  · cases h : used.testBit i with
    | true => simp [h]
    | false =>
      obtain ⟨m,c,mem,small,hit⟩ := fill i f h
      simp [required,f,includes mem small hit]
  · simp [required,Bool.eq_false_iff.mpr f]

/-- A cheaper representative for the occupied mask still passes the test. -/
theorem cheaper {full used budget loss v : ℕ} {rows : List (ℕ × ℕ)}
    (fill : CanFill full used (budget-loss) rows) (le : v ≤ loss) :
    required full (budget-v) rows &&& used = required full (budget-v) rows := by
  apply required_subset
  intro i hi hu
  obtain ⟨m,c,mem,small,hit⟩ := fill i hi hu
  exact ⟨m,c,mem,by omega,hit⟩

#print axioms cheaper
end Delacorte.Suffix
