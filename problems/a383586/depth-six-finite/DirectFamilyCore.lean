import Direct594
import SymbolicAssemblyCore

namespace OMA.S_oeis_a383586

def directTotalsMask (width : ℕ) : List ℕ → BitVec width
  | [] => 0
  | n :: rest => intervalMask width n n ||| directTotalsMask width rest

private theorem directTotalsMask_member (width n : ℕ) (totals : List ℕ)
    (bit : (directTotalsMask width totals).getLsbD n = true) : n ∈ totals := by
  induction totals with
  | nil => simp [directTotalsMask] at bit
  | cons total rest ih =>
    simp only [directTotalsMask, BitVec.getLsbD_or, Bool.or_eq_true] at bit
    rcases bit with current | later
    · obtain ⟨_, _, lower, upper⟩ := (intervalMask_bit _ _ _ _).mp current
      exact List.mem_cons.mpr (Or.inl (by omega))
    · exact List.mem_cons.mpr (Or.inr (ih later))

def directFamilyCheck (fuel : ℕ) (family : AffineFamilyCertificate width) (n : ℕ) : Bool :=
  let a := family.first
  let b := family.second
  let c := family.third
  !canEmptyCheckFast fuel ![a, b, c, n - a - b - c]

theorem directFamilyValid (family : AffineFamilyCertificate 3466) (totals : List ℕ)
    (assigned : family.assigned = directTotalsMask 3466 totals)
    (checked : totals.all (directFamilyCheck 6 family) = true) :
    depthSixFamilyValid family := by
  intro n _ _ bit upper
  have inside := bit
  simp only [affineFamilyDomain, BitVec.getLsbD_and, Bool.and_eq_true] at inside
  obtain ⟨_, _, sumBound, _⟩ := (intervalMask_bit _ _ _ _).mp inside.2
  have member : n ∈ totals :=
    directTotalsMask_member 3466 n totals (by simpa only [assigned] using inside.1)
  have rejected := List.all_eq_true.mp checked n member
  let state : State := ![family.first, family.second, family.third,
    n - family.first - family.second - family.third]
  have sum : total state = n := by
    simp [state, total, Fin.sum_univ_four]
    omega
  have accepted := (canEmptyCheckFast_spec 6 state).mpr (upper state sum)
  change (!canEmptyCheckFast 6 state) = true at rejected
  simp [accepted] at rejected

end OMA.S_oeis_a383586
