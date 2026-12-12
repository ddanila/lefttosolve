import OMAReductions.R_oeis_a253897_R1

/-! Check a proposed continuation one step at a time, including minimality. -/

namespace GreedyRestart
open OMA.S_oeis_a253897

def admissible (L : List ℕ) (m : ℕ) : Bool :=
  decide (0 < m ∧ m ∉ L ∧ L.sum + m ∣ L.prod * m)

def check (L : List ℕ) : List ℕ → Bool
  | [] => decide (L.Perm (List.range' 1 50))
  | x :: xs => admissible L x && ((List.range x).all fun j => !admissible L j) &&
      check (L ++ [x]) xs

theorem sound (L xs : List ℕ) (h : check L xs = true) :
    ((fun l => l ++ [next l])^[xs.length] L).Perm (List.range' 1 50) := by
  induction xs generalizing L with
  | nil => simpa [check] using h
  | cons x xs ih =>
    simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨ok, least⟩, rest⟩ := h
    let S := {m : ℕ | 0 < m ∧ m ∉ L ∧ L.sum + m ∣ L.prod * m}
    have hx : x ∈ S := of_decide_eq_true ok
    have e : next L = x := by
      refine le_antisymm (Nat.sInf_le hx) (le_of_not_gt fun lt => ?_)
      have good : admissible L (next L) = true :=
        decide_eq_true (Nat.sInf_mem (s := S) ⟨x,hx⟩)
      simpa [good] using least _ lt
    rw [List.length_cons, Function.iterate_succ_apply, e]
    exact ih _ rest

end GreedyRestart

open GreedyRestart OMA.R_oeis_a253897_R1

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a253897_R1.H1 := by
  let xs : List ℕ :=
    [6,9,18,12,16,8,24,32,34,30,48,15,1,14,2,17,11,20,4,26,7,21,22,5,27,
     10,13,25,40,19,28,33,37,23,42,38,44,35,31,41,29,46,49,39,50,36,43,47,45]
  have h : check [3] xs = true := by decide +kernel
  unfold H1
  rw [show 49 = 0 + xs.length by rfl, orbit]
  exact sound [3] xs h
