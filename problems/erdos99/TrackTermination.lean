import Mathlib

namespace Erdos99Local

/-- A track continues to the opposite side of the next rhombus until it
reaches an exit edge. Strict increase of the normal projection makes
the first exit occur after fewer steps than there are available edges. -/
theorem first_track_exit {Edge : Type*} [Fintype Edge]
    (next : Edge → Edge) (projection : Edge → ℝ)
    (exit : Edge → Prop)
    (hstep : ∀ e, ¬ exit e → projection e < projection (next e))
    (start : Edge) :
    ∃ n < Fintype.card Edge, exit (next^[n] start) ∧
      (∀ i < n, ¬ exit (next^[i] start)) ∧
      StrictMono (fun i : Fin (n + 1) => projection (next^[i.val] start)) := by
  classical
  have increasing {m : ℕ} (hm : ∀ i < m, ¬ exit (next^[i] start)) :
      StrictMono (fun i : Fin (m + 1) => projection (next^[i.val] start)) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    change projection (next^[i.val] start) < projection (next^[i.val + 1] start)
    rw [Function.iterate_succ_apply']
    exact hstep _ (hm i.val i.isLt)
  have existsExit : ∃ n, n < Fintype.card Edge ∧ exit (next^[n] start) := by
    by_contra! h
    have mono := increasing h
    have inj : Function.Injective (fun i : Fin (Fintype.card Edge + 1) =>
        next^[i.val] start) := fun i j eq => mono.injective (congrArg projection eq)
    have hcard := Fintype.card_le_of_injective _ inj
    simp at hcard
  let n := Nat.find existsExit
  have hn := Nat.find_spec existsExit
  have earlier : ∀ i < n, ¬ exit (next^[i] start) := by
    intro i hi he
    exact Nat.find_min existsExit hi ⟨hi.trans hn.1, he⟩
  exact ⟨n, hn.1, hn.2, earlier, increasing earlier⟩

#print axioms first_track_exit

end Erdos99Local
