import Termination

namespace A324274

open OMA.S_oeis_a324274

/-- An earlier part of the descent confined to a northeast coordinate bound. -/
def BeforeTop (x y : ℕ) (v : Finset Square) : Prop :=
  ∀ q ∈ v, x ≤ q.1 ∧ y ≤ q.2

private theorem before_empty (x y : ℕ) : BeforeTop x y ∅ := by
  intro q hq
  simp at hq

/-- All possible visit histories at a top-edge turning square. -/
inductive TopTurnHistory (a : ℕ) : Finset Square → Prop where
  | first {v : Finset Square} :
      BeforeTop a 2 v → TopTurnHistory a (insert (a, 0) v)
  | second : TopTurnHistory a {(a, 0), (a + 2, 0)}
  | third {v : Finset Square} :
      BeforeTop (a + 3) 2 v →
      TopTurnHistory a (insert (a, 0) (insert (a + 2, 0) (insert (a + 3, 0) v)))
  | fourth : TopTurnHistory a {(a, 0), (a + 2, 0), (a + 3, 0), (a + 5, 0)}
  | detour {v : Finset Square} :
      BeforeTop (a + 5) 1 v → (a + 5, 1) ∈ v →
      TopTurnHistory a (insert (a, 0)
        (insert (a + 2, 0) (insert (a + 3, 0) (insert (a + 5, 0) v))))

private theorem position_mem {p : Square} {s : State} (hd : DescentFrom p s) :
    s.1 ∈ s.2 := by
  cases hd <;> simp

theorem top_turn_history {p : Square} {k : ℕ} {v : Finset Square}
    (hd : DescentFrom p ((4 * k + 2, 0), v)) :
    TopTurnHistory (4 * k + 2) v := by
  let a := 4 * k + 2
  change DescentFrom p ((a, 0), v) at hd
  change TopTurnHistory a v
  have ha : a % 4 = 2 := by dsimp [a]; omega
  have h0 : label (a, 0) % 2 = 0 := by simp [label_parity, ha]
  have h2 : label (a + 2, 0) % 2 = 1 := by
    simp [label_parity, show (a + 2) % 4 = 0 by omega]
  have h3 : label (a + 3, 0) % 2 = 0 := by
    simp [label_parity, show (a + 3) % 4 = 1 by omega]
  have h5 : label (a + 5, 0) % 2 = 1 := by
    simp [label_parity, show (a + 5) % 4 = 3 by omega]
  cases hd with
  | initial =>
    change TopTurnHistory a (insert (a, 0) ∅)
    exact .first (before_empty _ _)
  | step hprev hr =>
    have hp := retreat_changes_parity hr
    rw [h0] at hp
    rcases retreat_odd_inverse (Ne.symm hp) hr with hx | ⟨hx, _⟩
    · rw [hx] at hprev
      exact .first hprev.history
    · rw [hx] at hprev
      cases hprev with
      | initial => exact .second
      | step hprev hr =>
        have hp := retreat_changes_parity hr
        rw [h2] at hp
        rename_i prev past
        have hz : label prev % 2 = 0 := by omega
        rcases retreat_even_inverse hz hr with ⟨hx, hm⟩ | ⟨hx, _⟩
        · rw [hx] at hm
          change (a + 2 + 1) % 2 = 0 at hm
          omega
        · have hx' : prev = (a + 3, 0) := by simpa [Nat.add_assoc] using hx
          rw [hx'] at hprev
          cases hprev with
          | initial =>
            change TopTurnHistory a (insert (a, 0) (insert (a + 2, 0) (insert (a + 3, 0) ∅)))
            exact .third (before_empty _ _)
          | step hprev hr =>
            have hp := retreat_changes_parity hr
            rw [h3] at hp
            rcases retreat_odd_inverse (Ne.symm hp) hr with hx | ⟨hx, _⟩
            · rw [hx] at hprev
              exact .third hprev.history
            · rw [hx] at hprev
              cases hprev with
              | initial => exact .fourth
              | step hprev hr =>
                have hp := retreat_changes_parity hr
                rw [h5] at hp
                rename_i prev past
                have hz : label prev % 2 = 0 := by omega
                rcases retreat_even_inverse hz hr with ⟨hx, _⟩ | ⟨hx, hn⟩
                · rw [hx] at hprev
                  exact .detour hprev.history (position_mem hprev)
                · rw [hx] at hn
                  change (a + 5 + 1) % 2 ≠ 0 at hn
                  omega

end A324274
