import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace A389392

/-- Shapes obtained by splitting the tile with leg a+b into legs a and b. -/
def splitShapes (a b c d : ℕ) : Finset (ℕ × ℕ) :=
  {(a + b + c, a), (b + c, b), (c + d, c), (d + a + b, d)}

def degenerate (a b c d : ℕ) : Prop :=
  (a = c ∧ d = a + b) ∨ (a = d ∧ a = c) ∨ (b = c ∧ b = d) ∨
    (b = d ∧ c = a + b) ∨ (c = d ∧ c = a + b)

/-- Precisely the listed equalities cause fewer than four distinct shapes. -/
theorem split_card_four_iff {a b c d : ℕ} (ha : 0 < a) :
    (splitShapes a b c d).card = 4 ↔ ¬ degenerate a b c d := by
  let entries : List (ℕ × ℕ) := [(a + b + c, a), (b + c, b),
    (c + d, c), (d + a + b, d)]
  have hentries : splitShapes a b c d = (entries : Multiset (ℕ × ℕ)).toFinset := by
    ext p
    simp [splitShapes, entries]
  rw [hentries]
  change ((entries : Multiset (ℕ × ℕ)).toFinset.card =
    (entries : Multiset (ℕ × ℕ)).card) ↔ ¬ degenerate a b c d
  rw [Multiset.toFinset_card_eq_card_iff_nodup]
  change entries.Nodup ↔ _
  simp [entries, degenerate, List.nodup_cons]
  omega

theorem split_alternating (a b : ℕ) :
    splitShapes a b a b = splitShapes b a b a := by
  ext p
  simp [splitShapes, Nat.add_comm, Nat.add_left_comm,
    or_comm, or_left_comm, or_assoc]

set_option maxHeartbeats 2000000 in
/-- A collision between different positive descriptions exchanges the
alternating parameters of the form (a,b,a,b). -/
theorem split_collision {a b c d A B C D : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hA : 0 < A) (hB : 0 < B) (hD : 0 < D)
    (hvalid : ¬ degenerate a b c d)
    (hn : a + b + c + d = A + B + C + D)
    (he : splitShapes a b c d = splitShapes A B C D) :
    (a = A ∧ b = B ∧ c = C ∧ d = D) ∨
      (a = c ∧ b = d ∧ A = b ∧ B = a ∧ C = b ∧ D = a) := by
  have hmem (p : ℕ × ℕ) (hp : p ∈ splitShapes a b c d) :
      p = (A + B + C, A) ∨ p = (B + C, B) ∨ p = (C + D, C) ∨
        p = (D + A + B, D) := by
    rw [he] at hp
    simpa [splitShapes] using hp
  have h₁ := hmem (a + b + c, a) (by simp [splitShapes])
  have h₂ := hmem (b + c, b) (by simp [splitShapes])
  have h₃ := hmem (c + d, c) (by simp [splitShapes])
  have h₄ := hmem (d + a + b, d) (by simp [splitShapes])
  simp only [Prod.mk.injEq] at h₁ h₂ h₃ h₄
  unfold degenerate at hvalid
  rcases h₁ with h₁ | h₁ | h₁ | h₁ <;>
    rcases h₂ with h₂ | h₂ | h₂ | h₂ <;>
    rcases h₃ with h₃ | h₃ | h₃ | h₃ <;>
    rcases h₄ with h₄ | h₄ | h₄ | h₄ <;> omega

end A389392
