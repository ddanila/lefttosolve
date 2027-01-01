import OMAReductions.R_erdos_778_R2

/-!
Comparison of the two published game results with the exact reduction.
The two inputs to `covers` are external results. No game tree is certified here.
-/
namespace CliqueComparison

open OMA.S_erdos_778

abbrev Board (n : ℕ) := Finset (Sym2 (Fin n))

/-- Bob must meet the chosen condition on the final board. Alice goes first. -/
def defends {n : ℕ} (target : Board n → Board n → Prop) : ℕ → Board n → Board n → Prop
  | 0, R, B => target R B
  | m + 1, R, B =>
    if R.card = B.card then
      ∀ e ∈ edges n \ (R ∪ B), defends target m (insert e R) B
    else
      ∃ e ∈ edges n \ (R ∪ B), defends target m R (insert e B)

def wins {n : ℕ} (R B : Board n) := cliqueSize R ≤ cliqueSize B

theorem dual {n : ℕ} (m : ℕ) (R B : Board n) :
    defends wins m R B ↔ ¬ AliceForces m R B := by
  induction m generalizing R B with
  | zero => simp [defends, wins, AliceForces]
  | succ m ih =>
    rw [defends, AliceForces]
    by_cases h : R.card = B.card
    · simp [h, ih]
    · simp only [h, if_false, ih]
      push Not
      rfl

theorem stronger {n : ℕ} {P Q : Board n → Board n → Prop}
    (h : ∀ R B, P R B → Q R B) (m : ℕ) (R B : Board n) :
    defends P m R B → defends Q m R B := by
  induction m generalizing R B with
  | zero => exact h R B
  | succ m ih =>
    rw [defends, defends]
    split
    · exact fun H e he => ih _ _ (H e he)
    · rintro ⟨e, he, yes⟩
      exact ⟨e, he, ih _ _ yes⟩

/-- Cambie and Provoost, Proposition 9, arXiv:2505.03497. -/
def small : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 8 → defends wins (edges n).card (∅ : Board n) ∅

/-- Osorio Oviedo, Theorem 1 of Stopping a four-clique on nine vertices. -/
def nine : Prop :=
  defends (fun R B : Board 9 => cliqueSize R ≤ 3 ∧ 3 ≤ cliqueSize B)
    (edges 9).card ∅ ∅

theorem covers (cp : small) (oo : nine) : OMA.R_erdos_778_R2.H1 := by
  intro n hn h9
  apply (dual _ _ _).mp
  rcases Nat.eq_or_lt_of_le h9 with rfl | lt
  · exact stronger (Q := wins)
      (P := fun R B : Board 9 => cliqueSize R ≤ 3 ∧ 3 ≤ cliqueSize B)
      (fun _ _ h => le_trans h.1 h.2) _ _ _ oo
  · exact cp n (by omega) (by omega)

end CliqueComparison
#print axioms CliqueComparison.dual
#print axioms CliqueComparison.covers
