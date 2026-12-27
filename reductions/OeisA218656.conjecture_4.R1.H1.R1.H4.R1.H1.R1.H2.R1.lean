import OMAReductions.R_OeisA218656_conjecture_4_R1_H1_R1_H4_R1_H1_R1

/-!
Credit: @ddanila
Split n = 102000 through 129999 into 2 intervals to fit the
primality certificates for the sixteenth-power sums in the file limit.
Each leaf uses an explicit witness and a recursive Pocklington certificate per input.
-/

namespace OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H4_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 102000 ≤ n → n ≤ 115999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

def H2 : Prop :=
  ∀ n : ℕ, 116000 ≤ n → n ≤ 129999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

theorem main : H1 → H2 → OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 n lo hi
  by_cases cut1 : n ≤ 115999
  · exact h1 n lo cut1
  exact h2 n (by omega) hi

end OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H4_R1_H1_R1_H2_R1
