import OMAReductions.R_OeisA218656_conjecture_4_R1_H1_R1_H4_R1_H1_R1_H3_R1

/-!
Credit: @ddanila
Split n = 145000 through 159999 into 4 intervals to fit the
primality certificates for the sixteenth-power sums in the file limit.
Each leaf uses an explicit witness and a recursive Pocklington certificate per input.
-/

namespace OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 145000 ≤ n → n ≤ 148749 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

def H2 : Prop :=
  ∀ n : ℕ, 148750 ≤ n → n ≤ 152499 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

def H3 : Prop :=
  ∀ n : ℕ, 152500 ≤ n → n ≤ 156249 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

def H4 : Prop :=
  ∀ n : ℕ, 156250 ≤ n → n ≤ 159999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 n lo hi
  by_cases cut1 : n ≤ 148749
  · exact h1 n lo cut1
  by_cases cut2 : n ≤ 152499
  · exact h2 n (by omega) cut2
  by_cases cut3 : n ≤ 156249
  · exact h3 n (by omega) cut3
  exact h4 n (by omega) hi

end OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
