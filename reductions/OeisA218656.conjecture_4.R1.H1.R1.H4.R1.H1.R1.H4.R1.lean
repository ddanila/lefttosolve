import OMAReductions.R_OeisA218656_conjecture_4_R1_H1_R1_H4_R1_H1_R1

/-!
Complete the last 40,000 cases of @survexman’s interval.
Split n = 160000 through 199999 into 4 intervals to fit the
primality certificates for the sixteenth-power sums in the file limit.
Each leaf uses an explicit witness and a recursive Pocklington certificate per input.
-/

namespace OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H4_R1_H1_R1_H4_R1

def H1 : Prop :=
  ∀ n : ℕ, 160000 ≤ n → n ≤ 169999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

def H2 : Prop :=
  ∀ n : ℕ, 170000 ≤ n → n ≤ 179999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

def H3 : Prop :=
  ∀ n : ℕ, 180000 ≤ n → n ≤ 189999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

def H4 : Prop :=
  ∀ n : ℕ, 190000 ≤ n → n ≤ 199999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H4_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 n lo hi
  by_cases cut1 : n ≤ 169999
  · exact h1 n lo cut1
  by_cases cut2 : n ≤ 179999
  · exact h2 n (by omega) cut2
  by_cases cut3 : n ≤ 189999
  · exact h3 n (by omega) cut3
  exact h4 n (by omega) hi

end OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H4_R1_H1_R1_H4_R1
