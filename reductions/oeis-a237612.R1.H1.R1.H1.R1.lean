import OMAReductions.R_oeis_a237612_R1_H1_R1

namespace OMA.R_oeis_a237612_R1_H1_R1_H1_R1

open OMA.S_oeis_a237612

/-- Cover the first-segment indices from 1 through 250. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 250 → n ∉ ({459, 652, 688, 781, 918, 978, 991} : Finset ℕ) → n ≠ 938 →
    ∃ k : ℕ, 0 < k ∧ k < pr n ∧ IsSquare (Nat.primeCounting (k * n))

/-- Cover the first-segment indices from 251 through 500. -/
def H2 : Prop :=
  ∀ n : ℕ, 250 < n → n ≤ 500 → n ∉ ({459, 652, 688, 781, 918, 978, 991} : Finset ℕ) → n ≠ 938 →
    ∃ k : ℕ, 0 < k ∧ k < pr n ∧ IsSquare (Nat.primeCounting (k * n))

/-- Cover the first-segment indices from 501 through 750. -/
def H3 : Prop :=
  ∀ n : ℕ, 500 < n → n ≤ 750 → n ∉ ({459, 652, 688, 781, 918, 978, 991} : Finset ℕ) → n ≠ 938 →
    ∃ k : ℕ, 0 < k ∧ k < pr n ∧ IsSquare (Nat.primeCounting (k * n))

/-- Cover the first-segment indices from 751 through 1000. -/
def H4 : Prop :=
  Nat.primeCounting' 1000000 = 78498 ∧
  ∀ n : ℕ, 750 < n → n ≤ 1000 → n ∉ ({459, 652, 688, 781, 918, 978, 991} : Finset ℕ) → n ≠ 938 →
    ∃ k : ℕ, 0 < k ∧ k < pr n ∧ IsSquare (Nat.primeCounting (k * n))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a237612_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  refine ⟨h4.1, ?_⟩
  intro n hn hu hm he
  by_cases h250 : n ≤ 250
  · exact h1 n hn h250 hm he
  by_cases h500 : n ≤ 500
  · exact h2 n (by omega) h500 hm he
  by_cases h750 : n ≤ 750
  · exact h3 n (by omega) h750 hm he
  exact h4.2 n (by omega) hu hm he

end OMA.R_oeis_a237612_R1_H1_R1_H1_R1
