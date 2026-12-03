import OMAReductions.R_oeis_a237612_R1

namespace OMA.R_oeis_a237612_R1_H1_R1

open OMA.S_oeis_a237612

/-- Certify the first prime-count anchor and the 992 witnesses below it. -/
def H1 : Prop :=
  Nat.primeCounting' 1000000 = 78498 ∧
    ∀ n : ℕ, 0 < n → n ≤ 1000 → n ∉ ({459, 652, 688, 781, 918, 978, 991} : Finset ℕ) → n ≠ 938 → ∃ k : ℕ, 0 < k ∧ k < pr n ∧ IsSquare (Nat.primeCounting (k * n))

/-- Extend the count to two million and cover the seven intermediate witnesses. -/
def H2 : Prop :=
  Nat.primeCounting' 1000000 = 78498 →
    Nat.primeCounting' 2000000 = 148933 ∧ ∀ n : ℕ, n ∈ ({459, 652, 688, 781, 918, 978, 991} : Finset ℕ) → ∃ k : ℕ, 0 < k ∧ k < pr n ∧ IsSquare (Nat.primeCounting (k * n))

/-- Extend the count from two to three million. -/
def H3 : Prop :=
  Nat.primeCounting' 2000000 = 148933 → Nat.primeCounting' 3000000 = 216816

/-- Certify the remaining witness from the last prime-count anchor. -/
def H4 : Prop :=
  Nat.primeCounting' 3000000 = 216816 →
    ∃ k : ℕ, 0 < k ∧ k < pr 938 ∧ IsSquare (Nat.primeCounting (k * 938))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a237612_R1.H1 := by
  intro h1 h2 h3 h4 n hn hu
  obtain ⟨hc, hsmall⟩ := h1
  by_cases hm : n ∈ ({459, 652, 688, 781, 918, 978, 991} : Finset ℕ)
  · exact (h2 hc).2 n hm
  by_cases he : n = 938
  · subst n
    exact h4 (h3 (h2 hc).1)
  exact hsmall n hn hu hm he

end OMA.R_oeis_a237612_R1_H1_R1
