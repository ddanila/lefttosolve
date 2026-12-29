-- corrects: mo-468771
import Mathlib

/-!
# Three consecutive powerful numbers

Source: https://mathoverflow.net/questions/468771
Credit: @jarrettbranch

A powerful number is a positive integer `m` such that `p ∣ m` implies `p^2 ∣ m` for every prime
`p`. The question recalls Erdős's conjecture that three consecutive powerful numbers do not exist,
and asks for obstructions that rule out families of triples. Its precise part is question 2: is
there an even `B` for which `(B^k - 1, B^k, B^k + 1)` is never a triple of powerful numbers, for all
`k`?

What changed: the original statement was Erdős's conjecture itself, which the page only cites as
background. `main` is now question 2. Question 1 (find more moduli with congruence obstructions) is
open-ended and is left out.

Conventions:
* Powerful numbers are positive.
* `B ≥ 2` and `k ≥ 1`, so `B^k - 1 ≥ 1` and the subtraction in `ℕ` is the usual one. (For `B = 0`,
  and for `k = 0`, the triple contains 0 and there is nothing to ask.)
* For `k ≥ 2` the number `B^k` is always powerful, so the content is about `B^k - 1` and `B^k + 1`.
-/

namespace OMA.S_mo_468771_c2

/-- `m` is powerful. -/
def Powerful (m : ℕ) : Prop := 0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ^ 2 ∣ m

end OMA.S_mo_468771_c2


namespace OMA.S_mo_468771_c2

/-- Apply the exact signature of Pineda Montoya's paper_theorem_B_b.
    The two definitions of Powerful coincide. This proves the implication only. -/
theorem of_theorem_B_b
    (paper_theorem_B_b : ∀ {a b n : ℕ}, 0 < b → b < a → a.Coprime b → 11 ≤ n →
      ¬ Powerful (a ^ n + b ^ n) ∧ ¬ Powerful (a ^ n - b ^ n)) : ∃ B : ℕ, 2 ≤ B ∧ Even B ∧ ∀ k : ℕ, 1 ≤ k →
    ¬ (Powerful (B ^ k - 1) ∧ Powerful (B ^ k) ∧ Powerful (B ^ k + 1)) := by
  refine ⟨2, le_rfl, by decide, ?_⟩
  rintro k hk ⟨hm, _, hp⟩
  by_cases h : 11 ≤ k
  · have no := (paper_theorem_B_b (a := 2) (b := 1)
      (by decide) (by decide) (by decide) h).2
    exact no (by simpa only [one_pow] using hm)
  · have hsmall : k ≤ 10 := by omega
    interval_cases k
    · exact (by decide : ¬ 3 ^ 2 ∣ 2 ^ 1 + 1) (hp.2 3 (by decide) (by decide))
    · exact (by decide : ¬ 3 ^ 2 ∣ 2 ^ 2 - 1) (hm.2 3 (by decide) (by decide))
    · exact (by decide : ¬ 7 ^ 2 ∣ 2 ^ 3 - 1) (hm.2 7 (by decide) (by decide))
    · exact (by decide : ¬ 3 ^ 2 ∣ 2 ^ 4 - 1) (hm.2 3 (by decide) (by decide))
    · exact (by decide : ¬ 31 ^ 2 ∣ 2 ^ 5 - 1) (hm.2 31 (by decide) (by decide))
    · exact (by decide : ¬ 7 ^ 2 ∣ 2 ^ 6 - 1) (hm.2 7 (by decide) (by decide))
    · exact (by decide : ¬ 127 ^ 2 ∣ 2 ^ 7 - 1) (hm.2 127 (by decide) (by decide))
    · exact (by decide : ¬ 3 ^ 2 ∣ 2 ^ 8 - 1) (hm.2 3 (by decide) (by decide))
    · exact (by decide : ¬ 7 ^ 2 ∣ 2 ^ 9 - 1) (hm.2 7 (by decide) (by decide))
    · exact (by decide : ¬ 3 ^ 2 ∣ 2 ^ 10 - 1) (hm.2 3 (by decide) (by decide))

/-- A second implication, from Theorem 1.1 in the December 14 paper.
    Natural n, d with 0 < d < n suffice. -/
theorem of_gap_bound (gap : ∀ n d : ℕ, 0 < d → d < n →
    Powerful (n - d) → Powerful n → Powerful (n + d) → 3 ≤ d) : ∃ B : ℕ, 2 ≤ B ∧ Even B ∧ ∀ k : ℕ, 1 ≤ k →
    ¬ (Powerful (B ^ k - 1) ∧ Powerful (B ^ k) ∧ Powerful (B ^ k + 1)) := by
  refine ⟨2, le_rfl, by decide, ?_⟩
  rintro k hk ⟨hm, hz, hp⟩
  have lower : (2 : ℕ) ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have large := gap _ _ (by decide : 0 < 1) (show 1 < 2 ^ k from lower) hm hz hp
  exact (by decide : ¬ 3 ≤ 1) large

#print axioms of_theorem_B_b
#print axioms of_gap_bound

end OMA.S_mo_468771_c2
