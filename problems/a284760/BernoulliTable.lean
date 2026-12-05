import Mathlib.NumberTheory.Bernoulli

namespace OMA.A284760

open Finset

/-- Tabulate the positive-first Bernoulli convention so that
each recurrence step reuses the values already computed. -/
def bernoulliPrimeTable : (n : ℕ) → Vector ℚ n
  | 0 => #v[]
  | n + 1 =>
    let entries := bernoulliPrimeTable n
    entries.push (1 - ∑ i : Fin n, n.choose i / (n - i + 1) * entries[i.val])

theorem bernoulliPrimeTable_get (n k : ℕ) (hk : k < n) :
    (bernoulliPrimeTable n)[k] = bernoulli' k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [bernoulliPrimeTable]
    by_cases h : k < n
    · rw [Vector.getElem_push_lt h, ih _ h]
    · have he : k = n := by omega
      subst k
      rw [Vector.getElem_push_eq, bernoulli'_def']
      congr 1
      apply sum_congr rfl
      intro i _
      rw [ih _ i.isLt]

/-- Evaluate the ordinary Bernoulli convention by the checked table. -/
def bernoulliTableValue (n : ℕ) : ℚ :=
  (-1) ^ n * (bernoulliPrimeTable (n + 1))[n]

theorem bernoulliTableValue_eq (n : ℕ) : bernoulliTableValue n = bernoulli n := by
  rw [bernoulliTableValue, bernoulliPrimeTable_get (n + 1) n (Nat.lt_succ_self n)]
  rfl

end OMA.A284760
