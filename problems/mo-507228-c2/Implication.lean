/-
The site predicates are from open-math-agents, mo-507228-c2 by
@GuillaumeBAUD-coder and R1 by @bigdegenenergy. See README for the pin.
The antecedent matches SunResolution.original, S. Patterson (2026).
This checks the implication from the published result to the step.
-/
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace OMA.S_mo_507228_c2

/-- `n ∈ S(k)`: `n` is a sum of `k` positive integers whose least common multiple is
`r (r + 1) ⋯ (r + k - 1)` for some `r ≥ 1`. -/
def sumWithLcm (k n : ℕ) : Prop :=
  ∃ r : ℕ, 0 < r ∧ ∃ x : Fin k → ℕ,
    (∀ i, 0 < x i) ∧ (∑ i, x i) = n ∧ Finset.univ.lcm x = ∏ i : Fin k, (r + (i : ℕ))

end OMA.S_mo_507228_c2

namespace OMA.R_mo_507228_c2_R1
open Finset OMA.S_mo_507228_c2
def H1 : Prop := ∀ k n : ℕ, 11 ≤ k →
    (∑ i ∈ range k, k.factorial / i.factorial) < n → sumWithLcm k n

end OMA.R_mo_507228_c2_R1

namespace SunRangeCheck
open Finset OMA.S_mo_507228_c2 OMA.R_mo_507228_c2_R1

def publicClaim : Prop := ∀ k : ℕ, 2 < k →
    (∀ n : ℕ, 2 ^ k - 2 ≤ n → sumWithLcm k n) ∧
    (∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, sumWithLcm k n ↔ N ≤ n)

theorem power_le (k : ℕ) (hk : 4 ≤ k) : 2 ^ k ≤ k.factorial := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ, Nat.factorial_succ, Nat.mul_comm]
    exact Nat.mul_le_mul (by omega) ih

theorem band (k : ℕ) (hk : 4 ≤ k) :
    2^k ≤ ∑ i ∈ range k, k.factorial / i.factorial := by
  have h := Finset.single_le_sum (f := fun i : ℕ => k.factorial / i.factorial)
    (fun _ _ => Nat.zero_le _) (show 0 ∈ range k from mem_range.mpr (by omega))
  exact le_trans (power_le k hk) (by simpa using h)

theorem from_publication (published : publicClaim) : H1 := by
  intro k n hk hn
  have hp := band k (by omega)
  exact (published k (by omega)).1 n (by omega)

theorem firstCase (published : publicClaim) :
    sumWithLcm 11 ((∑ i ∈ range 11, (Nat.factorial 11) / i.factorial) + 1) :=
  from_publication published 11 _ le_rfl (Nat.lt_succ_self _)

end SunRangeCheck

#print axioms SunRangeCheck.from_publication
#print axioms SunRangeCheck.firstCase
