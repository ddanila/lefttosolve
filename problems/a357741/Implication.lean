import Mathlib

/-!
Comparison for A357741. Lucas A. Brown, published October 13, 2022.
https://github.com/lucasaugustus/oeis/blob/ed3a3520527c1b3e332322757b475b3315eb8dc7/semiprimemods.py#L70-L99
The published cutoff and list are explicit hypotheses, not axioms.
-/

namespace A357741Check

def IsSemiprime (m : ℕ) : Prop :=
  ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ m = p * q

noncomputable def semiprimeIndex (k : ℕ) : ℕ :=
  Set.ncard {m : ℕ | m ≤ k ∧ IsSemiprime m}

/-- Brown's list of one-based ranks, from the A106125 row. -/
def ranks : List ℕ :=
  [1, 2, 3, 7, 11, 43, 53, 613367, 613439, 613451, 613523, 613549, 613609,
   6384425461, 6384425521, 6384425569, 6384425647]

/-- Brown's semiprimes in the same order, from the A106125sp row. -/
def values : List ℕ :=
  [4, 6, 9, 21, 33, 129, 159, 3066835, 3067195, 3067255, 3067615,
   3067745, 3068045, 44690978227, 44690978647, 44690978983, 44690979529]

/-- Each pair of the two published rows satisfies the reported divisibility test. -/
theorem rankPairs : ranks.length = values.length ∧ values.Nodup ∧
    ∀ q ∈ ranks.zip values, 0 < q.1 ∧ q.1 ∣ q.2 ∧ q.2 ≤ 8040423200947 := by
  decide +kernel

/-- The published exclusion, phrased using the remainder tested on line 25. -/
def Brown : Prop :=
  ∀ x : ℕ, x ≤ 8040423200947 → IsSemiprime x → x % semiprimeIndex x = 0 →
    x ∈ values

def H2 : Prop :=
  ∀ x : ℕ, 300 < x → x ≤ 10 ^ 12 → IsSemiprime x → semiprimeIndex x ∣ x →
    x ∈ ({4, 6, 9, 21, 33, 129, 159, 3066835, 3067195, 3067255, 3067615,
      3067745, 3068045, 44690978227, 44690978647, 44690978983, 44690979529} : Finset ℕ)

theorem fromBrown (published : Brown) : H2 := by
  intro x _ upper semiprime divisor
  have hx := published x (upper.trans (by decide)) semiprime (Nat.mod_eq_zero_of_dvd divisor)
  simpa only [values, List.mem_cons, List.not_mem_nil, or_false,
    Finset.mem_insert, Finset.mem_singleton] using hx

end A357741Check
#print axioms A357741Check.rankPairs
#print axioms A357741Check.fromBrown
