import FormalConjectures.ErdosProblems.«939»

/-!
Erdős 939, the low-exponent step by @zxcipo753.
The analytic exclusion is an explicit hypothesis, not an axiom.
See Xiru An, Theorem 1, and OpenAI, Corollary 7.3.

The argument using a two-element finset follows the R1 reduction by @GMoney4362,
lemma four_iff_primitive_triple. Issue #298151 notes the changed
positivity condition in the underlying Formal Conjectures definition.
-/

namespace LowExponents

open Erdos939

def H1 : Prop :=
  (Erdos939Sums 4).Nonempty ∧ (Erdos939Sums 5).Nonempty

/-- The positive-integer instance of the exclusion of primitive
four-full signed sums, with the three magnitudes a, b and a+b. -/
def Exclusion : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → a.Coprime (a+b) → b.Coprime (a+b) →
    (4 : ℕ).Full a → (4 : ℕ).Full b → ¬ (4 : ℕ).Full (a+b)

theorem noZero {S : Finset ℕ} (h : S ∈ Erdos939Sums 4) : 0 ∉ S :=
  fun hz => (Nat.lt_irrefl 0) (h.2.2.2 0 hz).1

theorem oldPair : ({0, 1} : Finset ℕ) ∉ Erdos939Sums 4 :=
  fun h => noZero h (by simp)

theorem noFour (h : Exclusion) : ¬ (Erdos939Sums 4).Nonempty := by
  rintro ⟨S, hcard, hcoprime, hsum, hterms⟩
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
  have hc := (Finset.Coprime_pair_iff _ _ _ rfl).mp hcoprime
  obtain ⟨hx, hfx⟩ := hterms x (by simp)
  obtain ⟨hy, hfy⟩ := hterms y (by simp)
  refine h x y hx hy hc (Nat.coprime_self_add_right.mpr hc)
    (Nat.coprime_add_self_right.mpr hc.symm) hfx hfy ?_
  simpa [hxy] using hsum

theorem refutesStep (h : Exclusion) : ¬ H1 :=
  fun h1 => noFour h h1.1

#print axioms oldPair
#print axioms noFour
#print axioms refutesStep

end LowExponents
