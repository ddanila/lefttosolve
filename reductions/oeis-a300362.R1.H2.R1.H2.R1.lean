import OMAReductions.R_oeis_a300362_R1_H2_R1
import Mathlib

/-!
For p = 3 mod 8, write p = u² + 2b². Seven explicit polynomial
constructions and the substitution (u,b) ↦ (2b,u) handle all slopes
except two central intervals, selected by u/b mod 5. H1 is this
outer-region theorem. H2 keeps the central cases, the 7 mod 8 primes
and the other families from the parent.
-/
namespace OMA.R_oeis_a300362_R1_H2_R1_H2_R1
open OMA.S_oeis_a300362

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 8 = 3 → ¬ (∃ u b : ℕ, u^2+2*b^2 = p ∧ ¬ 5 ∣ u*b ∧
        ((((u : ZMod 5) = b ∨ (u : ZMod 5) = 3*b) ∧ 14*b < 11*u ∧ 3*u < 5*b) ∨
         (((u : ZMod 5) = 2*b ∨ (u : ZMod 5) = 4*b) ∧ 6*b < 5*u ∧ 7*u < 11*b))) → 1 < a (7*p^2)

def H2 : Prop :=
  ∀ n : ℕ, n ∉ ({0, 7, 9, 14, 19, 22, 26, 34, 41} : Finset ℕ) →
    n ∉ ({1, 2, 3, 5, 10, 11, 13, 15} : Finset ℕ) →
    (Squarefree n ∨ ∃ p m : ℕ, p.Prime ∧ 2 < p ∧ n = p*p*m ∧
      (m ∈ ({7, 14, 19, 22, 26, 34, 41} : Finset ℕ) ∨
       m ∈ ({1, 2, 3, 5, 10, 11, 13, 15} : Finset ℕ)) ∧
      (m = 7 → p % 8 = 7 ∨ (p % 8 = 3 ∧ (∃ u b : ℕ, u^2+2*b^2 = p ∧ ¬ 5 ∣ u*b ∧
        ((((u : ZMod 5) = b ∨ (u : ZMod 5) = 3*b) ∧ 14*b < 11*u ∧ 3*u < 5*b) ∨
         (((u : ZMod 5) = 2*b ∨ (u : ZMod 5) = 4*b) ∧ 6*b < 5*u ∧ 7*u < 11*b)))))) → 1 < a n

theorem main : H1 → H2 → OMA.R_oeis_a300362_R1_H2_R1.H2 := by
  intro outer rest n hn hb shape
  rcases shape with hs | ⟨p,m,hp,gt,eq,mem,hm⟩
  · exact rest n hn hb (.inl hs)
  by_cases h : m = 7
  · have h4 := hm h
    by_cases c : p % 8 = 3 ∧ ¬ (∃ u b : ℕ, u^2+2*b^2 = p ∧ ¬ 5 ∣ u*b ∧
        ((((u : ZMod 5) = b ∨ (u : ZMod 5) = 3*b) ∧ 14*b < 11*u ∧ 3*u < 5*b) ∨
         (((u : ZMod 5) = 2*b ∨ (u : ZMod 5) = 4*b) ∧ 6*b < 5*u ∧ 7*u < 11*b)))
    · rw [eq,h,show p*p*7 = 7*p^2 by ring]
      exact outer p hp c.1 c.2
    exact rest n hn hb (.inr ⟨p,m,hp,gt,eq,mem,fun _ => by
      by_cases h8 : p % 8 = 3
      · exact .inr ⟨h8,Classical.byContradiction fun hc => c ⟨h8,hc⟩⟩
      · exact .inl (by omega)⟩)
  exact rest n hn hb (.inr ⟨p,m,hp,gt,eq,mem,fun h' => (h h').elim⟩)

end OMA.R_oeis_a300362_R1_H2_R1_H2_R1
