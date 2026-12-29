import FormalConjectures.ErdosProblems.«939»

/-!
R1.H1.R1.H2.R1.H2. The target definitions below are by @TheBeems,
from reduction Erdos939.erdos_939.R1.H1.R1.H2.R1. The proof uses
only the divisibility part of the normalized quotient condition.
The published primitive sum exclusion is an explicit hypothesis.
-/

namespace NormalizedQuotientCheck

private def FourthPower (u : ℕ) : Prop := ∃ x : ℕ, u = x^4

private def normalizedQuotient : Prop :=
  ∃ a b c u v : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < u ∧ 0 < v ∧
    a.Coprime b ∧ u ∣ a^3 ∧ v ∣ b^3 ∧ a.Coprime c ∧ b.Coprime c ∧
    let m := a^4*u + b^4*v
    c^4 ∣ m ∧ m ∣ c^7 ∧
      ((Even a ∧ Odd b ∧ Odd c ∧ Nat.ModEq 16 v (m / c^4) ∧
          (IsSquare u → IsSquare v → ∀ p ∈ c.primeFactors, p % 4 = 1) ∧
          (FourthPower u → FourthPower v →
            ¬ IsSquare (m / c^4) ∧ ∀ p ∈ c.primeFactors, p % 8 = 1)) ∨
        (Odd a ∧ Odd b ∧ Even c ∧ Nat.ModEq 16 (u+v) 0 ∧ ¬ (IsSquare u ∧ IsSquare v)))

def H2 : Prop := normalizedQuotient

def Exclusion : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → a.Coprime (a+b) → b.Coprime (a+b) →
    (4 : ℕ).Full a → (4 : ℕ).Full b → ¬ (4 : ℕ).Full (a+b)

lemma full_of_between {x n : ℕ} (h₁ : x^4 ∣ n) (h₂ : n ∣ x^7) : (4 : ℕ).Full n := by
  intro p hp
  obtain ⟨hp', hpn, _⟩ := Nat.mem_primeFactors.mp hp
  have hpx : p ∣ x := hp'.dvd_of_dvd_pow (hpn.trans h₂)
  exact (pow_dvd_pow_of_dvd hpx 4).trans h₁

lemma dvd_seventh {x u : ℕ} (h : u ∣ x^3) : x^4 * u ∣ x^7 := by
  rw [show (7 : ℕ) = 4 + 3 by decide, pow_add]
  exact Nat.mul_dvd_mul_left _ h

theorem refutesQuotient (h : Exclusion) : ¬ H2 := by
  rintro ⟨a, b, c, u, v, ha, hb, _, hu, hv, hab, du, dv, _, _, h₄, h₇, _⟩
  have cop : (a^4*u).Coprime (b^4*v) :=
    ((hab.pow 7 7).coprime_dvd_left (dvd_seventh du)).coprime_dvd_right (dvd_seventh dv)
  exact h _ _ (by positivity) (by positivity) cop
    (Nat.coprime_self_add_right.mpr cop) (Nat.coprime_add_self_right.mpr cop.symm)
    (full_of_between (dvd_mul_right _ _) (dvd_seventh du))
    (full_of_between (dvd_mul_right _ _) (dvd_seventh dv))
    (full_of_between h₄ h₇)

#print axioms full_of_between
#print axioms refutesQuotient

end NormalizedQuotientCheck
