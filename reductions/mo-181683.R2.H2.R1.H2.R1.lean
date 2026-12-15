import OMAReductions.R_mo_181683_R2_H2_R1
import Mathlib

/-!
# Subquadratic bounds in the defect search for MathOverflow 181683

Use the quotient e of @AndrewG179 and the cubic equation and residue
condition of @The-Little-Bee. The second and third degree auxiliary forms
in H1's proof give independent bounds without using the divisor filters.

The first improves the old quadratic estimate for h > 2048. The second
gives (d - 1000000)^5 < 51 h^8 when d exceeds a million, and is stronger
asymptotically. H2 retains both filters and the smaller search interval.
-/
namespace OMA.R_mo_181683_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ h d e : ℤ, 2048 < h → 2 ≤ d →
    1 ≤ e → e % 432 = (7*h-6*d) % 432 → 2*d*e < 11*h^2 →
    e * (2 * (3*d+h)^2 * (2*d+h)) = 198*h^2*d^2 + 100*h^3*d + 14*h^4 - 216 →
    d^3 < 4500*h^5 ∧ d^5 < 51*h^8 + 1000000*d^4

def H2 : Prop :=
  ∀ h d e : ℤ, 2048 < h → 2 ≤ d → 3*d+h ∣ h^4-81 → 2*d+h ∣ h^4-16 →
    1 ≤ e → e % 432 = (7*h-6*d) % 432 → 2*d*e < 11*h^2 →
    d^3 < 4500*h^5 → d^5 < 51*h^8 + 1000000*d^4 →
    e * (2 * (3*d+h)^2 * (2*d+h)) ≠ 198*h^2*d^2 + 100*h^3*d + 14*h^4 - 216

theorem main : H1 → H2 → OMA.R_mo_181683_R2_H2_R1.H2 := by
  intro bounds rest h d e hh hd h3 h2 he hr hb eq
  obtain ⟨b₁,b₂⟩ := bounds h d e hh hd he hr hb eq
  exact rest h d e hh hd h3 h2 he hr hb b₁ b₂ eq

end OMA.R_mo_181683_R2_H2_R1_H2_R1
