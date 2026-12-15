import OMAReductions.R_mo_181683_R2_H2_R1
import Mathlib

/-!
# Subquadratic bounds in the defect search for MathOverflow 181683

Use the quotient e of @AndrewG179 and the cubic equation and residue
condition of @The-Little-Bee. The second through fourth degree auxiliary forms
in H1's proof give independent bounds without using the divisor filters.

The two cubic forms improve the quadratic estimate in different ranges.
The first has the smaller constant. The second uses a mod-nine obstruction
to give d² < 133 h³ above a fixed threshold. The fourth-degree form gives
the strongest asymptotic estimate, d = O(h^(13/9)), with a large constant.
H2 retains both divisor filters and all four bounds.
-/
namespace OMA.R_mo_181683_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ h d e : ℤ, 2048 < h → 2 ≤ d →
    1 ≤ e → e % 432 = (7*h-6*d) % 432 → 2*d*e < 11*h^2 →
    e * (2 * (3*d+h)^2 * (2*d+h)) = 198*h^2*d^2 + 100*h^3*d + 14*h^4 - 216 →
    d^3 < 4500*h^5 ∧ d^5 < 51*h^8 + 1000000*d^4 ∧
    (d < 270000000000 ∨ d^2 < 133*h^3) ∧ d^9 < 3*10^19*h*d^8 + 2*10^11*h^13

def H2 : Prop :=
  ∀ h d e : ℤ, 2048 < h → 2 ≤ d → 3*d+h ∣ h^4-81 → 2*d+h ∣ h^4-16 →
    1 ≤ e → e % 432 = (7*h-6*d) % 432 → 2*d*e < 11*h^2 →
    d^3 < 4500*h^5 → d^5 < 51*h^8 + 1000000*d^4 →
    (d < 270000000000 ∨ d^2 < 133*h^3) → d^9 < 3*10^19*h*d^8 + 2*10^11*h^13 →
    e * (2 * (3*d+h)^2 * (2*d+h)) ≠ 198*h^2*d^2 + 100*h^3*d + 14*h^4 - 216

theorem main : H1 → H2 → OMA.R_mo_181683_R2_H2_R1.H2 := by
  intro bounds rest h d e hh hd h3 h2 he hr hb eq
  obtain ⟨b₁,b₂,b₃,b₄⟩ := bounds h d e hh hd he hr hb eq
  exact rest h d e hh hd h3 h2 he hr hb b₁ b₂ b₃ b₄ eq

end OMA.R_mo_181683_R2_H2_R1_H2_R1
