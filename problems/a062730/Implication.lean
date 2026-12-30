import OMAReductions.R_oeis_a062730_R2
import OMAReductions.R_oeis_a062730_R3

/-!
OEIS A062730, the equal-gap cases in @UlteriorAI's R2 and @yuka30240's R3.
External input from @PythonProgrammer77, "Equally spaced three-term progressions
in Pascal's triangle" (December 28, 2026), with credit to @yuka30240.
https://gist.github.com/PythonProgrammer77/71133ff2f89aaaed14abcd158f77654c/1a4599fa6d014bdad19caaacdd22e709053d7790

These are implications, independent of the outside proof of the exclusion.
-/

namespace PascalGap

def Exclusion : Prop :=
  ∀ r j d : ℕ, d ≤ j → 4 ≤ d → 2 * (j + d) ≤ r →
    r.choose (j - d) + r.choose (j + d) ≠ 2 * r.choose j

theorem first (h : Exclusion) : OMA.R_oeis_a062730_R2.H1 := by
  intro r i d _ hd hk _ hap
  apply False.elim
  apply h r (i+d) d (by omega) hd (by omega)
  rw [Nat.add_sub_cancel, show i + d + d = i + 2*d by omega]
  exact hap.symm

/-- All of the extra prime, curvature and divisibility assumptions in R3.H1
    can be dropped. R2.H1 suffices with the same strict gap inequality. -/
theorem transfer (h : OMA.R_oeis_a062730_R2.H1) :
    OMA.R_oeis_a062730_R3.H1 := by
  intro r i j k hr hij hjk hk hd he he' _ _ _ _ _ hap
  have hj : i + (k - j) = j := by omega
  have hk' : i + 2 * (k - j) = k := by omega
  apply h r i (k-j) hr hd
  · rwa [hk']
  · rwa [hj, hk']
  · rwa [hj, hk']

theorem third (h : Exclusion) : OMA.R_oeis_a062730_R3.H1 :=
  transfer (first h)

#print axioms first
#print axioms transfer
#print axioms third

end PascalGap
