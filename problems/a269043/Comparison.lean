import OMAReductions.R_oeis_a269043_R1_H2_R1

/-! Compare Propositions 6.7 and 6.6 in Dusart, arXiv:1002.0442, p. 8,
to the hypotheses of the merged reduction for A269043. Both analytic
inequalities are explicit hypotheses throughout this file. -/

namespace ReflectedComparison

noncomputable def pk (m : ℕ) : ℝ := Nat.nth Nat.Prime (m - 1)

noncomputable def bound (m : ℕ) (c : ℝ) : ℝ :=
  let L := Real.log m
  m * (L + Real.log L - 1 + (Real.log L - c) / L)

def prop67 : Prop := ∀ m : ℕ, 3 ≤ m → bound m 2.1 ≤ pk m
def prop66 : Prop := ∀ m : ℕ, 688383 ≤ m → pk m ≤ bound m 2

theorem lower (h : prop67) : OMA.R_oeis_a269043_R1_H2_R1.H2 := by
  intro m hm
  have b := h m (by omega)
  rw [show (2.1 : ℝ) = 21 / 10 by norm_num] at b
  exact b

theorem upper (h : prop66) : OMA.R_oeis_a269043_R1_H2_R1.H3 := by
  exact h

theorem assemble (a : OMA.R_oeis_a269043_R1.H1)
    (b : OMA.R_oeis_a269043_R1_H2_R1.H1) (lo : prop67) (hi : prop66) :
    OMA.S_oeis_a269043.main :=
  OMA.R_oeis_a269043_R1.main a
    (OMA.R_oeis_a269043_R1_H2_R1.main b (lower lo) (upper hi))

#print axioms ReflectedComparison.lower
#print axioms ReflectedComparison.upper
#print axioms ReflectedComparison.assemble

end ReflectedComparison
