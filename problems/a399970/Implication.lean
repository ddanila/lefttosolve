import OMAStatements.S_oeis_a399970

/-!
Comparison with Dujella, Kazalicki and Slijepčević, Theorem 1.1.
The analytic and computational regularity theorem is an explicit hypothesis.
The remaining algebra and examples here are unconditional.
-/

namespace Quadruple
open OMA.S_oeis_a399970

def Paper : Prop :=
  ∀ a b c d : ℕ, IsDiophantineQuadruple a b c d →
    (d : ℝ) = a + b + c + 2 * a * b * c +
      2 * Real.sqrt (((a : ℝ)*b+1) * (a*c+1) * (b*c+1))

theorem sqrt_eq {n : ℕ} (h : IsSquare n) :
    Real.sqrt (n : ℝ) = ↑(Nat.sqrt n) := by
  obtain ⟨x, rfl⟩ := h
  rw [Nat.sqrt_eq, Nat.cast_mul, Real.sqrt_mul_self (by positivity)]

theorem formula {a b c d : ℕ} (h : IsDiophantineQuadruple a b c d) :
    (regularExtension a b c : ℝ) = a + b + c + 2 * a * b * c +
      2 * Real.sqrt (((a : ℝ)*b+1) * (a*c+1) * (b*c+1)) := by
  obtain ⟨_, _, _, _, hab, hac, _, hbc, _⟩ := h
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  unfold regularExtension
  have ab := sqrt_eq hab
  have ac := sqrt_eq hac
  have bc := sqrt_eq hbc
  push_cast at ab ac bc ⊢
  rw [ab, ac, bc]
  ring

theorem exact_statement : Paper ↔
    ∀ a b c d : ℕ, IsDiophantineQuadruple a b c d → d = regularExtension a b c := by
  constructor
  · intro h a b c d Q
    have := (h a b c d Q).trans (formula Q).symm
    exact_mod_cast this
  · intro h a b c d Q
    rw [h a b c d Q]
    exact formula Q

/-- Check the forward construction as well. -/
theorem square₁ {a b c r s t : ℕ}
    (hr : r*r = a*b+1) (hs : s*s = a*c+1) :
    a * (a+b+c+2*a*b*c+2*r*s*t)+1 = (a*t+r*s)^2 ↔
      a^2*t^2 = a^2*(b*c+1) := by
  have H : (r:ℤ)*r = ↑a*(b:ℤ)+1 := by exact_mod_cast hr
  have J : (s:ℤ)*s = ↑a*(c:ℤ)+1 := by exact_mod_cast hs
  constructor
  · intro h
    have h' := congrArg (Nat.cast : ℕ → ℤ) h
    push_cast at h'
    zify
    linear_combination -h' - (s:ℤ)^2 * H - ((a:ℤ)*b+1) * J
  · intro h
    have h' := congrArg (Nat.cast : ℕ → ℤ) h
    push_cast at h'
    zify
    linear_combination -h' - (s:ℤ)^2 * H - ((a:ℤ)*b+1) * J

theorem extension {a b c : ℕ} (ha : 0 < a) (hb : a < b) (hc : b < c)
    (hab : IsSquare (a*b+1)) (hac : IsSquare (a*c+1)) (hbc : IsSquare (b*c+1)) :
    IsDiophantineQuadruple a b c (regularExtension a b c) := by
  refine ⟨ha,hb,hc,?_,hab,hac,?_,hbc,?_,?_⟩
  · unfold regularExtension
    omega
  all_goals
    obtain ⟨r, hr⟩ := hab
    obtain ⟨s, hs⟩ := hac
    obtain ⟨t, ht⟩ := hbc
    unfold regularExtension
    rw [hr, hs, ht, Nat.sqrt_eq, Nat.sqrt_eq, Nat.sqrt_eq]
  · refine ⟨a*t+r*s, ?_⟩
    rw [← sq, square₁ hr.symm hs.symm, sq t, ht]
  · refine ⟨b*s+r*t, ?_⟩
    have e := (square₁ (a := b) (b := a) (c := c) (r := r) (s := t) (t := s)
      (by rw [mul_comm b, hr]) ht.symm).mpr (by rw [sq s, hs])
    rw [← sq, ← e]
    ring
  · refine ⟨c*r+s*t, ?_⟩
    have e := (square₁ (a := c) (b := a) (c := b) (r := s) (s := t) (t := r)
      (by rw [mul_comm c, hs]) (by rw [mul_comm c, ht])).mpr (by rw [sq r, hr])
    rw [← sq, ← e]
    ring

#print axioms sqrt_eq
#print axioms formula
#print axioms exact_statement
#print axioms square₁
#print axioms extension
end Quadruple
