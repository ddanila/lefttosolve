import Mathlib

namespace MO334168

abbrev K := RatFunc (ZMod 2)
abbrev Degree := ℤ × ℤ
abbrev Torus := Degree →₀ K

noncomputable def parameter : K := algebraMap (Polynomial (ZMod 2)) K Polynomial.X

def determinant (a b : Degree) : ℤ := a.1 * b.2 - a.2 * b.1

theorem determinant_add_left (a b c : Degree) :
    determinant (a + b) c = determinant a c + determinant b c := by
  simp [determinant]
  ring

theorem determinant_add_right (a b c : Degree) :
    determinant a (b + c) = determinant a b + determinant a c := by
  simp [determinant]
  ring

noncomputable def basisVector (a : Degree) : Torus := Finsupp.single a 1

noncomputable def twistedMul : Torus →ₗ[K] Torus →ₗ[K] Torus :=
  Finsupp.llift (Torus →ₗ[K] Torus) K K Degree fun a =>
    Finsupp.llift Torus K K Degree fun b =>
      parameter ^ determinant a b • basisVector (a + b)

theorem twistedMul_basis (a b : Degree) :
    twistedMul (basisVector a) (basisVector b) =
      parameter ^ determinant a b • basisVector (a + b) := by
  simp only [twistedMul, basisVector, Finsupp.llift_apply, Finsupp.lift_apply,
    Finsupp.sum_single_index, zero_smul, one_smul]

theorem parameter_ne_zero : parameter ≠ 0 := by
  intro h
  exact Polynomial.X_ne_zero (IsFractionRing.injective (Polynomial (ZMod 2)) K
    (h.trans (map_zero _).symm))

theorem twistedMul_basis_assoc (a b c : Degree) :
    twistedMul (twistedMul (basisVector a) (basisVector b)) (basisVector c) =
      twistedMul (basisVector a) (twistedMul (basisVector b) (basisVector c)) := by
  rw [twistedMul_basis a b, twistedMul_basis b c]
  simp only [map_smul, LinearMap.smul_apply, twistedMul_basis, smul_smul]
  rw [← zpow_add₀ parameter_ne_zero, ← zpow_add₀ parameter_ne_zero, add_assoc,
    determinant_add_left, determinant_add_right]
  congr 2
  abel

theorem single_eq_smul_basis (a : Degree) (r : K) :
    Finsupp.single a r = r • basisVector a := by
  simp [basisVector, Finsupp.smul_single]

theorem twistedMul_assoc (x y z : Torus) :
    twistedMul (twistedMul x y) z = twistedMul x (twistedMul y z) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ =>
      simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | single a r =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y₁ y₂ h₁ h₂ =>
          simp only [map_add, LinearMap.add_apply, h₁, h₂]
      | single b s =>
          induction z using Finsupp.induction_linear with
          | zero => simp
          | add z₁ z₂ h₁ h₂ =>
              simp only [map_add, LinearMap.add_apply, h₁, h₂]
          | single c t =>
              simp only [single_eq_smul_basis, map_smul, LinearMap.smul_apply,
                twistedMul_basis_assoc]

end MO334168
