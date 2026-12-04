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
              simp only [map_add, h₁, h₂]
          | single c t =>
              simp only [single_eq_smul_basis, map_smul, LinearMap.smul_apply,
                twistedMul_basis_assoc]

noncomputable def constantCoeff : Torus →ₗ[K] K := Finsupp.lapply 0

theorem constantCoeff_basis (a : Degree) :
    constantCoeff (basisVector a) = if a = 0 then 1 else 0 := by
  simp [constantCoeff, basisVector, Finsupp.single_apply]

theorem constantCoeff_mul_basis_comm (a b : Degree) :
    constantCoeff (twistedMul (basisVector a) (basisVector b)) =
      constantCoeff (twistedMul (basisVector b) (basisVector a)) := by
  simp only [twistedMul_basis, map_smul, constantCoeff_basis]
  rw [add_comm b a]
  split_ifs with h
  · have hb : b = -a := calc
      b = -a + (a + b) := by abel
      _ = -a := by simp [h]
    subst b
    have hab : determinant a (-a) = 0 := by simp [determinant]; ring
    have hba : determinant (-a) a = 0 := by simp [determinant]; ring
    rw [hab, hba]
  · simp

theorem constantCoeff_mul_comm (x y : Torus) :
    constantCoeff (twistedMul x y) = constantCoeff (twistedMul y x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | single a r =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y₁ y₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
      | single b s =>
          simp only [single_eq_smul_basis, map_smul, LinearMap.smul_apply,
            constantCoeff_mul_basis_comm (a := a) (b := b), smul_smul, mul_comm r s]

theorem constantCoeff_square (x : Torus) :
    constantCoeff (twistedMul x x) = constantCoeff x * constantCoeff x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply, hx, hy,
        constantCoeff_mul_comm y x, add_mul, mul_add, mul_comm (constantCoeff y) (constantCoeff x)]
      calc
        _ = constantCoeff x * constantCoeff x + constantCoeff y * constantCoeff y := by
          rw [add_assoc, ← add_assoc (constantCoeff (twistedMul x y)),
            CharTwo.add_self_eq_zero, zero_add]
        _ = _ := by
          rw [add_assoc, ← add_assoc (constantCoeff x * constantCoeff y),
            CharTwo.add_self_eq_zero, zero_add]
  | single a r =>
      simp only [single_eq_smul_basis, map_smul, LinearMap.smul_apply,
        twistedMul_basis, constantCoeff_basis]
      have hdet : determinant a a = 0 := by simp [determinant, mul_comm]
      have hzero : a + a = 0 ↔ a = 0 := by
        rcases a with ⟨i, j⟩
        simp only [Prod.mk_add_mk, Prod.zero_eq_mk, Prod.mk.injEq]
        omega
      simp only [hdet, zpow_zero, one_smul, hzero]
      split_ifs <;> simp

noncomputable abbrev ZeroConstant := LinearMap.ker constantCoeff

noncomputable def restrictedSquare (x : ZeroConstant) : ZeroConstant :=
  ⟨twistedMul x x, by
    change constantCoeff (twistedMul x x) = 0
    rw [constantCoeff_square]
    have hx : constantCoeff x = 0 := x.property
    rw [hx, zero_mul]⟩

noncomputable def torusBracket (x y : ZeroConstant) : ZeroConstant :=
  ⟨twistedMul x y - twistedMul y x, by
    change constantCoeff (twistedMul x y - twistedMul y x) = 0
    rw [map_sub, constantCoeff_mul_comm (x : Torus) y, sub_self]⟩

local infixl:70 " ⋆ " => fun x y : Torus => twistedMul x y

noncomputable instance : LieRing ZeroConstant where
  bracket := torusBracket
  add_lie x y z := by
    apply Subtype.ext
    change (↑x + ↑y) ⋆ ↑z - ↑z ⋆ (↑x + ↑y) =
      (↑x ⋆ ↑z - ↑z ⋆ ↑x) + (↑y ⋆ ↑z - ↑z ⋆ ↑y)
    simp only [map_add, LinearMap.add_apply]
    abel
  lie_add x y z := by
    apply Subtype.ext
    change ↑x ⋆ (↑y + ↑z) - (↑y + ↑z) ⋆ ↑x =
      (↑x ⋆ ↑y - ↑y ⋆ ↑x) + (↑x ⋆ ↑z - ↑z ⋆ ↑x)
    simp only [map_add, LinearMap.add_apply]
    abel
  lie_self x := by
    apply Subtype.ext
    exact sub_self _
  leibniz_lie x y z := by
    apply Subtype.ext
    change ↑x ⋆ (↑y ⋆ ↑z - ↑z ⋆ ↑y) - (↑y ⋆ ↑z - ↑z ⋆ ↑y) ⋆ ↑x =
      ((↑x ⋆ ↑y - ↑y ⋆ ↑x) ⋆ ↑z - ↑z ⋆ (↑x ⋆ ↑y - ↑y ⋆ ↑x)) +
      (↑y ⋆ (↑x ⋆ ↑z - ↑z ⋆ ↑x) - (↑x ⋆ ↑z - ↑z ⋆ ↑x) ⋆ ↑y)
    simp only [map_sub, LinearMap.sub_apply, twistedMul_assoc]
    abel

noncomputable instance : LieAlgebra K ZeroConstant where
  lie_smul c x y := by
    apply Subtype.ext
    change ↑x ⋆ (c • ↑y) - (c • ↑y) ⋆ ↑x = c • (↑x ⋆ ↑y - ↑y ⋆ ↑x)
    simp only [map_smul, LinearMap.smul_apply, smul_sub]

theorem restrictedSquare_smul (c : K) (x : ZeroConstant) :
    restrictedSquare (c • x) = c ^ 2 • restrictedSquare x := by
  apply Subtype.ext
  change (c • ↑x) ⋆ (c • ↑x) = c ^ 2 • (↑x ⋆ ↑x)
  simp only [map_smul, LinearMap.smul_apply, smul_smul, pow_two]

theorem torus_add_self (x : Torus) : x + x = 0 := by
  ext a
  exact CharTwo.add_self_eq_zero (x a)

theorem restrictedSquare_add (x y : ZeroConstant) :
    restrictedSquare (x + y) = restrictedSquare x + restrictedSquare y + ⁅y, x⁆ := by
  apply Subtype.ext
  change (↑x + ↑y) ⋆ (↑x + ↑y) = ↑x ⋆ ↑x + ↑y ⋆ ↑y + (↑y ⋆ ↑x - ↑x ⋆ ↑y)
  simp only [map_add, LinearMap.add_apply]
  have h := torus_add_self (↑x ⋆ ↑y)
  rw [sub_eq_add_neg, ← eq_neg_of_add_eq_zero_left h]
  abel

theorem restrictedSquare_bracket (x y : ZeroConstant) :
    ⁅restrictedSquare x, y⁆ = ⁅x, ⁅x, y⁆⁆ := by
  apply Subtype.ext
  change (↑x ⋆ ↑x) ⋆ ↑y - ↑y ⋆ (↑x ⋆ ↑x) =
    ↑x ⋆ (↑x ⋆ ↑y - ↑y ⋆ ↑x) - (↑x ⋆ ↑y - ↑y ⋆ ↑x) ⋆ ↑x
  simp only [map_sub, LinearMap.sub_apply, twistedMul_assoc]
  have neg_eq (z : Torus) : -z = z :=
    (eq_neg_of_add_eq_zero_left (torus_add_self z)).symm
  simp only [sub_eq_add_neg, neg_eq]
  let a := twistedMul x (twistedMul x y)
  let b := twistedMul y (twistedMul x x)
  let c := twistedMul x (twistedMul y x)
  change a + b = a + c + (c + b)
  calc
    a + b = (a + b) + (c + c) := by rw [torus_add_self, add_zero]
    _ = _ := by abel

end MO334168
