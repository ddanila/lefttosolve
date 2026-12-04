import OMAStatements.S_mo_334168
import QuantumTorus

namespace MO334168

open OMA.S_mo_334168 LieAlgebra PolynomialModule

private theorem jacobson_two (x y : ZeroConstant) :
    jacobsonSummand K 2 ZeroConstant x y 1 = ⁅y, x⁆ := by
  simp [jacobsonSummand, adTxAddY, adLinear, PolynomialModule.coeffLinearEquiv,
    Finsupp.lmapDomain_apply]

noncomputable instance : RestrictedLieAlgebra K 2 ZeroConstant where
  pOp := restrictedSquare
  pOp_smul := restrictedSquare_smul
  pOp_ad x := by
    apply LinearMap.ext
    intro y
    simpa only [pow_two, Module.End.mul_apply, LieAlgebra.ad_apply] using
      restrictedSquare_bracket x y
  pOp_add x y := by
    have h : Finset.Icc 1 (2 - 1) = ({1} : Finset ℕ) := by decide
    rw [h, Finset.sum_singleton, jacobson_two]
    exact restrictedSquare_add x y

end MO334168
