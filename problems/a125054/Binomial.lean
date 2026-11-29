import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Data.Nat.Choose.Sum
import Moments

/-! The binomial transform adds the identity to the tangent moment operator. -/

namespace A125054

open Finset

def tangentLinear : Module.End ℕ Vector where
  toFun := tangentOperator
  map_add' v w := by
    funext n
    cases n <;> simp [tangentOperator, lower, upper, Pi.add_apply] <;> ring
  map_smul' k v := by
    funext n
    cases n <;> simp [tangentOperator, lower, upper, Pi.smul_apply, smul_eq_mul] <;> ring

theorem iterate_end_pow (e : Module.End ℕ Vector) (n : Nat) (v : Vector) :
    iterate e n v = (e^n) v := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => rw [iterate, ih, pow_succ', Module.End.mul_apply]

theorem original_binomial (n : Nat) :
    moment original n = ∑ k ∈ range (n+1), n.choose k * moment tangentOperator k := by
  have h : original = ⇑(tangentLinear + 1) := by
    funext v i
    change v i + tangentOperator v i = tangentOperator v i + v i
    omega
  rw [moment, h]
  rw [iterate_end_pow, (Commute.one_right tangentLinear).add_pow]
  simp only [one_pow, mul_one, LinearMap.sum_apply, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Module.End.mul_apply, Module.End.natCast_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    ← iterate_end_pow]
  rfl

theorem original_binomial_derivative (n : Nat) :
    moment original n = ∑ k ∈ range (n+1), n.choose k * moment derivativeStep (2*k) := by
  rw [original_binomial]
  simp only [tangent_moments]

#print axioms original_binomial_derivative

end A125054
