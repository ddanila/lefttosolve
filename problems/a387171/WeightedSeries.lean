import FamilyCount
import GapSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.LinearCombination

namespace A387171

open OMA.S_oeis_a387171 PowerSeries

noncomputable def euler (s : Series) : Series := X * derivative ℚ s

theorem coeff_euler (s : Series) (n : ℕ) :
    coeff n (euler s) = (n : ℚ) * coeff n s := by
  cases n with
  | zero => simp [euler, coeff_zero_X_mul]
  | succ n =>
    rw [euler, coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

noncomputable def gapSeries3 : Series := X^6 * geometricProduct [3,2,1]
noncomputable def gapSeries4 : Series := X^10 * geometricProduct [4,3,2,1]
noncomputable def splitSeries : Series := PowerSeries.mk fun n => (splitContribution n : ℚ)

theorem generatingFunction_decomposition :
    generatingFunction = gapSeries4 + (euler gapSeries3-gapSeries3) + splitSeries := by
  ext n
  simp only [generatingFunction, coeff_mk, map_add, map_sub, coeff_euler,
    gapSeries3, gapSeries4, coeff_gaps3, coeff_gaps4, splitSeries, a_eq_gap_counts,
    splitContribution, card_splitFamily, card_twoFullFamily]
  have multiply : ((n-1 : ℕ) : ℚ)*((gaps3 n).card : ℚ) =
      (n : ℚ)*((gaps3 n).card : ℚ) - ((gaps3 n).card : ℚ) := by
    cases n with
    | zero => decide +kernel
    | succ n =>
      rw [Nat.cast_sub (by omega : 1 ≤ n+1)]
      simp
      ring
  push_cast
  rw [multiply]
  ring

theorem derivative_geometricSeries (d : ℕ) (positive : 0 < d) :
    derivative ℚ (geometricSeries d) =
      (d : Series) * X^(d-1) * geometricSeries d ^ 2 := by
  have relation := congrArg (derivative ℚ) (geometricSeries_cancel d positive)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_one, map_sub, derivative_one,
    derivative_pow, derivative_X, mul_one, zero_sub] at relation
  calc
    _ = geometricSeries d * ((1-X^d) * derivative ℚ (geometricSeries d)) := by
      rw [← mul_assoc, mul_comm (geometricSeries d) (1-X^d),
        geometricSeries_cancel d positive, one_mul]
    _ = (d : Series) * X^(d-1) * geometricSeries d ^ 2 := by
      linear_combination geometricSeries d * relation

noncomputable def halfEuler (s : Series) : Series := C (1/2 : ℚ) * euler s

theorem coeff_halfEuler (s : Series) (n : ℕ) :
    coeff n (halfEuler s) = ((n : ℚ)/2) * coeff n s := by
  rw [halfEuler, coeff_C_mul, coeff_euler]
  ring

noncomputable def evenGeometric : Series := geometricSeries 2
noncomputable def firstEvenPowers : Series := halfEuler evenGeometric
noncomputable def secondEvenPowers : Series := halfEuler firstEvenPowers
noncomputable def thirdEvenPowers : Series := halfEuler secondEvenPowers

theorem coeff_evenPowers (n : ℕ) :
    coeff n firstEvenPowers = (if 2 ∣ n then (n : ℚ)/2 else 0) ∧
    coeff n secondEvenPowers = (if 2 ∣ n then ((n : ℚ)/2)^2 else 0) ∧
    coeff n thirdEvenPowers = (if 2 ∣ n then ((n : ℚ)/2)^3 else 0) := by
  simp only [firstEvenPowers, secondEvenPowers, thirdEvenPowers, coeff_halfEuler,
    evenGeometric, geometricSeries, coeff_mk]
  split <;> (refine ⟨?_, ?_, ?_⟩) <;> ring

private theorem half_add_half : C (1/2 : ℚ) + C (1/2 : ℚ) = (1 : Series) := by
  rw [← map_add]
  norm_num

theorem firstEvenPowers_eq :
    firstEvenPowers = X^2 * evenGeometric^2 := by
  rw [firstEvenPowers, halfEuler, euler, evenGeometric, derivative_geometricSeries 2 (by decide)]
  norm_num [Nat.reduceSub]
  linear_combination (X^2 * geometricSeries 2 ^ 2) * half_add_half

theorem secondEvenPowers_eq :
    secondEvenPowers = X^2 * evenGeometric^2 + 2*X^4*evenGeometric^3 := by
  rw [secondEvenPowers, firstEvenPowers_eq, halfEuler, euler]
  simp only [Derivation.leibniz, smul_eq_mul, derivative_pow, derivative_X, Nat.reduceSub, mul_one]
  rw [evenGeometric, derivative_geometricSeries 2 (by decide)]
  linear_combination (X^2 * geometricSeries 2 ^ 2 + 2*X^4*geometricSeries 2 ^ 3) * half_add_half

theorem thirdEvenPowers_eq :
    thirdEvenPowers = X^2 * evenGeometric^2 + 6*X^4*evenGeometric^3 + 6*X^6*evenGeometric^4 := by
  have zero : derivative ℚ (2 : Series) = 0 := (derivative ℚ).map_natCast 2
  rw [thirdEvenPowers, secondEvenPowers_eq, halfEuler, euler]
  simp only [map_add, Derivation.leibniz, smul_eq_mul, derivative_pow, derivative_X,
    Nat.reduceSub, mul_one, zero, mul_zero, add_zero]
  rw [evenGeometric, derivative_geometricSeries 2 (by decide)]
  linear_combination (X^2 * geometricSeries 2 ^ 2 + 6*X^4*geometricSeries 2 ^ 3 +
    6*X^6*geometricSeries 2 ^ 4) * half_add_half

theorem splitSeries_eq :
    splitSeries = X^2*(4*thirdEvenPowers-firstEvenPowers) +
      X*(4*thirdEvenPowers-C (9/2)*secondEvenPowers+C (1/2)*firstEvenPowers) := by
  ext n
  have four (s : Series) (k : ℕ) : coeff k (4*s) = 4*coeff k s := by
    have eq : (4 : Series) = C (4 : ℚ) := (map_natCast (C : ℚ →+* Series) 4).symm
    rw [eq, coeff_C_mul]
  simp only [splitSeries, coeff_mk, map_add, coeff_X_pow_mul']
  by_cases atZero : n = 0
  · subst n
    rw [show splitContribution 0 = 0 by decide +kernel, coeff_zero_X_mul]
    simp
  have one : 1 ≤ n := by omega
  rw [show (X : Series) = X^1 by simp, coeff_X_pow_mul', if_pos one]
  simp only [map_add, map_sub, coeff_C_mul, four]
  by_cases even : 2 ∣ n
  · obtain ⟨k, nform⟩ := even
    have kpos : 0 < k := by omega
    let t := k-1
    have ne : n = 2*t+2 := by dsimp [t]; omega
    rw [ne, splitContribution_even, if_pos (by omega : 2 ≤ 2*t+2),
      show 2*t+2-2 = 2*t by omega, show 2*t+2-1 = 2*t+1 by omega]
    simp only [(coeff_evenPowers (2*t)).1, (coeff_evenPowers (2*t)).2.2,
      (coeff_evenPowers (2*t+1)).1, (coeff_evenPowers (2*t+1)).2.1,
      (coeff_evenPowers (2*t+1)).2.2,
      if_pos (show 2 ∣ 2*t from dvd_mul_right _ _),
      if_neg (show ¬ 2 ∣ 2*t+1 by omega)]
    push_cast
    ring
  · let t := n/2
    have no : n = 2*t+1 := by dsimp [t]; omega
    rw [no, splitContribution_odd, show 2*t+1-1 = 2*t by omega]
    have vanish :
        (if 2 ≤ 2*t+1 then 4*coeff (2*t+1-2) thirdEvenPowers -
          coeff (2*t+1-2) firstEvenPowers else 0) = 0 := by
      split
      · rename_i enough
        have odd : ¬ 2 ∣ 2*t+1-2 := by omega
        rw [(coeff_evenPowers _).1, (coeff_evenPowers _).2.2]
        simp only [if_neg odd, mul_zero, sub_self]
      · rfl
    rw [vanish]
    simp only [(coeff_evenPowers (2*t)).1, (coeff_evenPowers (2*t)).2.1,
      (coeff_evenPowers (2*t)).2.2, if_pos (show 2 ∣ 2*t from dvd_mul_right _ _)]
    push_cast
    ring

#print axioms generatingFunction_decomposition
#print axioms thirdEvenPowers_eq
#print axioms splitSeries_eq

end A387171
