import ClosedFormPeriod
import PolynomialCertificate
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.IntervalCases

namespace A299898

open OMA.S_oeis_a299898 PowerSeries Coefficients Finset

def entry (p : Code) (i : ℕ) : ℤ := p[i]?.getD 0

def convolutionAt (p : Code) (f : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ range p.length, if k ≤ n then (entry p k : ℚ) * f (n-k) else 0

@[simp] theorem evaluate_denote_cons (a : ℤ) (p : Code) :
    evaluate (denote (a::p)) = C (a : ℚ) + X * evaluate (denote p) := by
  simp only [denote, map_add, map_mul, evaluate_X]
  congr 1
  change (Polynomial.C a).eval₂ (Int.castRingHom Series) X = C (a : ℚ)
  rw [Polynomial.eval₂_C]
  change (a : Series) = C (a : ℚ)
  exact (map_intCast (PowerSeries.C : ℚ →+* Series) a).symm

theorem coeff_convolutionAt (p : Code) (f : ℕ → ℚ) (n : ℕ) :
    coeff n (evaluate (denote p) * PowerSeries.mk f) = convolutionAt p f n := by
  induction p generalizing n with
  | nil => simp [denote, convolutionAt]
  | cons a p ih =>
    rw [evaluate_denote_cons, add_mul, mul_assoc, map_add, coeff_C_mul, coeff_mk]
    simp only [convolutionAt, List.length_cons, sum_range_succ', entry,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      Nat.zero_le, if_true, Nat.sub_zero]
    cases n with
    | zero =>
      rw [coeff_zero_X_mul]
      simp
    | succ n =>
      rw [coeff_succ_X_mul, ih, convolutionAt]
      simp only [entry, Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]
      ring

theorem coeff_denote_entry (p : Code) (n : ℕ) :
    coeff n (evaluate (denote p)) = (entry p n : ℚ) := by
  induction p generalizing n with
  | nil => simp [denote, entry]
  | cons a p ih =>
    rw [evaluate_denote_cons, map_add, coeff_C]
    cases n with
    | zero => simp [entry, coeff_zero_X_mul]
    | succ n => simp [entry, coeff_succ_X_mul, ih]

def denominatorMoment (j : ℕ) : ℚ :=
  ∑ k ∈ range denominatorCode.length, (entry denominatorCode k : ℚ) * (k : ℚ)^j

theorem denominator_moments :
    denominatorMoment 0 = 0 ∧ denominatorMoment 1 = 0 ∧ denominatorMoment 2 = 0 := by
  decide +kernel

theorem quadratic_annihilated (n : ℕ) (enough : denominatorCode.length ≤ n) :
    ∑ k ∈ range denominatorCode.length,
      (entry denominatorCode k : ℚ) * quadraticPart (n-k) = 0 := by
  have formula (k : ℕ) (hk : k ∈ range denominatorCode.length) :
      (entry denominatorCode k : ℚ) * quadraticPart (n-k) =
        ((entry denominatorCode k : ℚ) * (k : ℚ)^0) * quadraticPart n +
        ((entry denominatorCode k : ℚ) * (k : ℚ)^1) *
          (13/63 - (22/7 : ℚ)*(n : ℚ)) +
        ((entry denominatorCode k : ℚ) * (k : ℚ)^2) * (11/7) := by
    unfold quadraticPart
    rw [Nat.cast_sub (by have := mem_range.mp hk; omega)]
    ring
  rw [sum_congr rfl formula]
  simp only [sum_add_distrib, ← sum_mul]
  change denominatorMoment 0 * quadraticPart n +
    denominatorMoment 1 * (13/63 - (22/7 : ℚ)*(n : ℚ)) +
    denominatorMoment 2 * (11/7) = 0
  simp [denominator_moments.1, denominator_moments.2.1, denominator_moments.2.2]

theorem convolution_closedForm_large (n : ℕ) (enough : denominatorCode.length ≤ n) :
    convolutionAt denominatorCode closedForm n =
      ∑ k ∈ range denominatorCode.length, (entry denominatorCode k : ℚ) * periodicPart (n-k) := by
  have each (k : ℕ) (member : k ∈ range denominatorCode.length) :
      (if k ≤ n then (entry denominatorCode k : ℚ) * closedForm (n-k) else 0) =
        (entry denominatorCode k : ℚ) * quadraticPart (n-k) +
        (entry denominatorCode k : ℚ) * periodicPart (n-k) := by
    have smaller : k < n := (mem_range.mp member).trans_le enough
    rw [if_pos smaller.le, closedForm_parts, if_neg (by omega : n-k ≠ 0), sub_zero, mul_add]
  rw [convolutionAt, sum_congr rfl each, sum_add_distrib, quadratic_annihilated n enough, zero_add]

theorem convolution_closedForm_step (n : ℕ) (enough : denominatorCode.length ≤ n) :
    convolutionAt denominatorCode closedForm (n+504) = convolutionAt denominatorCode closedForm n := by
  rw [convolution_closedForm_large _ (by omega), convolution_closedForm_large n enough]
  apply sum_congr rfl
  intro k hk
  have le : k ≤ n := (mem_range.mp hk).le.trans enough
  rw [show n+504-k = n-k+504 by omega, periodicPart_step]

def convolutionList (f : ℕ → ℚ) : Code → ℕ → ℚ
  | [], _ => 0
  | a :: _, 0 => (a : ℚ) * f 0
  | a :: p, n+1 => (a : ℚ) * f (n+1) + convolutionList f p n

theorem convolutionList_eq (f : ℕ → ℚ) (p : Code) (n : ℕ) :
    convolutionList f p n = convolutionAt p f n := by
  induction p generalizing n with
  | nil => simp [convolutionList, convolutionAt]
  | cons a p ih =>
    simp only [convolutionAt, List.length_cons, sum_range_succ', entry,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      Nat.zero_le, if_true, Nat.sub_zero]
    cases n with
    | zero => simp [convolutionList]
    | succ n =>
      rw [convolutionList, ih, convolutionAt]
      simp only [entry, Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]
      ring

def prefixBound : ℕ := 544

def checkPrefixRow (row : ℕ) : Bool :=
  (List.range 32).all fun k =>
    let n := 32*row+k
    decide (convolutionList closedForm denominatorCode n = (entry numeratorCode n : ℚ))

section
set_option Elab.async false
set_option maxHeartbeats 0
private theorem prefix0 : checkPrefixRow 0 = true := by decide +kernel
private theorem prefix1 : checkPrefixRow 1 = true := by decide +kernel
private theorem prefix2 : checkPrefixRow 2 = true := by decide +kernel
private theorem prefix3 : checkPrefixRow 3 = true := by decide +kernel
private theorem prefix4 : checkPrefixRow 4 = true := by decide +kernel
private theorem prefix5 : checkPrefixRow 5 = true := by decide +kernel
private theorem prefix6 : checkPrefixRow 6 = true := by decide +kernel
private theorem prefix7 : checkPrefixRow 7 = true := by decide +kernel
private theorem prefix8 : checkPrefixRow 8 = true := by decide +kernel
private theorem prefix9 : checkPrefixRow 9 = true := by decide +kernel
private theorem prefix10 : checkPrefixRow 10 = true := by decide +kernel
private theorem prefix11 : checkPrefixRow 11 = true := by decide +kernel
private theorem prefix12 : checkPrefixRow 12 = true := by decide +kernel
private theorem prefix13 : checkPrefixRow 13 = true := by decide +kernel
private theorem prefix14 : checkPrefixRow 14 = true := by decide +kernel
private theorem prefix15 : checkPrefixRow 15 = true := by decide +kernel
private theorem prefix16 : checkPrefixRow 16 = true := by decide +kernel

theorem closedForm_prefix_checked (n : ℕ) (bound : n < prefixBound) :
    convolutionAt denominatorCode closedForm n = (entry numeratorCode n : ℚ) := by
  have rowBound : n/32 < 17 := by unfold prefixBound at bound; omega
  have rowChecked (row : ℕ) (small : row < 17) : checkPrefixRow row = true := by
    interval_cases row
    · exact prefix0
    · exact prefix1
    · exact prefix2
    · exact prefix3
    · exact prefix4
    · exact prefix5
    · exact prefix6
    · exact prefix7
    · exact prefix8
    · exact prefix9
    · exact prefix10
    · exact prefix11
    · exact prefix12
    · exact prefix13
    · exact prefix14
    · exact prefix15
    · exact prefix16

  have pass := rowChecked (n/32) rowBound
  have member : n%32 ∈ List.range 32 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have eq := of_decide_eq_true (List.all_eq_true.mp pass (n%32) member)
  rwa [convolutionList_eq, show 32*(n/32)+n%32 = n by omega] at eq

end

set_option maxRecDepth 4096 in
theorem convolution_closedForm (n : ℕ) :
    convolutionAt denominatorCode closedForm n = (entry numeratorCode n : ℚ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases initial : n < prefixBound
    · exact closedForm_prefix_checked n initial
    · have lower : max denominatorCode.length numeratorCode.length + 504 ≤ n := by
        exact (show max denominatorCode.length numeratorCode.length + 504 ≤ prefixBound by decide).trans
          (Nat.le_of_not_gt initial)
      let k := n-504
      have splitN : n = k+504 := by dsimp [k]; omega
      have small : k < n := by dsimp [k]; omega
      have kd : denominatorCode.length ≤ k := by
        have h := le_max_left denominatorCode.length numeratorCode.length
        omega
      have kp : numeratorCode.length ≤ k := by
        have h := le_max_right denominatorCode.length numeratorCode.length
        omega
      have z (i : ℕ) (hi : numeratorCode.length ≤ i) : entry numeratorCode i = 0 := by
        rw [entry, List.getElem?_eq_none hi]
        rfl
      rw [splitN, convolution_closedForm_step k kd, ih k small, z k kp, z (k+504) (by omega)]

noncomputable def closedSeries : Series := PowerSeries.mk closedForm

theorem closedSeries_rational : denominator * closedSeries = numerator := by
  ext n
  rw [closedSeries, ← evaluate_denominatorPoly, ← denote_denominatorCode,
    coeff_convolutionAt, ← evaluate_numeratorPoly, ← denote_numeratorCode, coeff_denote_entry,
    convolution_closedForm]

theorem closed_form_of_rational (rational : denominator * generatingFunction = numerator)
    (n : ℕ) : (a n : ℚ) = closedForm n := by
  have d0 : constantCoeff denominator ≠ 0 := by
    simp [denominator, map_sub, map_add, map_mul, map_pow, constantCoeff_X]
  have inv := PowerSeries.mul_inv_cancel denominator d0
  have equal : generatingFunction = closedSeries := by
    calc
      generatingFunction = (denominator * generatingFunction) * denominator⁻¹ := by
        rw [mul_right_comm, inv, one_mul]
      _ = (denominator * closedSeries) * denominator⁻¹ := by rw [rational, closedSeries_rational]
      _ = closedSeries := by rw [mul_right_comm, inv, one_mul]
  simpa [generatingFunction, closedSeries, coeff_mk] using congrArg (coeff n) equal

#print axioms closed_form_of_rational
#print axioms convolution_closedForm_step

end A299898
