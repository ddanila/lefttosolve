import ShellSeries
import Mathlib.Data.List.Count
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace A299898

open OMA.S_oeis_a299898 PowerSeries

def commonPeriods : List ℕ := [9, 9, 9, 12, 12, 12, 16, 16, 16, 21, 21, 21, 30, 30, 30]

def allowedPeriods : List ℕ := [9, 12, 16, 21, 30]

theorem all_periods_allowed :
    cones.all (fun c => (List.finRange 3).all
      (fun i => allowedPeriods.contains (c.ray i).length)) = true := by
  decide +kernel

theorem chart_period_count_le (c : Cone) (hc : c ∈ cones) (mask : Fin 3 → ℤ) (d : ℕ) :
    (chartPeriods c mask).count d ≤ commonPeriods.count d := by
  by_cases present : d ∈ chartPeriods c mask
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp present
    have period : (c.ray i).length ∈ allowedPeriods := List.contains_iff_mem.mp
      (List.all_eq_true.mp (List.all_eq_true.mp all_periods_allowed c hc) i (List.mem_finRange i))
    have len : (chartPeriods c mask).length ≤ 3 := by
      simpa [chartPeriods, supportOrder] using
        List.length_filter_le (l := List.finRange 3) (p := fun j => decide (0 < mask j))
    have countEq : commonPeriods.count (c.ray i).length = 3 := by
      simp only [allowedPeriods, List.mem_cons, List.not_mem_nil, or_false] at period
      rcases period with e | e | e | e | e <;> rw [e] <;> decide
    rw [countEq]
    exact List.count_le_length.trans len
  · rw [List.count_eq_zero_of_not_mem present]
    exact Nat.zero_le _

theorem common_perm (c : Cone) (hc : c ∈ cones) (mask : Fin 3 → ℤ) :
    commonPeriods.Perm (chartPeriods c mask ++ commonPeriods.diff (chartPeriods c mask)) := by
  apply List.perm_iff_count.mpr
  intro d
  rw [List.count_append, List.count_diff]
  have bound := chart_period_count_le c hc mask d
  omega

theorem rayDenominator_eq_prod (ds : List ℕ) :
    rayDenominator ds = (ds.map fun d => 1 - (X : Series)^d).prod := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [rayDenominator, ih]

theorem rayDenominator_append (ds es : List ℕ) :
    rayDenominator (ds ++ es) = rayDenominator ds * rayDenominator es := by
  simp [rayDenominator_eq_prod]

theorem rayDenominator_perm {ds es : List ℕ} (eq : ds.Perm es) :
    rayDenominator ds = rayDenominator es := by
  rw [rayDenominator_eq_prod, rayDenominator_eq_prod]
  exact (eq.map _).prod_eq

abbrev IntPoly := Polynomial ℤ

noncomputable def evaluate : IntPoly →+* Series :=
  Polynomial.eval₂RingHom (Int.castRingHom Series) PowerSeries.X

@[simp] theorem evaluate_X : evaluate Polynomial.X = (PowerSeries.X : Series) :=
  Polynomial.eval₂_X _ _

noncomputable def periodPoly : List ℕ → IntPoly
  | [] => 1
  | d :: ds => (1 - Polynomial.X^d) * periodPoly ds

@[simp] theorem evaluate_periodPoly (ds : List ℕ) :
    evaluate (periodPoly ds) = rayDenominator ds := by
  induction ds with
  | nil => simp [periodPoly, rayDenominator]
  | cons d ds ih =>
    simp only [periodPoly, rayDenominator, map_mul, map_sub, map_one, map_pow, ih, evaluate_X]

noncomputable def clearedChart (u : ℕ) (c : Cone) (mask : Fin 3 → ℤ) : IntPoly :=
  Polynomial.X^(baseDistance u (c.point (supportCoordinate mask))) *
    periodPoly (commonPeriods.diff (chartPeriods c mask))

theorem clear_chart (u : ℕ) (c : Cone) (hc : c ∈ cones) (mask : Fin 3 → ℤ) :
    rayDenominator commonPeriods * chartContribution u c mask = evaluate (clearedChart u c mask) := by
  let ds := chartPeriods c mask
  let es := commonPeriods.diff ds
  have factors : rayDenominator commonPeriods = rayDenominator ds * rayDenominator es :=
    (rayDenominator_perm (common_perm c hc mask)).trans (rayDenominator_append _ _)
  rw [factors, chartContribution, clearedChart, map_mul, map_pow, evaluate_periodPoly, evaluate_X]
  change (rayDenominator ds * rayDenominator es) *
    ((X : Series)^(baseDistance u (c.point (supportCoordinate mask))) * rayProduct ds) =
      (X : Series)^(baseDistance u (c.point (supportCoordinate mask))) * rayDenominator es
  calc
    _ = (rayDenominator ds * rayProduct ds) *
        ((X : Series)^(baseDistance u (c.point (supportCoordinate mask))) * rayDenominator es) := by ring
    _ = _ := by rw [rayProduct_cancel ds (chartPeriods_positive c hc mask), one_mul]

noncomputable def clearedFace (u : ℕ) (f : Finset Ray) : IntPoly :=
  match chartFor f with
  | none => 0
  | some chart => clearedChart u chart.1 chart.2

noncomputable def clearedSum : IntPoly :=
  ∑ u ∈ quotientIndices, ∑ f ∈ openFaces, clearedFace u f

theorem clear_face (u : ℕ) (f : Finset Ray) :
    rayDenominator commonPeriods * faceContribution u f = evaluate (clearedFace u f) := by
  cases h : chartFor f with
  | none => simp [faceContribution, clearedFace, h]
  | some c =>
    rw [faceContribution, clearedFace, h]
    exact clear_chart u c.1 (chartFor_sound h).1 c.2

theorem clear_faceSum : rayDenominator commonPeriods * faceSum = evaluate clearedSum := by
  simp only [faceSum, clearedSum, Finset.mul_sum, map_sum, clear_face]

noncomputable def numeratorPoly : IntPoly :=
  let x : IntPoly := Polynomial.X
  1 + 3*x + 5*x^2 + 7*x^3 + 11*x^4 + 17*x^5 + 22*x^6 + 27*x^7 +
    32*x^8 + 35*x^9 + 36*x^10 + 36*x^11 + 35*x^12 + 32*x^13 +
    27*x^14 + 22*x^15 + 18*x^16 + 13*x^17 + 8*x^18 + 5*x^19 + 3*x^20 + x^21

noncomputable def denominatorPoly : IntPoly :=
  let x : IntPoly := Polynomial.X
  (1-x)^3 * (1+x+x^2) * (1+x^4) * (1+x^3+x^6) *
    (1+x+x^2+x^3+x^4+x^5+x^6)

@[simp] theorem evaluate_numeratorPoly : evaluate numeratorPoly = numerator := by
  simp only [numeratorPoly, numerator, map_mul, map_pow, map_add, map_one, map_ofNat, evaluate_X]

@[simp] theorem evaluate_denominatorPoly : evaluate denominatorPoly = denominator := by
  simp only [denominatorPoly, denominator, map_mul, map_pow, map_add, map_one, map_sub, evaluate_X]

theorem rational_of_cleared_polynomial (p : IntPoly)
    (cleared : rayDenominator commonPeriods * faceSum = evaluate p)
    (identity : denominatorPoly * p = numeratorPoly * periodPoly commonPeriods) :
    denominator * faceSum = numerator := by
  have good : ∀ d ∈ commonPeriods, 0 < d := by
    intro d h
    simp [commonPeriods] at h
    rcases h with e | e | e | e | e <;> rw [e] <;> decide
  have inverse := rayProduct_cancel commonPeriods good
  have eq := congrArg evaluate identity
  simp only [map_mul, evaluate_numeratorPoly, evaluate_denominatorPoly, evaluate_periodPoly,
    ← cleared] at eq
  calc
    denominator * faceSum =
        (denominator * (rayDenominator commonPeriods * faceSum)) * rayProduct commonPeriods := by
      calc
        _ = denominator * faceSum * (rayDenominator commonPeriods * rayProduct commonPeriods) := by
          rw [inverse, mul_one]
        _ = _ := by ring
    _ = numerator := by rw [eq, mul_assoc, inverse, mul_one]

theorem rational_of_polynomial_identity
    (identity : denominatorPoly * clearedSum = numeratorPoly * periodPoly commonPeriods) :
    denominator * faceSum = numerator :=
  rational_of_cleared_polynomial clearedSum clear_faceSum identity

#print axioms rational_of_polynomial_identity

end A299898
