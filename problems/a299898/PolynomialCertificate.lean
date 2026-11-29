import PolynomialLists
import Mathlib.Data.List.Dedup
import Mathlib.Order.Interval.Finset.Nat

namespace A299898

open Coefficients OMA.S_oeis_a299898

def sumCodes : List Code → Code
  | [] => []
  | p :: ps => add p (sumCodes ps)

theorem denote_sumCodes (ps : List Code) :
    denote (sumCodes ps) = (ps.map denote).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [sumCodes, ih]

def polynomialForChart (chart : FaceChart) : Code :=
  let representative := chart.1.point (supportCoordinate chart.2)
  multiply (sumCodes ((List.range' 1 72).map fun u =>
    monomial (baseDistance u representative)))
    (factors (commonPeriods.diff (chartPeriods chart.1 chart.2)))

theorem denote_polynomialForChart (chart : FaceChart) :
    denote (polynomialForChart chart) =
      ∑ u ∈ quotientIndices, clearedChart u chart.1 chart.2 := by
  simp only [polynomialForChart, denote_multiply, denote_sumCodes, List.map_map,
    Function.comp_def, denote_monomial, denote_factors, clearedChart, ← Finset.sum_mul]
  congr 1

def polynomialForFace (f : Finset Ray) : Code :=
  match chartFor f with
  | none => []
  | some chart => polynomialForChart chart

theorem denote_polynomialForFace (f : Finset Ray) :
    denote (polynomialForFace f) = ∑ u ∈ quotientIndices, clearedFace u f := by
  cases h : chartFor f with
  | none => simp [polynomialForFace, clearedFace, h, denote]
  | some chart => simpa [polynomialForFace, clearedFace, h] using denote_polynomialForChart chart

def chartRepresentative (chart : FaceChart) : Vec :=
  chart.1.point (supportCoordinate chart.2)

theorem representative_identifies_face (pairs : PairsChecked) (chart : FaceChart)
    (member : chart.1 ∈ cones) :
    faceAt (chartRepresentative chart) = chartFace chart := by
  rw [chartRepresentative, faceAt_of_cone pairs _ chart.1 member _ rfl]
  · exact coneFace_support chart.1 chart.2
  · intro i
    unfold supportCoordinate
    split <;> decide

theorem same_face_representative (a b : FaceChart) (ha : a.1 ∈ cones) (hb : b.1 ∈ cones)
    (faces : chartFace a = chartFace b) : chartRepresentative a = chartRepresentative b := by
  have sum (chart : FaceChart) (mem : chart.1 ∈ cones) (axis : Vec → ℤ)
      (axisAdd : ∀ v w, axis (v.add w) = axis v + axis w)
      (axisScale : ∀ t v, axis (v.scale t) = t * axis v) :
      axis (chartRepresentative chart) = ∑ r ∈ chartFace chart, axis r.vector := by
    rw [chartRepresentative, support_point_field _ _ axis axisAdd axisScale, chartFace, coneFace,
      Finset.sum_image]
    intro i _ j _ eq
    exact ray_vector_injective chart.1 (cone_det mem) (congrArg Ray.vector eq)
  apply vec_eq_of_fields
  · rw [sum a ha Vec.x (fun _ _ => rfl) (fun _ _ => rfl),
      sum b hb Vec.x (fun _ _ => rfl) (fun _ _ => rfl), faces]
  · rw [sum a ha Vec.y (fun _ _ => rfl) (fun _ _ => rfl),
      sum b hb Vec.y (fun _ _ => rfl) (fun _ _ => rfl), faces]
  · rw [sum a ha Vec.z (fun _ _ => rfl) (fun _ _ => rfl),
      sum b hb Vec.z (fun _ _ => rfl) (fun _ _ => rfl), faces]

def faceList : List (Finset Ray) := (charts.map chartFace).dedup

theorem faceList_faces : faceList.toFinset = openFaces := by
  ext f
  simp [faceList, openFaces]

def clearedCode : Code := sumCodes (faceList.map polynomialForFace)

theorem denote_clearedCode : denote clearedCode = clearedSum := by
  have dup : faceList.Nodup := List.nodup_dedup _
  rw [clearedCode, denote_sumCodes, List.map_map, ← List.sum_toFinset _ dup,
    faceList_faces, clearedSum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  exact denote_polynomialForFace f

def numeratorCode : Code :=
  [1, 3, 5, 7, 11, 17, 22, 27, 32, 35, 36, 36, 35, 32, 27, 22, 18, 13, 8, 5, 3, 1]

def denominatorCode : Code :=
  multiply (factors [1, 1, 1])
    (multiply [1, 1, 1] (multiply [1, 0, 0, 0, 1]
      (multiply [1, 0, 0, 1, 0, 0, 1] [1, 1, 1, 1, 1, 1, 1])))

theorem denote_numeratorCode : denote numeratorCode = numeratorPoly := by
  simp [numeratorCode, numeratorPoly, denote]
  ring

theorem denote_denominatorCode : denote denominatorCode = denominatorPoly := by
  simp [denominatorCode, denominatorPoly, periodPoly, denote]
  ring

def crossMultiplication : Bool :=
  truncateZeros (multiply denominatorCode clearedCode) ==
    truncateZeros (multiply numeratorCode (factors commonPeriods))

theorem crossMultiplication_sound (checked : crossMultiplication = true) :
    denominator * faceSum = numerator := by
  apply rational_of_polynomial_identity
  have equal := congrArg denote (beq_iff_eq.mp checked)
  simpa only [denote_truncateZeros, denote_multiply, denote_clearedCode,
    denote_numeratorCode, denote_denominatorCode, denote_factors] using equal

#print axioms crossMultiplication_sound
#print axioms same_face_representative

end A299898
