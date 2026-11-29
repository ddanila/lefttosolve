import PolynomialCertificate

namespace A299898

open Coefficients OMA.S_oeis_a299898

abbrev FaceEntry := Vec × ℕ × ℕ

def entriesAtX : ℤ → List (ℤ × ℤ × ℕ × ℕ)
  | -6 => [(3, -2, 4, 7), (3, -1, 6, 7), (4, -3, 13, 7), (4, -1, 14, 7), (5, -3, 21, 7),
      (5, -2, 22, 7)]
  | -5 => [(3, -2, 4, 6), (3, -1, 6, 6), (4, -2, 21, 6)]
  | -4 => [(1, -2, 2, 7), (1, 1, 7, 7), (2, -3, 12, 7), (2, -1, 4, 5), (2, 1, 15, 7),
      (3, -2, 13, 5), (3, -1, 14, 5), (5, -3, 29, 7), (5, -2, 30, 7)]
  | -3 => [(-3, 1, 1, 7), (-3, 2, 3, 7), (-1, -1, 0, 7), (-1, 2, 5, 7), (1, -2, 2, 5),
      (1, -1, 2, 6), (1, 0, 6, 3), (1, 1, 7, 5), (2, -4, 19, 7), (2, -2, 12, 6),
      (2, -1, 4, 4), (2, 0, 14, 3), (2, 2, 23, 7), (3, -2, 21, 3), (3, -1, 22, 3),
      (4, -6, 27, 7), (4, -2, 29, 5), (4, 2, 31, 7), (5, -6, 42, 7), (5, -4, 44, 7),
      (5, -1, 46, 7), (5, 1, 47, 7)]
  | -2 => [(-4, 1, 9, 7), (-4, 3, 10, 7), (-3, 1, 1, 3), (-3, 2, 3, 3), (-2, -1, 8, 7),
      (-2, 1, 1, 5), (-2, 3, 11, 7), (-1, -1, 0, 3), (-1, 0, 0, 5), (-1, 1, 3, 6),
      (-1, 2, 5, 3), (0, -1, 0, 6), (0, 1, 5, 6), (1, -4, 33, 7), (1, -3, 19, 3),
      (1, -2, 12, 3), (1, -1, 2, 4), (1, 0, 6, 2), (1, 1, 15, 3), (1, 2, 23, 3),
      (1, 3, 35, 7), (2, -3, 19, 5), (2, -1, 21, 2), (2, 1, 23, 5), (3, -6, 40, 7),
      (3, -5, 27, 3), (3, -4, 27, 5), (3, -3, 42, 6), (3, -2, 29, 3), (3, -1, 30, 3),
      (3, 0, 46, 5), (3, 1, 31, 5), (3, 2, 31, 3), (3, 3, 45, 7), (4, -5, 42, 3),
      (4, -3, 44, 3), (4, -1, 46, 3), (4, 1, 47, 3), (5, -6, 55, 7), (5, -4, 57, 7),
      (5, -1, 59, 7), (5, 1, 60, 7)]
  | -1 => [(-5, 2, 17, 7), (-5, 3, 18, 7), (-4, 2, 17, 6), (-3, 1, 9, 3), (-3, 2, 10, 3),
      (-2, -2, 16, 7), (-2, 0, 8, 3), (-2, 1, 1, 1), (-2, 2, 10, 5), (-2, 4, 20, 7),
      (-1, -3, 32, 7), (-1, -2, 16, 5), (-1, -1, 8, 5), (-1, 0, 0, 1), (-1, 1, 3, 2),
      (-1, 2, 11, 5), (-1, 3, 20, 5), (-1, 4, 34, 7), (0, -2, 32, 5), (0, -1, 0, 2),
      (0, 0, 0, 4), (0, 1, 5, 2), (0, 2, 34, 5), (1, -3, 33, 3), (1, -2, 19, 1),
      (1, -1, 12, 2), (1, 0, 14, 1), (1, 1, 23, 1), (1, 2, 35, 3), (2, -4, 40, 3),
      (2, -3, 27, 1), (2, -2, 42, 2), (2, -1, 29, 1), (2, 0, 46, 1), (2, 1, 31, 1),
      (2, 2, 45, 3), (3, -6, 52, 7), (3, -5, 52, 5), (3, -4, 55, 3), (3, -3, 55, 5),
      (3, -2, 57, 5), (3, -1, 59, 5), (3, 0, 59, 3), (3, 1, 60, 3), (3, 2, 58, 5),
      (3, 3, 58, 7), (4, -6, 68, 7), (4, -2, 71, 5), (4, 2, 73, 7), (5, -3, 71, 7),
      (5, -2, 72, 7)]
  | 0 => [(-3, 1, 17, 3), (-3, 2, 18, 3), (-2, -1, 16, 3), (-2, 1, 17, 2), (-2, 3, 20, 3),
      (-1, -2, 32, 3), (-1, -1, 16, 1), (-1, 0, 8, 1), (-1, 1, 10, 1), (-1, 2, 20, 1),
      (-1, 3, 34, 3), (0, -1, 32, 1), (0, 0, 0, 0), (0, 1, 34, 1), (1, -3, 52, 3),
      (1, -2, 52, 1), (1, -1, 55, 1), (1, 0, 59, 1), (1, 1, 58, 1), (1, 2, 58, 3),
      (2, -3, 68, 3), (2, -1, 71, 1), (2, 1, 73, 3), (3, -2, 71, 3), (3, -1, 72, 3)]
  | 1 => [(-5, 2, 25, 7), (-5, 3, 26, 7), (-4, -2, 24, 7), (-4, 2, 25, 5), (-4, 6, 28, 7),
      (-3, -3, 38, 7), (-3, -2, 24, 3), (-3, -1, 24, 5), (-3, 0, 36, 5), (-3, 1, 25, 3),
      (-3, 2, 26, 3), (-3, 3, 39, 6), (-3, 4, 28, 5), (-3, 5, 28, 3), (-3, 6, 43, 7),
      (-2, -2, 38, 3), (-2, -1, 24, 1), (-2, 0, 36, 1), (-2, 1, 25, 1), (-2, 2, 39, 2),
      (-2, 3, 28, 1), (-2, 4, 43, 3), (-1, -2, 50, 5), (-1, -1, 50, 1), (-1, 0, 48, 1),
      (-1, 1, 51, 1), (-1, 2, 56, 1), (-1, 3, 56, 5), (0, -2, 61, 5), (0, -1, 61, 1),
      (0, 0, 90, 2), (0, 1, 63, 1), (0, 2, 63, 5), (1, -4, 62, 7), (1, -3, 62, 3),
      (1, -2, 77, 3), (1, -1, 86, 2), (1, 0, 88, 1), (1, 1, 81, 3), (1, 2, 64, 3),
      (1, 3, 64, 7), (2, -4, 77, 7), (2, -2, 86, 6), (2, -1, 79, 1), (2, 0, 88, 5),
      (2, 2, 81, 7), (3, -2, 79, 5), (3, -1, 80, 5), (4, -2, 79, 3), (5, -3, 79, 7),
      (5, -2, 80, 7)]
  | 2 => [(-5, -1, 36, 7), (-5, 1, 37, 7), (-5, 4, 39, 7), (-5, 6, 41, 7), (-4, -1, 36, 3),
      (-4, 1, 37, 3), (-4, 3, 39, 3), (-4, 5, 41, 3), (-3, -3, 50, 7), (-3, -2, 50, 3),
      (-3, -1, 48, 5), (-3, 0, 48, 3), (-3, 1, 49, 3), (-3, 2, 51, 3), (-3, 3, 51, 5),
      (-3, 4, 53, 2), (-3, 5, 56, 3), (-3, 6, 56, 7), (-2, -1, 65, 3), (-2, 1, 66, 1),
      (-2, 3, 70, 5), (-1, -3, 61, 7), (-1, -2, 61, 3), (-1, -1, 74, 3), (-1, 0, 82, 1),
      (-1, 1, 84, 2), (-1, 2, 78, 3), (-1, 3, 63, 3), (-1, 4, 63, 7), (0, -1, 90, 6),
      (0, 1, 95, 6), (1, -2, 86, 3), (1, -1, 92, 5), (1, 0, 96, 3), (1, 1, 89, 3),
      (2, -3, 86, 7), (2, -1, 94, 5), (2, 1, 89, 7), (3, -2, 87, 3), (3, -1, 88, 3),
      (4, -3, 87, 7), (4, -1, 88, 7)]
  | 3 => [(-5, -1, 48, 7), (-5, 1, 49, 7), (-5, 4, 51, 7), (-5, 6, 53, 6), (-5, 7, 53, 3),
      (-4, -2, 65, 7), (-4, 2, 66, 5), (-4, 5, 54, 3), (-4, 6, 69, 6), (-3, 1, 66, 3),
      (-3, 2, 67, 3), (-2, -2, 74, 7), (-2, 0, 82, 3), (-2, 1, 75, 1), (-2, 2, 84, 6),
      (-2, 4, 78, 7), (-1, -1, 82, 5), (-1, 0, 90, 3), (-1, 1, 93, 6), (-1, 2, 85, 5),
      (1, -2, 92, 7), (1, 1, 97, 7), (3, -2, 94, 7), (3, -1, 96, 7)]
  | 4 => [(-7, 9, 53, 7), (-6, 7, 54, 7), (-6, 9, 69, 7), (-5, 2, 66, 7), (-5, 3, 67, 7),
      (-5, 7, 70, 7), (-3, 1, 75, 5), (-3, 2, 76, 5), (-2, -1, 82, 7), (-2, 1, 91, 5),
      (-2, 3, 85, 7), (-1, -1, 90, 7), (-1, 2, 95, 7)]
  | 5 => [(-4, 2, 75, 3), (-3, 1, 83, 3), (-3, 2, 84, 3)]
  | 6 => [(-5, 2, 75, 7), (-5, 3, 76, 7), (-4, 1, 83, 7), (-4, 3, 84, 7), (-3, 1, 91, 7),
      (-3, 2, 93, 7)]
  | _ => []

def entries : List FaceEntry :=
  (List.range 13).flatMap fun (i : ℕ) =>
    let x := (i : ℤ)-6
    (entriesAtX x).map fun (y, z, c, m) => (⟨x, y, z⟩, c, m)

def decodeEntry (entry : FaceEntry) : Option FaceChart := do
  let c ← cones[entry.2.1]?
  let m ← supportMasks[entry.2.2]?
  pure (c, m)

def goodEntry (entry : FaceEntry) : Bool :=
  match decodeEntry entry with
  | none => false
  | some chart => decide (chartRepresentative chart = entry.1)

def representativeListed (z : Vec) : Bool :=
  decide (-6 ≤ z.x ∧ z.x ≤ 6) &&
    (entriesAtX z.x).any fun (y, w, _, _) => decide (z.y = y ∧ z.z = w)

set_option Elab.async false in
set_option maxHeartbeats 0 in
theorem all_entries_valid : entries.all goodEntry = true := by decide +kernel

set_option Elab.async false in
set_option maxHeartbeats 0 in
theorem all_reps_listed :
    charts.all (fun c => representativeListed (chartRepresentative c)) = true := by
  decide +kernel

set_option Elab.async false in
set_option maxHeartbeats 0 in
theorem entries_nodup : (entries.map Prod.fst).Nodup := by decide +kernel

theorem decodeEntry_mem (e : FaceEntry) (h : decodeEntry e = some (c, mask)) :
    c ∈ cones ∧ mask ∈ supportMasks := by
  unfold decodeEntry at h
  cases a : cones[e.2.1]? <;> cases b : supportMasks[e.2.2]? <;> simp [a, b] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨List.mem_of_getElem? a, List.mem_of_getElem? b⟩

theorem decoded_rep {e : FaceEntry} {chart : FaceChart} (mem : e ∈ entries)
    (dec : decodeEntry e = some chart) : chartRepresentative chart = e.1 := by
  have ok := List.all_eq_true.mp all_entries_valid _ mem
  simpa [goodEntry, dec] using ok

theorem from_listed (z : Vec) (h : representativeListed z = true) :
    ∃ e ∈ entries, e.1 = z := by
  obtain ⟨bound, found⟩ := Bool.and_eq_true_iff.mp h
  have inRange : -6 ≤ z.x ∧ z.x ≤ 6 := of_decide_eq_true bound
  obtain ⟨⟨y, w, c, m⟩, member, equal⟩ := List.any_eq_true.mp found
  have matching : z.y = y ∧ z.z = w := of_decide_eq_true equal
  let i := (z.x+6).toNat
  have exactX : (i : ℤ)-6 = z.x := by
    have h := Int.toNat_of_nonneg (show 0 ≤ z.x+6 by omega)
    omega
  have small : i < 13 := by omega
  refine ⟨(⟨z.x,y,w⟩, c, m), List.mem_flatMap.mpr ?_, ?_⟩
  · refine ⟨i, List.mem_range.mpr small, ?_⟩
    exact List.mem_map.mpr ⟨(y,w,c,m), by rwa [exactX], by simp [exactX]⟩
  · exact vec_eq_of_fields rfl matching.1.symm matching.2.symm

def selectedCharts : List FaceChart := entries.filterMap decodeEntry

theorem selected_valid {chart : FaceChart} (mem : chart ∈ selectedCharts) :
    chart.1 ∈ cones ∧ chart.2 ∈ supportMasks := by
  obtain ⟨e, _, dec⟩ := List.mem_filterMap.mp mem
  rcases chart with ⟨c, mask⟩
  exact decodeEntry_mem e dec

theorem selected_cover (pairs : PairsChecked) (f : Finset Ray) :
    f ∈ (selectedCharts.map chartFace).toFinset ↔ f ∈ openFaces := by
  constructor
  · intro h
    obtain ⟨chart, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact coneFace_listed _ (selected_valid mem).1 _
  · intro h
    obtain ⟨chart, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    have listed := List.all_eq_true.mp all_reps_listed chart mem
    obtain ⟨entry, inEntries, rep⟩ := from_listed _ listed
    cases decoded : decodeEntry entry with
    | none =>
      have ok := List.all_eq_true.mp all_entries_valid _ inEntries
      simp [goodEntry, decoded] at ok
    | some picked =>
      have chosen : picked ∈ selectedCharts := List.mem_filterMap.mpr ⟨entry, inEntries, decoded⟩
      have same := (decoded_rep inEntries decoded).trans rep
      have chartValid : chart.1 ∈ cones := by
        obtain ⟨c, hc, member⟩ := List.mem_flatMap.mp mem
        obtain ⟨m, _, rfl⟩ := List.mem_map.mp member
        exact hc
      have face := (representative_identifies_face pairs picked (selected_valid chosen).1).symm.trans
        ((congrArg faceAt same).trans (representative_identifies_face pairs chart chartValid))
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨picked, chosen, face⟩)

theorem selected_nodup : (selectedCharts.map chartFace).Nodup := by
  change List.Pairwise (· ≠ ·) (selectedCharts.map chartFace)
  rw [List.pairwise_map, selectedCharts, List.pairwise_filterMap]
  apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp entries_nodup)
  intro e e' mem mem' distinct a da b db faceEq
  have aMem : a.1 ∈ cones := (selected_valid (List.mem_filterMap.mpr ⟨e, mem, da⟩)).1
  have bMem : b.1 ∈ cones := (selected_valid (List.mem_filterMap.mpr ⟨e', mem', db⟩)).1
  apply distinct
  exact (decoded_rep mem da).symm.trans
    ((same_face_representative a b aMem bMem faceEq).trans (decoded_rep mem' db))

theorem evaluate_chart_matches (pairs : PairsChecked) (u : ℕ) (c : FaceChart)
    (mem : c ∈ selectedCharts) :
    evaluate (clearedChart u c.1 c.2) = evaluate (clearedFace u (chartFace c)) := by
  have valid := (selected_valid mem).1
  rw [← clear_chart u c.1 valid c.2, ← clear_face]
  congr 1
  ext n
  exact (coeff_chartContribution pairs u n c.1 valid c.2).trans
    (coeff_faceContribution pairs u n (chartFace c) (coneFace_listed _ valid _)).symm

def compactCode : Code := sumCodes (selectedCharts.map polynomialForChart)

theorem evaluated_compactCode (pairs : PairsChecked) :
    evaluate (denote compactCode) = evaluate clearedSum := by
  rw [compactCode, denote_sumCodes, List.map_map]
  have foldEq :
      (selectedCharts.map (evaluate ∘ denote ∘ polynomialForChart)).sum =
        (selectedCharts.map (fun c => ∑ u ∈ quotientIndices,
          evaluate (clearedFace u (chartFace c)))).sum := by
    congr 1
    apply List.map_congr_left
    intro c h
    simp only [Function.comp_apply, denote_polynomialForChart, map_sum]
    exact Finset.sum_congr rfl (fun u _ => evaluate_chart_matches pairs u c h)
  rw [map_list_sum, List.map_map]
  change (selectedCharts.map (evaluate ∘ denote ∘ polynomialForChart)).sum = _
  rw [foldEq]
  have faces : (selectedCharts.map chartFace).toFinset = openFaces :=
    Finset.ext (selected_cover pairs)
  calc
    _ = ((selectedCharts.map chartFace).map (fun f =>
      ∑ u ∈ quotientIndices, evaluate (clearedFace u f))).sum := by
      simp only [List.map_map, Function.comp_def]
    _ = _ := by
      rw [← List.sum_toFinset _ selected_nodup, faces, clearedSum, map_sum]
      simp only [map_sum]
      rw [Finset.sum_comm]

def compactCrossMultiplication : Bool :=
  truncateZeros (multiply denominatorCode compactCode) ==
    truncateZeros (multiply numeratorCode (factors commonPeriods))

theorem compact_cross_sound (pairs : PairsChecked) (checked : compactCrossMultiplication = true) :
    denominator * faceSum = numerator := by
  apply rational_of_cleared_polynomial (denote compactCode)
  · rw [evaluated_compactCode pairs]
    exact clear_faceSum
  · have equal := congrArg denote (beq_iff_eq.mp checked)
    simpa only [denote_truncateZeros, denote_multiply, denote_numeratorCode, denote_denominatorCode,
      denote_factors] using equal

#print axioms compact_cross_sound
#print axioms selected_cover

end A299898
