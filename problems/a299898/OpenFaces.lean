import GlobalDistance
import Mathlib.Tactic.FinCases

namespace A299898

def coneFace (c : Cone) (x : Fin 3 → ℤ) : Finset Ray :=
  (positiveIndices x).image c.ray

theorem ray_eq_of_shared (a b : Cone) (ha : a ∈ cones) (hb : b ∈ cones)
    (i j : Fin 3) (shared : a.shared b i = some j) :
    a.ray i = b.ray j := by
  have len := ray_length_eq a b ha hb i j shared
  have vec := shared_vector shared
  generalize a.ray i = r at len vec ⊢
  generalize b.ray j = s at len vec ⊢
  cases r
  cases s
  simp_all [Ray.vector]

theorem coneFace_eq (pairs : PairsChecked) (a b : Cone) (ha : a ∈ cones) (hb : b ∈ cones)
    (x y : Fin 3 → ℤ) (same : a.point x = b.point y)
    (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k) : coneFace a x = coneFace b y := by
  have sub (c d : Cone) (hc : c ∈ cones) (hd : d ∈ cones) (v w : Fin 3 → ℤ)
      (eq : c.point v = d.point w) (hnv : ∀ k, 0 ≤ v k) (hnw : ∀ k, 0 ≤ w k) :
      coneFace c v ⊆ coneFace d w := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨j, shared, positive⟩ := positive_coordinate_shared c d (pairs c d hc hd)
      (cone_det hd) v w eq hnv hnw i ((mem_positiveIndices v i).mp hi)
    exact Finset.mem_image.mpr ⟨j, (mem_positiveIndices w j).mpr positive,
      (ray_eq_of_shared c d hc hd i j shared).symm⟩
  exact Finset.Subset.antisymm (sub a b ha hb x y same hx hy) (sub b a hb ha y x same.symm hy hx)

def supportMasks : List (Fin 3 → ℤ) :=
  (List.range 2).flatMap fun (x : ℕ) => (List.range 2).flatMap fun (y : ℕ) =>
    (List.range 2).map fun (z : ℕ) => ![(x : ℤ), (y : ℤ), (z : ℤ)]

theorem support_mem_masks (x : Fin 3 → ℤ) : supportCoordinate x ∈ supportMasks := by
  have bound (k : Fin 3) : supportCoordinate x k = 0 ∨ supportCoordinate x k = 1 := by
    unfold supportCoordinate
    split <;> simp
  have castEq (k : Fin 3) :
      ((supportCoordinate x k).toNat : ℤ) = supportCoordinate x k := by
    rcases bound k with eq | eq <;> simp [eq]
  have lt (k : Fin 3) : (supportCoordinate x k).toNat < 2 := by
    rcases bound k with eq | eq <;> simp [eq]
  simp only [supportMasks, List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨(supportCoordinate x 0).toNat, lt 0, (supportCoordinate x 1).toNat, lt 1,
    (supportCoordinate x 2).toNat, lt 2, ?_⟩
  funext k
  fin_cases k <;> simp [castEq]

theorem coneFace_support (c : Cone) (x : Fin 3 → ℤ) :
    coneFace c (supportCoordinate x) = coneFace c x := by
  have support : positiveIndices (supportCoordinate x) = positiveIndices x := by
    ext k
    by_cases h : 0 < x k <;> simp [supportCoordinate, h]
  rw [coneFace, coneFace, support]

abbrev FaceChart := Cone × (Fin 3 → ℤ)

def charts : List FaceChart :=
  cones.flatMap fun c => supportMasks.map fun x => (c, x)

def chartFace (chart : FaceChart) : Finset Ray := coneFace chart.1 chart.2

def openFaces : Finset (Finset Ray) := (charts.map chartFace).toFinset

theorem coneFace_listed (c : Cone) (hc : c ∈ cones) (x : Fin 3 → ℤ) :
    coneFace c x ∈ openFaces := by
  rw [← coneFace_support c x]
  exact List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨(c, supportCoordinate x), List.mem_flatMap.mpr
      ⟨c, hc, List.mem_map.mpr ⟨supportCoordinate x, support_mem_masks x, rfl⟩⟩, rfl⟩)

def chartFor (f : Finset Ray) : Option FaceChart :=
  charts.find? fun chart => decide (chartFace chart = f)

theorem chartFor_sound {f : Finset Ray} {chart : FaceChart} (h : chartFor f = some chart) :
    chart.1 ∈ cones ∧ chart.2 ∈ supportMasks ∧ chartFace chart = f := by
  have mem : chart ∈ charts := List.mem_of_find?_eq_some h
  obtain ⟨c, hc, mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
  exact ⟨hc, hx, of_decide_eq_true
    (List.find?_some (p := fun c => decide (chartFace c = f)) h)⟩

theorem chartFor_exists {f : Finset Ray} (hf : f ∈ openFaces) : ∃ chart, chartFor f = some chart := by
  obtain ⟨chart, member, eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hf)
  cases h : chartFor f with
  | some c => exact ⟨c, rfl⟩
  | none =>
    exact False.elim ((List.find?_eq_none.mp h chart member) (decide_eq_true eq))

noncomputable def faceAt (z : Vec) : Finset Ray :=
  let cover := cone_coverage z
  coneFace (Classical.choose cover) (Classical.choose (Classical.choose_spec cover).2)

theorem faceAt_of_cone (pairs : PairsChecked) (z : Vec) (c : Cone) (hc : c ∈ cones)
    (x : Fin 3 → ℤ) (point : c.point x = z) (nonneg : ∀ k, 0 ≤ x k) :
    faceAt z = coneFace c x := by
  let cover := cone_coverage z
  exact coneFace_eq pairs _ c (Classical.choose_spec cover).1 hc _ x
    ((Classical.choose_spec (Classical.choose_spec cover).2).1.trans point.symm)
    (Classical.choose_spec (Classical.choose_spec cover).2).2 nonneg

theorem faceAt_listed (z : Vec) : faceAt z ∈ openFaces :=
  coneFace_listed _ (Classical.choose_spec (cone_coverage z)).1 _

#print axioms chartFor_sound
#print axioms chartFor_exists
#print axioms faceAt_of_cone
#print axioms faceAt_listed

end A299898
