import ConeCutoff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

namespace A299898

theorem vec_eq_of_fields {a b : Vec} (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) :
    a = b := by
  cases a
  cases b
  simp_all

theorem dual_dot_ray (c : Cone) (det : c.determinant = 1 ∨ c.determinant = -1)
    (i j : Fin 3) :
    (c.dual j).dot (c.ray i).vector = if i = j then 1 else 0 := by
  have sq : c.determinant ^ 2 = 1 := by rcases det with h | h <;> rw [h] <;> decide
  simp only [Cone.determinant, Ray.vector, Vec.cross, Vec.dot] at sq
  fin_cases i <;> fin_cases j <;>
    simp [Cone.dual, Cone.ray, Cone.determinant, Ray.vector, Vec.cross, Vec.dot, Vec.scale] <;>
    first | linear_combination sq | ring

theorem point_coord (c : Cone) (det : c.determinant = 1 ∨ c.determinant = -1)
    (coordinates : Fin 3 → ℤ) (j : Fin 3) :
    (c.dual j).dot (c.point coordinates) = coordinates j := by
  have e := targetRows_value c c ⟨0, 0, 0⟩ j coordinates
  have zeroDot : (c.dual j).dot ⟨0, 0, 0⟩ = 0 := by simp [Vec.dot]
  have addZero : (c.point coordinates).add ⟨0, 0, 0⟩ = c.point coordinates := by
    cases c.point coordinates
    simp [Vec.add]
  rw [addZero] at e
  change (c.dual j).dot ⟨0, 0, 0⟩ +
    (∑ i, (c.dual j).dot (c.ray i).vector * coordinates i) =
    (c.dual j).dot (c.point coordinates) at e
  rw [zeroDot, zero_add] at e
  rw [← e]
  simp [dual_dot_ray c det, ite_mul]

theorem point_of_dual (c : Cone) (det : c.determinant = 1 ∨ c.determinant = -1)
    (v : Vec) : c.point (fun i => (c.dual i).dot v) = v := by
  have sq : c.determinant ^ 2 = 1 := by rcases det with h | h <;> rw [h] <;> decide
  simp only [Cone.determinant, Ray.vector, Vec.cross, Vec.dot] at sq
  have hx : (c.point (fun i => (c.dual i).dot v)).x = v.x := by
    simp [Cone.point, Cone.dual, Cone.determinant, Ray.vector, Vec.cross, Vec.dot, Vec.scale, Vec.add]
    linear_combination v.x * sq
  have hy : (c.point (fun i => (c.dual i).dot v)).y = v.y := by
    simp [Cone.point, Cone.dual, Cone.determinant, Ray.vector, Vec.cross, Vec.dot, Vec.scale, Vec.add]
    linear_combination v.y * sq
  have hz : (c.point (fun i => (c.dual i).dot v)).z = v.z := by
    simp [Cone.point, Cone.dual, Cone.determinant, Ray.vector, Vec.cross, Vec.dot, Vec.scale, Vec.add]
    linear_combination v.z * sq
  exact vec_eq_of_fields hx hy hz

theorem shared_vector {a b : Cone} {i j : Fin 3}
    (h : a.shared b i = some j) : (a.ray i).vector = (b.ray j).vector := by
  have ok : ((a.ray i).vector == (b.ray j).vector) = true :=
    List.find?_some (p := fun k => (a.ray i).vector == (b.ray k).vector) h
  generalize (a.ray i).vector = x at ok ⊢
  generalize (b.ray j).vector = y at ok ⊢
  rcases x with ⟨ax, ay, az⟩
  rcases y with ⟨bx, byy, bz⟩
  simp [BEq.beq, instBEqVec.beq] at ok
  simp_all

def removeCoordinate (x : Fin 3 → ℤ) (i : Fin 3) : Fin 3 → ℤ :=
  fun k => x k - if k = i then 1 else 0

theorem point_remove (c : Cone) (x : Fin 3 → ℤ) (i : Fin 3) :
    c.point (removeCoordinate x i) =
      (c.point x).add ((c.ray i).vector.scale (-1)) := by
  apply vec_eq_of_fields <;> fin_cases i <;>
    simp [Cone.point, Cone.ray, Ray.vector, Vec.add, Vec.scale, removeCoordinate] <;> ring

theorem coordinates_remove (x : Fin 3 → ℤ) (i : Fin 3)
    (nonneg : ∀ j, 0 ≤ x j) (large : 2 ≤ x i) :
    (∀ j, 0 ≤ removeCoordinate x i j) ∧
      (∀ j, 0 < removeCoordinate x i j ↔ 0 < x j) := by
  constructor <;> intro j
  · by_cases h : j = i
    · subst j
      simp [removeCoordinate]
      omega
    · simpa [removeCoordinate, h] using nonneg j
  · by_cases h : j = i
    · subst j
      simp [removeCoordinate]
      omega
    · simp [removeCoordinate, h]

#print axioms point_of_dual
#print axioms point_coord

end A299898
