import Mathlib

namespace MO495690

open scoped commutatorElement

theorem vector_mul (x y : Kernel) : (x*y).vector = x.vector+y.vector := rfl
theorem vector_inv (x : Kernel) : x⁻¹.vector = -x.vector := rfl
theorem vector_one : (1 : Kernel).vector = 0 := rfl

theorem commutes_of_vector_zero {x : Kernel} (hx : x.vector = 0) (y : Kernel) :
    x*y = y*x := by
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [commutator_coordinates, hx, cocycle_zero_left, cocycle_zero_right, sub_zero]
  rfl

theorem vector_zero_of_commutes {x : Kernel} (hx : ∀ y : Kernel, x*y = y*x) :
    x.vector = 0 := by
  have hh (j k : Coord) :
      cocycle x.vector (basis j) k - cocycle (basis j) x.vector k = 0 := by
    have hc := commutatorElement_eq_one_iff_mul_comm.mpr (hx (vectorBasis j))
    rw [commutator_coordinates] at hc
    exact congrArg (fun z : Kernel => z.central k) hc
  funext i
  fin_cases i
  · have h := hh 1 2
    simpa [cocycle, basis, weight, Fin.sum_univ_succ, Pi.single_apply] using h
  · have h := hh 0 2
    simpa [cocycle, basis, weight, Fin.sum_univ_succ, Pi.single_apply] using h
  · have h := hh 0 3
    simpa [cocycle, basis, weight, Fin.sum_univ_succ, Pi.single_apply] using h
  · have h := hh 0 4
    simpa [cocycle, basis, weight, Fin.sum_univ_succ, Pi.single_apply] using h
  · have h := hh 0 5
    simpa [cocycle, basis, weight, Fin.sum_univ_succ, Pi.single_apply] using h
  · have h := hh 1 0
    simpa [cocycle, basis, weight, Fin.sum_univ_succ, Pi.single_apply] using h

theorem vector_zero_map (g : MulAut Kernel) {x : Kernel} (hx : x.vector = 0) :
    (g x).vector = 0 := by
  apply vector_zero_of_commutes
  intro y
  obtain ⟨z, rfl⟩ := g.surjective y
  rw [← map_mul, ← map_mul, commutes_of_vector_zero hx]

theorem vector_map_eq (g : MulAut Kernel) {x y : Kernel} (h : x.vector = y.vector) :
    (g x).vector = (g y).vector := by
  have hx : (x*y⁻¹).vector = 0 := by rw [vector_mul, vector_inv, h, add_neg_cancel]
  have hg := vector_zero_map g hx
  rw [map_mul, map_inv, vector_mul, vector_inv, ← sub_eq_add_neg] at hg
  exact sub_eq_zero.mp hg

noncomputable def induced (g : MulAut Kernel) : V →ₗ[F] V :=
  AddMonoidHom.toZModLinearMap 197 {
    toFun := fun v => (g ⟨v,0⟩).vector
    map_zero' := by
      change (g 1).vector = 0
      rw [map_one, vector_one]
    map_add' := fun u v => by
      calc
        (g ⟨u+v,0⟩).vector = (g (⟨u,0⟩ * ⟨v,0⟩)).vector := vector_map_eq g rfl
        _ = _ := by rw [map_mul, vector_mul] }

theorem induced_vector (g : MulAut Kernel) (x : Kernel) :
    induced g x.vector = (g x).vector :=
  vector_map_eq g rfl

theorem induced_injective (g : MulAut Kernel) : Function.Injective (induced g) := by
  intro u v h
  have he : (g ⟨u,0⟩).vector = (g ⟨v,0⟩).vector := h
  have hh := vector_map_eq g.symm he
  simpa using hh

end MO495690
