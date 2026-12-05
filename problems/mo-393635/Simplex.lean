import Mathlib

open CategoryTheory
open scoped BigOperators

namespace AlgebraicSimplex

universe u

abbrev CoordinateRing (m : ℕ) := MvPolynomial (Fin m) (ULift ℤ)

/-- Eliminate coordinate zero using the relation that all coordinates sum to one. -/
noncomputable def barycentric (m : ℕ) : Fin (m + 1) → CoordinateRing m :=
  Fin.cases (1 - ∑ j : Fin m, MvPolynomial.X j) MvPolynomial.X

@[simp] theorem sum_barycentric (m : ℕ) :
    ∑ j : Fin (m + 1), barycentric m j = 1 := by
  rw [Fin.sum_univ_succ]
  simp [barycentric]

/-- Pulling back a vertex coordinate adds the coordinates in its fiber. -/
noncomputable def fiberCoordinate {m n : ℕ}
    (f : Fin (m + 1) → Fin (n + 1)) (i : Fin (n + 1)) : CoordinateRing m :=
  ∑ j : Fin (m + 1), if f j = i then barycentric m j else 0

@[simp] theorem sum_fiberCoordinate {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    ∑ i : Fin (n + 1), fiberCoordinate f i = 1 := by
  unfold fiberCoordinate
  rw [Finset.sum_comm]
  simp

noncomputable def pullback {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    CoordinateRing n →+* CoordinateRing m :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun j => fiberCoordinate f j.succ)

@[simp] theorem pullback_barycentric {m n : ℕ}
    (f : Fin (m + 1) → Fin (n + 1)) (i : Fin (n + 1)) :
    pullback f (barycentric n i) = fiberCoordinate f i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · have total := sum_fiberCoordinate f
    rw [Fin.sum_univ_succ] at total
    simp [barycentric, pullback, map_sum]
    exact sub_eq_of_eq_add total.symm
  · simp [barycentric, pullback]

@[simp] theorem fiberCoordinate_id (m : ℕ) (i : Fin (m + 1)) :
    fiberCoordinate id i = barycentric m i := by
  simp [fiberCoordinate]

@[simp] theorem pullback_id (m : ℕ) : pullback (m := m) id = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [pullback]
  · intro j
    simpa [barycentric] using pullback_barycentric (m := m) id j.succ

theorem pullback_fiberCoordinate {l m n : ℕ} (f : Fin (l + 1) → Fin (m + 1))
    (g : Fin (m + 1) → Fin (n + 1)) (i : Fin (n + 1)) :
    pullback f (fiberCoordinate g i) = fiberCoordinate (g ∘ f) i := by
  simp only [fiberCoordinate, map_sum, apply_ite (pullback f), map_zero, pullback_barycentric]
  rw [show (∑ k : Fin (m + 1), if g k = i then
      (∑ j : Fin (l + 1), if f j = k then barycentric l j else 0) else 0) =
      (∑ k : Fin (m + 1), ∑ j : Fin (l + 1),
        if g k = i then if f j = k then barycentric l j else 0 else 0) by
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : g k = i <;> simp [h]]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (∑ k : Fin (m + 1),
      if g k = i then if f j = k then barycentric l j else 0 else 0) =
      (∑ k : Fin (m + 1), if f j = k then
        (if g k = i then barycentric l j else 0) else 0) by
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : f j = k <;> simp [h]]
  simp

theorem pullback_comp {l m n : ℕ} (f : Fin (l + 1) → Fin (m + 1))
    (g : Fin (m + 1) → Fin (n + 1)) :
    pullback (g ∘ f) = (pullback f).comp (pullback g) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [pullback]
  · intro j
    simpa [barycentric, pullback, RingHom.comp_apply] using
      (pullback_fiberCoordinate f g j.succ).symm

/-- The simplex operators act contravariantly on the affine coordinate rings. -/
noncomputable def coordinateRings : SimplexCategoryᵒᵖ ⥤ CommRingCat where
  obj m := CommRingCat.of (CoordinateRing m.unop.len)
  map f := CommRingCat.ofHom (pullback f.unop.toOrderHom)
  map_id m := by
    change CommRingCat.ofHom (pullback (m := m.unop.len) id) = _
    rw [pullback_id]
    rfl
  map_comp f g := by
    change CommRingCat.ofHom (pullback (f.unop.toOrderHom ∘ g.unop.toOrderHom)) = _
    rw [pullback_comp]
    rfl

noncomputable def schemes : SimplexCategory ⥤ AlgebraicGeometry.Scheme :=
  coordinateRings.rightOp ⋙ AlgebraicGeometry.Scheme.Spec

/-- A tuple summing to one lands in the boundary precisely when it lands in some facet. -/
theorem boundary_iff {m k : ℕ} (coordinates : Fin k → CoordinateRing.{u} m) :
    (∏ i, coordinates i) = 0 ↔ ∃ i, coordinates i = 0 := by
  let : IsDomain (ULift.{u} ℤ) := ULift.ringEquiv.injective.isDomain _
  rw [Finset.prod_eq_zero_iff]
  simp

end AlgebraicSimplex
