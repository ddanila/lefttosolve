import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

namespace OMA.MO141190

open Matrix
open Matrix.SpecialLinearGroup

/-- Integer multiples of a parameter give the corresponding powers of a
transvection. -/
def transvectionFromInt {R : Type*} [CommRing R] {i j : Fin 2}
    (hij : i ≠ j) (c : R) : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) R where
  toFun n := transvection hij ((Multiplicative.toAdd n : ℤ) * c)
  map_one' := by simp
  map_mul' m n := by
    change transvection hij (((Multiplicative.toAdd m + Multiplicative.toAdd n : ℤ) : R) * c) = _
    rw [Int.cast_add, add_mul, transvection_add]

private theorem abs_lt_abs_add_twice_mul {x y n : ℤ} (hxy : |x| < |y|) (hn : n ≠ 0) :
    |y| < |x + (n * 2) * y| := by
  have hnabs := Int.one_le_abs hn
  have hscale : 2 * |y| ≤ |(n * 2) * y| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)]
    nlinarith [abs_nonneg y]
  have htriangle := abs_add_le (x + (n * 2) * y) (-x)
  have heq : x + (n * 2) * y + -x = (n * 2) * y := by ring
  rw [heq, abs_neg] at htriangle
  linarith

private theorem smul_transvection_coord {R : Type*} [CommRing R] {i j : Fin 2}
    (hij : i ≠ j) (c : R) (v : Fin 2 → R) :
    (transvection hij c • v) i = v i + c * v j ∧
      (transvection hij c • v) j = v j := by
  simp [SpecialLinearGroup.smul_def, transvection_coe, add_mulVec, single_mulVec_eq, hij.symm]

/-- Every nonzero integer power sends vectors dominated by the source
coordinate into the cone dominated by the target coordinate. -/
theorem transvectionFromInt_cone {i j : Fin 2} (hij : i ≠ j)
    (n : Multiplicative ℤ) (hn : n ≠ 1) (v : Fin 2 → ℤ)
    (hv : |v i| < |v j|) :
    |(transvectionFromInt hij (2 : ℤ) n • v) j| < |(transvectionFromInt hij (2 : ℤ) n • v) i| := by
  change |(transvection hij (Multiplicative.toAdd n * 2) • v) j| <
    |(transvection hij (Multiplicative.toAdd n * 2) • v) i|
  obtain ⟨hi, hj⟩ := smul_transvection_coord hij (Multiplicative.toAdd n * 2) v
  rw [hi, hj]
  exact abs_lt_abs_add_twice_mul hv (show Multiplicative.toAdd n ≠ 0 from hn)

private def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

private theorem eq_other {i j : Fin 2} (h : i ≠ j) : j = other i := by
  fin_cases i <;> fin_cases j <;> simp_all [other]

private theorem ne_other (i : Fin 2) : i ≠ other i := by
  fin_cases i <;> decide

/-- The upper and lower integer transvections with parameter 2. -/
def integerTransvection (i : Fin 2) : SpecialLinearGroup (Fin 2) ℤ :=
  transvection (ne_other i) 2

open Cardinal
open scoped Function Pointwise

/-- The two integer transvections freely generate their subgroup. -/
theorem injective_integer_transvection_lift :
    Function.Injective (FreeGroup.lift integerTransvection) := by
  let f (i : Fin 2) : FreeGroup Unit →* SpecialLinearGroup (Fin 2) ℤ :=
    FreeGroup.lift fun _ => integerTransvection i
  have heq : FreeGroup.lift integerTransvection =
      (Monoid.CoprodI.lift f).comp freeGroupEquivCoprodI.toMonoidHom := by
    ext i
    simp [f]
  rw [heq, MonoidHom.coe_comp]
  apply Function.Injective.comp _ freeGroupEquivCoprodI.injective
  let cone (i : Fin 2) : Set (Fin 2 → ℤ) := {v | |v (other i)| < |v i|}
  apply Monoid.CoprodI.lift_injective_of_ping_pong f _ cone
  · intro i
    refine ⟨Pi.single i 1, ?_⟩
    change |(Pi.single i 1 : Fin 2 → ℤ) (other i)| < |(Pi.single i 1 : Fin 2 → ℤ) i|
    simp [Pi.single_eq_of_ne (ne_other i).symm]
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro v hi hj
    change |v (other i)| < |v i| at hi
    change |v (other j)| < |v j| at hj
    rw [← eq_other hij] at hi
    rw [← eq_other hij.symm] at hj
    exact (lt_asymm hi) hj
  · intro i j hij
    refine FreeGroup.freeGroupUnitEquivInt.forall_congr_left.mpr ?_
    intro n hn
    change FreeGroup.lift (fun _ : Unit => integerTransvection i) (FreeGroup.of () ^ n) •
      cone j ⊆ cone i
    simp only [map_zpow, FreeGroup.lift_apply_of]
    have hn0 : n ≠ 0 := by
      rintro rfl
      apply hn
      simp [FreeGroup.freeGroupUnitEquivInt]
    have hpow : integerTransvection i ^ n =
        transvectionFromInt (ne_other i) (2 : ℤ) (Multiplicative.ofAdd n) := by
      let g := transvectionFromInt (ne_other i) (2 : ℤ)
      have hg : g (Multiplicative.ofAdd 1) = integerTransvection i := by
        simp [g, transvectionFromInt, integerTransvection]
      rw [← hg, ← map_zpow]
      congr 1
      change Multiplicative.ofAdd (n • (1 : ℤ)) = Multiplicative.ofAdd n
      simp
    rw [hpow]
    rintro _ ⟨v, hv, rfl⟩
    change |v (other j)| < |v j| at hv
    have hv' : |v i| < |v (other i)| := by
      rw [← eq_other hij]
      rw [← eq_other hij.symm] at hv
      exact hv
    exact transvectionFromInt_cone (ne_other i) (Multiplicative.ofAdd n) hn0 v hv'
  · right
    refine ⟨0, ?_⟩
    rw [FreeGroup.freeGroupUnitEquivInt.cardinal_eq, Cardinal.mk_denumerable]
    exact natCast_le_aleph0

/-- A nonidentity word in the free pair gives a nonscalar matrix. -/
theorem integer_transvection_lift_not_mem_center {w : FreeGroup (Fin 2)} (hw : w ≠ 1) :
    FreeGroup.lift integerTransvection w ∉ Subgroup.center (SpecialLinearGroup (Fin 2) ℤ) := by
  intro hc
  obtain ⟨r, hr, hscalar⟩ := SpecialLinearGroup.mem_center_iff.mp hc
  have hr₂ : r ^ 2 = 1 := by simpa using hr
  have hsq : (FreeGroup.lift integerTransvection w) ^ 2 = 1 := by
    apply Subtype.ext
    change ((FreeGroup.lift integerTransvection w).1) ^ 2 = 1
    rw [← hscalar, ← map_pow, hr₂, map_one]
  have hw₂ : w ^ 2 = 1 := injective_integer_transvection_lift (by simpa only [map_pow, map_one])
  exact hw ((pow_eq_one_iff_left (by decide : (2 : ℕ) ≠ 0)).mp hw₂)

end OMA.MO141190
