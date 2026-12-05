import Mathlib

namespace MO95972

abbrev K := ZMod 2
abbrev J := Fin 4 → K
abbrev R := TrivSqZeroExt K J

open LinearMap
open scoped RightActions

abbrev Obj (t s : ℕ) := (Fin t → K) × (Fin s → K)

def radicalAction {t s : ℕ} (a : J →ₗ[K] Matrix (Fin s) (Fin t) K)
    (j : J) : Module.End K (Obj t s) :=
  (0 : Obj t s →ₗ[K] (Fin t → K)).prod ((a j).mulVecLin.comp (fst K _ _))

def action {t s : ℕ} (a : J →ₗ[K] Matrix (Fin s) (Fin t) K) :
    R →+* Module.End K (Obj t s) where
  toFun r := r.fst • LinearMap.id + radicalAction a r.snd
  map_zero' := by
    ext x <;> simp [radicalAction]
  map_one' := by
    ext x <;> simp [radicalAction]
  map_add' r q := by
    ext x <;> simp [radicalAction, add_smul, Matrix.add_mulVec] <;> abel
  map_mul' r q := by
    ext x <;>
      simp [radicalAction, mul_smul, smul_add, TrivSqZeroExt.snd_mul, Matrix.add_mulVec,
        Matrix.smul_mulVec, Matrix.mulVec_smul] <;> abel

def moduleOf {t s : ℕ} (a : J →ₗ[K] Matrix (Fin s) (Fin t) K) : Module R (Obj t s) :=
  Module.compHom _ (action a)

theorem towerOf {t s : ℕ} (a : J →ₗ[K] Matrix (Fin s) (Fin t) K) :
    letI := moduleOf a
    IsScalarTower K R (Obj t s) := by
  letI := moduleOf a
  apply IsScalarTower.of_algebraMap_smul
  intro r x
  change (action a (algebraMap K R r)) x = r • x
  simp [action, radicalAction, TrivSqZeroExt.algebraMap_eq_inl]

def sourceMatrix : J →ₗ[K] Matrix (Fin 2) (Fin 3) K where
  toFun j := !![j 0,j 2,j 1 + j 2; j 1,j 3,0]
  map_add' x y := by ext i k; fin_cases i <;> fin_cases k <;> simp <;> abel
  map_smul' r x := by ext i k; fin_cases i <;> fin_cases k <;> simp [mul_add]

def targetMatrix : J →ₗ[K] Matrix (Fin 3) (Fin 2) K where
  toFun j := !![j 1 + j 2,j 0 + j 1 + j 3; 0,0; 0,0]
  map_add' x y := by ext i k; fin_cases i <;> fin_cases k <;> simp <;> abel
  map_smul' r x := by ext i k; fin_cases i <;> fin_cases k <;> simp [mul_add]

end MO95972
