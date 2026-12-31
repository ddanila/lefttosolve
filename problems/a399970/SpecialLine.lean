import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Zify
import Mathlib.Tactic.NormNum

/-!
The four Pell lines of the exceptional block in Dujella, Kazalicki and
Slijepčević, Appendix A. Use a small modulus on every admissible pair on
these lines. No high-precision rounding or retained-pair decision is needed
once the common line has been established.
-/

namespace SpecialLine

def a : ℤ := 18634163456
def b : ℤ := 18757772823
def c : ℤ := 285658508687983644003761760
def r : ℤ := 18695865983
def s : ℤ := 2307164351208878081
def t : ℤ := 2314803968142047441

theorem roots :
    0 < a ∧ a < b ∧ 4000 < b ∧ 4*a*b < c ∧ c < 10^86 ∧
    r^2 = a*b+1 ∧ s^2 = a*c+1 ∧ t^2 = b*c+1 ∧
    0 < r ∧ 0 < s ∧ 0 < t := by decide +kernel

set_option maxHeartbeats 850000 in
/-- Classify all integral points of this line in the range from Lemma 9.2.
The Bezout combination avoids a loop up to 2^33. -/
theorem indices {j k : ℕ} (hj : 6 ≤ j) (hu : j < 2^33)
    (line : 687109243*j + 52854 = 687162097*k) :
    ∃ v : Fin 12, j = 687162098 + v.val * 687162097 ∧
      k = 687109244 + v.val * 687109243 := by
  let v : ℤ := 286610066*(k:ℤ) - 286588021*(j:ℤ) - 22046
  have H : 687109243*(j:ℤ) + 52854 = 687162097*(k:ℤ) := by exact_mod_cast line
  have h : (j:ℤ) = 687162098 + v*687162097 := by
    unfold v
    linear_combination 286610066 * H
  have h' : (k:ℤ) = 687109244 + v*687109243 := by
    unfold v
    linear_combination 286588021 * H
  have hv : 0 ≤ v ∧ v < 12 := by
    clear h' H line
    norm_num at hu
    omega
  refine ⟨⟨v.toNat, by omega⟩, ?_, ?_⟩
  · change j = 687162098 + v.toNat * 687162097
    zify
    rwa [Int.toNat_of_nonneg hv.1]
  · change k = 687109244 + v.toNat * 687109243
    zify
    rwa [Int.toNat_of_nonneg hv.1]

open Matrix

def A : Matrix (Fin 2) (Fin 2) ℤ := !![s,c;a,s]
def B : Matrix (Fin 2) (Fin 2) ℤ := !![t,c;b,t]

def red : ℤ →+* ZMod 17 := Int.castRingHom _
def M := A.map red
def N := B.map red

def z (u : ℤ) (j : ℕ) (neg : Bool) : Fin 2 → ℤ :=
  ![(if neg then -1 else 1) * (if j%2 = 0 then 1 else u), if j%2 = 0 then 1 else r]

theorem periods : M^16 = 1 ∧ N^9 = 1 := by
  constructor <;> ext x y <;> fin_cases x <;> fin_cases y <;> decide +kernel

theorem reduce {P : Matrix (Fin 2) (Fin 2) (ZMod 17)}
    {m : ℕ} (period : P^m = 1) (j : ℕ) : P^j = P^(j%m) := by
  calc
    _ = P^(j%m+m*(j/m)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, period, one_pow, mul_one]

def check (v : ℕ) (neg : Bool) : Prop :=
  let j := 687162098 + v * 687162097
  let k := 687109244 + v * 687109243
  (M^(j%16) *ᵥ (red ∘ z t j neg)) 0 ≠ (N^(k%9) *ᵥ (red ∘ z s j neg)) 0

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem different : ∀ v : Fin 12, ∀ neg : Bool, check v.val neg := by
  unfold check
  decide +kernel

theorem no_match {j k : ℕ} (hj : 6 ≤ j) (hu : j < 2^33)
    (line : 687109243*j + 52854 = 687162097*k) (neg : Bool) :
    (A^j *ᵥ z t j neg) 0 ≠ (B^k *ᵥ z s j neg) 0 := by
  obtain ⟨v,rfl,rfl⟩ := indices hj hu line
  intro e
  have E := congrArg red e
  rw [RingHom.map_mulVec, RingHom.map_mulVec, Matrix.map_pow, Matrix.map_pow] at E
  have p := periods
  unfold M N at p
  rw [reduce p.1, reduce p.2] at E
  exact different v neg E

#print axioms roots
#print axioms indices
#print axioms periods
#print axioms reduce
#print axioms different
#print axioms no_match
end SpecialLine
