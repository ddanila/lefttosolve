import OmegaStage
import FilteredSection

namespace MO360060

open OMA.S_mo_360060

universe u

abbrev V (d : ℕ) := Fin d → ULift.{u} (ZMod 2)
abbrev E (d : ℕ) := Module.End (ULift.{u} (ZMod 2)) (V.{u} d)
abbrev R := (∀ d : ℕ, E.{u} d)ᵐᵒᵖ

def shift (d : ℕ) : E.{u} d where
  toFun x i := if h : i.val + 1 < d then x ⟨i.val + 1, h⟩ else 0
  map_add' x y := by
    funext i
    dsimp
    split <;> first | rfl | simp
  map_smul' c x := by
    funext i
    dsimp
    split <;> first | rfl | simp

theorem shift_pow_apply (d k : ℕ) (x : V.{u} d) (i : Fin d) :
    (shift d ^ k) x i = if h : i.val + k < d then x ⟨i.val + k, h⟩ else 0 := by
  induction k generalizing i with
  | zero => simp [i.isLt]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (if h : i.val + 1 < d then (shift d ^ k) x ⟨i.val + 1, h⟩ else 0) = _
    split
    · rename_i h
      rw [ih]
      by_cases hk : i.val + (k + 1) < d
      · simp [hk, show i.val + 1 + k = i.val + (k + 1) by omega]
      · have hk' : ¬ i.val + 1 + k < d := by omega
        simp [hk, hk']
    · rename_i h
      have hk : ¬ i.val + (k + 1) < d := by omega
      simp [hk]

theorem infinite_rank : infiniteRegularRank R.{u} := by
  let s : R.{u} := MulOpposite.op shift
  refine ⟨s, fun n eq => ?_⟩
  have hm : s^n ∈ Set.range (fun x : R.{u} => x * s^(n+1)) := by
    rw [← eq]
    exact ⟨1, one_mul _⟩
  obtain ⟨a, ha⟩ := hm
  have hd : shift (n+1)^n = shift (n+1)^(n+1) * a.unop (n+1) := by
    have hh := congrArg (fun z : R.{u} => z.unop (n+1)) ha.symm
    simpa [s] using hh
  have ht := congrArg (fun f : E.{u} (n+1) => f (fun _ => 1) ⟨0, by omega⟩) hd
  simp only [Module.End.mul_apply, shift_pow_apply, Nat.zero_add] at ht
  simp at ht

def readFirst : E.{u} 2 where
  toFun x _ := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem noncommutative : ∃ a b : R.{u}, a * b ≠ b * a := by
  classical
  let a : R.{u} := MulOpposite.op shift
  let b : R.{u} := MulOpposite.op (fun d => if h : d = 2 then h.symm ▸ readFirst else 0)
  refine ⟨a, b, fun h => ?_⟩
  have hb : b.unop 2 = readFirst := by simp [b]
  have hh : readFirst * shift 2 = shift 2 * readFirst := by
    have he := congrArg (fun z : R.{u} => z.unop 2) h
    simpa [a, hb] using he
  have hval := congrArg (fun f : E.{u} 2 => f (fun _ => 1) 1) hh
  change (1 : ULift.{u} (ZMod 2)) = 0 at hval
  exact one_ne_zero hval

theorem not_unbounded : ¬ unboundedRanks R.{u} := by
  rintro ⟨s, hs⟩
  have sections (d : ℕ) := endomorphism_section (s.unop d)
  choose g h using sections
  let t : R.{u} := MulOpposite.op g
  have hst : s * t * s = s := by
    apply MulOpposite.unop_injective
    funext d
    change s.unop d * (g d * s.unop d) = s.unop d
    rw [← mul_assoc, (h d).1]
  have lift (n : ℕ) : ∃ a : R.{u}, s ^ (n + 1) * t = a * s ^ n := by
    choose a ha using fun d => (h d).2 n
    refine ⟨MulOpposite.op a, ?_⟩
    apply MulOpposite.unop_injective
    funext d
    simpa [t] using ha d
  obtain ⟨M, hM⟩ := hs Ordinal.omega0
  exact hM (stable_at_omega s t hst lift M)

end MO360060
