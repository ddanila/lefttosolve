import OMAStatements.S_mo_360060

namespace MO360060

open OMA.S_mo_360060
open scoped Ordinal

universe u

theorem stage_nat {R : Type u} [Ring R] (s : R)
    (M : ModuleCat.{u} Rᵐᵒᵖ) (n : ℕ) :
    stage s M (n : Ordinal) = Set.range (fun x : M => MulOpposite.op (s ^ n) • x) := by
  induction n with
  | zero => simp [stage]
  | succ n ih =>
    rw [Nat.cast_succ, stage, Ordinal.limitRecOn_add_one, ← stage, ih,
      ← Set.range_comp, pow_succ]
    simp only [Function.comp_def, MulOpposite.op_mul, mul_smul]

theorem stage_omega {R : Type u} [Ring R] (s : R)
    (M : ModuleCat.{u} Rᵐᵒᵖ) :
    stage s M Ordinal.omega0 =
      {y | ∀ n : ℕ, y ∈ Set.range (fun x : M => MulOpposite.op (s ^ n) • x)} := by
  ext y
  rw [stage, Ordinal.limitRecOn_limit _ _ _ _ Ordinal.isSuccLimit_omega0]
  constructor
  · intro h n
    rw [← stage_nat]
    exact h n (Ordinal.natCast_lt_omega0 n)
  · intro h a ha
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ha
    change y ∈ stage s M (n : Ordinal)
    rw [stage_nat]
    exact h n

theorem stable_at_omega {R : Type u} [Ring R] (s t : R)
    (hst : s * t * s = s)
    (lift : ∀ n : ℕ, ∃ u : R, s ^ (n + 1) * t = u * s ^ n)
    (M : ModuleCat.{u} Rᵐᵒᵖ) :
    stage s M Ordinal.omega0 = stage s M (Ordinal.omega0 + 1) := by
  have step : stage s M (Ordinal.omega0 + 1) =
      (fun x : M => MulOpposite.op s • x) '' stage s M Ordinal.omega0 := by
    conv_lhs => rw [stage, Ordinal.limitRecOn_add_one]
    rfl
  rw [step, stage_omega]
  ext y
  constructor
  · intro hy
    refine ⟨MulOpposite.op t • y, ?_, ?_⟩
    · intro n
      obtain ⟨x, hx⟩ := hy (n + 1)
      obtain ⟨a, ha⟩ := lift n
      refine ⟨MulOpposite.op a • x, ?_⟩
      change MulOpposite.op (s ^ n) • (MulOpposite.op a • x) = MulOpposite.op t • y
      change MulOpposite.op (s ^ (n + 1)) • x = y at hx
      rw [← hx, ← mul_smul, ← MulOpposite.op_mul, ← mul_smul,
        ← MulOpposite.op_mul, ha]
    · obtain ⟨x, hx⟩ := hy 1
      change MulOpposite.op (s ^ 1) • x = y at hx
      rw [pow_one] at hx
      change MulOpposite.op s • (MulOpposite.op t • y) = y
      rw [← hx, ← mul_smul, ← MulOpposite.op_mul, ← mul_smul,
        ← MulOpposite.op_mul, ← mul_assoc, hst]
  · rintro ⟨x, hx, rfl⟩ n
    cases n with
    | zero => exact ⟨MulOpposite.op s • x, by simp⟩
    | succ n =>
      obtain ⟨z, rfl⟩ := hx n
      refine ⟨z, ?_⟩
      change MulOpposite.op (s ^ (n + 1)) • z =
        MulOpposite.op s • (MulOpposite.op (s ^ n) • z)
      rw [pow_succ, MulOpposite.op_mul, mul_smul]

end MO360060
