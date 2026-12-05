import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.OrderOfElement

namespace OMA.MO141190

private abbrev Word (d : ℕ) := FreeGroup (Option (Fin (d + 1)))

private abbrev State (d : ℕ) := Fin (d + 1) × Word d

private def wrapWord (d : ℕ) (i : Fin (d + 1)) : Word d :=
  if i = Fin.last d then FreeGroup.of none else 1

/-- Advance one state, recording a generator on each wraparound. -/
private def advance (d : ℕ) : Equiv.Perm (State d) where
  toFun x := (finRotate (d + 1) x.1, wrapWord d x.1 * x.2)
  invFun x := ((finRotate (d + 1)).symm x.1,
    (wrapWord d ((finRotate (d + 1)).symm x.1))⁻¹ * x.2)
  left_inv x := by simp
  right_inv x := by simp

/-- Record the generator indexed by the current state. -/
private def record (d : ℕ) : Equiv.Perm (State d) where
  toFun x := (x.1, FreeGroup.of (some x.1) * x.2)
  invFun x := (x.1, (FreeGroup.of (some x.1))⁻¹ * x.2)
  left_inv x := by simp
  right_inv x := by simp

private theorem advance_pow_of_le (d n : ℕ) (hn : n ≤ d) (w : Word d) :
    (advance d ^ n) (0, w) = (⟨n, by omega⟩, w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlt : n < d := by omega
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
    have hne : (⟨n, by omega⟩ : Fin (d + 1)) ≠ Fin.last d :=
      fun h => (Nat.ne_of_lt hlt) (congrArg Fin.val h)
    change (finRotate (d + 1) ⟨n, by omega⟩, wrapWord d ⟨n, by omega⟩ * w) = _
    rw [finRotate_of_lt hlt]
    simp [wrapWord, hne]

private theorem advance_full_turn (d : ℕ) (w : Word d) :
    (advance d ^ (d + 1)) (0, w) = (0, FreeGroup.of none * w) := by
  rw [pow_succ', Equiv.Perm.mul_apply, advance_pow_of_le d d le_rfl]
  change (finRotate (d + 1) (Fin.last d), wrapWord d (Fin.last d) * w) = _
  simp [wrapWord]

private theorem advance_conj_record (d : ℕ) (i : Fin (d + 1)) (w : Word d) :
    ((advance d ^ (i : ℕ))⁻¹ * record d * advance d ^ (i : ℕ)) (0, w) =
      (0, FreeGroup.of (some i) * w) := by
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, advance_pow_of_le d i (by omega)]
  change (advance d ^ (i : ℕ)).symm (i, FreeGroup.of (some i) * w) = _
  apply (advance d ^ (i : ℕ)).symm_apply_eq.mpr
  rw [advance_pow_of_le d i (by omega)]

private def rankWord (d : ℕ) : Option (Fin (d + 1)) → FreeGroup (Fin 2)
  | none => FreeGroup.of 0 ^ (d + 1)
  | some i => (FreeGroup.of 0 ^ (i : ℕ))⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 ^ (i : ℕ)

private def rankAction (d : ℕ) : FreeGroup (Fin 2) →* Equiv.Perm (State d) :=
  FreeGroup.lift fun i => if i = 0 then advance d else record d

/-- Embed a free group of rank d+2 in rank two by one power of the
first generator and d+1 conjugates of the second. -/
def rankEmbedding (d : ℕ) : FreeGroup (Fin (d + 2)) →* FreeGroup (Fin 2) :=
  (FreeGroup.lift (rankWord d)).comp (FreeGroup.map (finSuccEquiv (d + 1)))

private theorem rankAction_rankWord (d : ℕ) (i : Option (Fin (d + 1))) (w : Word d) :
    (rankAction d (rankWord d i)) (0, w) = (0, FreeGroup.of i * w) := by
  cases i with
  | none =>
    simpa [rankWord, rankAction] using advance_full_turn d w
  | some i =>
    simpa [rankWord, rankAction] using advance_conj_record d i w

theorem rankEmbedding_injective (d : ℕ) : Function.Injective (rankEmbedding d) := by
  have hact (x : Word d) (w : Word d) :
      (rankAction d (FreeGroup.lift (rankWord d) x)) (0, w) = (0, x * w) := by
    induction x using FreeGroup.induction_on generalizing w with
    | C1 => simp
    | of i => simpa only [FreeGroup.lift_apply_of] using rankAction_rankWord d i w
    | inv_of i ih =>
      rw [map_inv, map_inv]
      apply (rankAction d (FreeGroup.lift (rankWord d) (FreeGroup.of i))).symm_apply_eq.mpr
      rw [ih, mul_inv_cancel_left]
    | mul x y hx hy =>
      rw [map_mul, map_mul, Equiv.Perm.mul_apply, hy, hx, mul_assoc]
  have hinj : Function.Injective (FreeGroup.lift (rankWord d)) := by
    intro x y heq
    have h := hact x 1
    rw [heq, hact y 1, mul_one, mul_one] at h
    exact (congrArg Prod.snd h).symm
  exact hinj.comp (FreeGroup.map_injective (finSuccEquiv (d + 1)).injective)

theorem rankEmbedding_power_mem_range (d : ℕ) :
    FreeGroup.of (0 : Fin 2) ^ (d + 1) ∈ (rankEmbedding d).range := by
  refine ⟨FreeGroup.of ((finSuccEquiv (d + 1)).symm none), ?_⟩
  simp [rankEmbedding, rankWord]

theorem rankEmbedding_second_mem_range (d : ℕ) :
    FreeGroup.of (1 : Fin 2) ∈ (rankEmbedding d).range := by
  refine ⟨FreeGroup.of ((finSuccEquiv (d + 1)).symm (some 0)), ?_⟩
  change FreeGroup.lift (rankWord d)
    (FreeGroup.of (finSuccEquiv (d + 1) ((finSuccEquiv (d + 1)).symm (some 0)))) = _
  rw [Equiv.apply_symm_apply, FreeGroup.lift_apply_of]
  simp [rankWord]

/-- Finite word exclusions cannot make restriction along the rank embedding
locally surjective at the free marking. The first two conjugates of the
second generator must have the same order in every ambient quotient. -/
theorem exists_normal_not_comap_rankEmbedding (d : ℕ)
    {Q : Type*} [Group Q] [Finite Q]
    (f : FreeGroup (Fin (d + 3)) →* Q) :
    ∃ (N : Subgroup (FreeGroup (Fin (d + 3)))), N.Normal ∧ N ≤ f.ker ∧
      ∀ M : Subgroup (FreeGroup (Fin 2)), M.Normal →
        M.comap (rankEmbedding (d + 1)) ≠ N := by
  let e := finSuccEquiv (d + 2)
  let i₀ : Fin (d + 2) := ⟨0, by omega⟩
  let i₁ : Fin (d + 2) := ⟨1, by omega⟩
  let x := FreeGroup.of (e.symm (some i₀))
  let y := FreeGroup.of (e.symm (some i₁))
  let a := FreeGroup.of (0 : Fin 2)
  let b := FreeGroup.of (1 : Fin 2)
  let g : FreeGroup (Fin (d + 3)) →* Multiplicative ℤ :=
    FreeGroup.lift fun j => if e j = some i₁ then Multiplicative.ofAdd 1 else 1
  let N := (f.prod g).ker
  let m := Nat.card Q
  have hm : 0 < m := Nat.card_pos
  have hgx : g x = 1 := by
    have hne : i₀ ≠ i₁ := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
    simp [g, x, hne]
  have hgy : g y = Multiplicative.ofAdd 1 := by simp [g, y]
  have hx : x ^ m ∈ N := by
    change (f (x ^ m), g (x ^ m)) = (1, 1)
    rw [map_pow, map_pow, hgx, one_pow, pow_card_eq_one']
  have hy : y ^ m ∉ N := by
    intro h
    have hp : g (y ^ m) = 1 := congrArg Prod.snd
      (show (f (y ^ m), g (y ^ m)) = (1, 1) from h)
    rw [map_pow, hgy] at hp
    have hz : (m : ℤ) = 0 := by
      change ((m : ℕ) • (1 : ℤ)) = 0 at hp
      simpa using hp
    exact hm.ne' (by exact_mod_cast hz)
  have ex : rankEmbedding (d + 1) x = b := by
    change FreeGroup.lift (rankWord (d + 1)) (FreeGroup.of (e (e.symm (some i₀)))) = _
    rw [Equiv.apply_symm_apply, FreeGroup.lift_apply_of]
    simp [rankWord, i₀, b]
  have ey : rankEmbedding (d + 1) y = a⁻¹ * b * a := by
    change FreeGroup.lift (rankWord (d + 1)) (FreeGroup.of (e (e.symm (some i₁)))) = _
    rw [Equiv.apply_symm_apply, FreeGroup.lift_apply_of]
    simp [rankWord, i₁, a, b]
  refine ⟨N, inferInstance, ?_, ?_⟩
  · intro w hw
    exact congrArg Prod.fst (show (f w, g w) = (1, 1) from hw)
  · intro M hM hEq
    have hxM : b ^ m ∈ M := by
      have hh := hEq.symm ▸ hx
      change rankEmbedding (d + 1) (x ^ m) ∈ M at hh
      simpa only [map_pow, ex] using hh
    have hyM : rankEmbedding (d + 1) (y ^ m) ∈ M := by
      rw [map_pow, ey]
      have heq : (a⁻¹ * b * a) ^ m = a⁻¹ * b ^ m * a := by
        simpa using (map_pow (MulAut.conj a⁻¹) b m).symm
      rw [heq]
      simpa using hM.conj_mem (b ^ m) hxM a⁻¹
    exact hy (hEq ▸ (show y ^ m ∈ M.comap (rankEmbedding (d + 1)) from hyM))

end OMA.MO141190
