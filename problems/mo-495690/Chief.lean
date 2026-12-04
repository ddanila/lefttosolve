import Mathlib

namespace MO495690

open OMA.S_mo_495690

def line : Multiplicative F →* Kernel where
  toFun a := ⟨0, Multiplicative.toAdd a • basis 0⟩
  map_one' := by
    apply Kernel.ext'
    · rfl
    change (0 : F) • basis 0 = 0
    simp
  map_mul' a b := by
    apply Kernel.ext'
    · change 0 = (0 : V) + 0
      simp
    · change (Multiplicative.toAdd a + Multiplicative.toAdd b) • basis 0 =
        Multiplicative.toAdd a • basis 0 + Multiplicative.toAdd b • basis 0 + cocycle 0 0
      rw [add_smul]
      simp

theorem line_injective : Function.Injective line := by
  intro a b hab
  have he := congrArg (fun x : Kernel => x.central 0) hab
  change (Multiplicative.toAdd a • basis 0) 0 = (Multiplicative.toAdd b • basis 0) 0 at he
  simpa [basis] using he

def lineScalar (p : Seven) : F := (α ^ weight 0) ^ (Multiplicative.toAdd p).val

theorem action_line (p : Seven) (a : Multiplicative F) :
    action p (line a) = line (Multiplicative.ofAdd (lineScalar p * Multiplicative.toAdd a)) := by
  apply Kernel.ext'
  · funext i
    exact ((dilation_pow_coordinates (Multiplicative.toAdd p).val (line a) i).1).trans
      (mul_zero _)
  · funext i
    rw [show action p (line a) = (dilation ^ (Multiplicative.toAdd p).val) (line a) from rfl,
      (dilation_pow_coordinates _ _ i).2]
    change _ * (Multiplicative.toAdd a • basis 0) i =
      ((lineScalar p * Multiplicative.toAdd a) • basis 0) i
    by_cases hi : i = 0
    · subst i
      simp [basis, lineScalar]
    · simp [basis, Pi.single_eq_of_ne hi]

noncomputable def lineIn : Multiplicative F →* Source := inK.comp line

noncomputable def srcA : Subgroup Source := lineIn.range

theorem conjugate_line (g : Source) (a : Multiplicative F) :
    g * lineIn a * g⁻¹ =
      lineIn (Multiplicative.ofAdd (lineScalar g.right * Multiplicative.toAdd a)) := by
  have hp : inP g.right * inK (line a) * (inP g.right)⁻¹ =
      inK (action g.right (line a)) := by
    rw [← map_inv]
    exact (SemidirectProduct.inl_aut g.right (line a)).symm
  have hc := congrArg inK (commutes_of_vector_zero (x := action g.right (line a))
    (by rw [action_line]; rfl) g.left)
  change inK (action g.right (line a) * g.left) =
    inK (g.left * action g.right (line a)) at hc
  rw [map_mul, map_mul] at hc
  change g * inK (line a) * g⁻¹ = _
  calc
    _ = inK g.left * (inP g.right * inK (line a) * (inP g.right)⁻¹) * (inK g.left)⁻¹ := by
      conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right g]
      simp only [inK, inP, mul_inv_rev, mul_assoc]
    _ = _ := by
      rw [hp, ← hc, mul_assoc, mul_inv_cancel, mul_one, action_line]
      rfl

instance : srcA.Normal where
  conj_mem a ha g := by
    obtain ⟨v, rfl⟩ := ha
    rw [conjugate_line]
    exact ⟨_, rfl⟩

noncomputable def lineEquiv : Multiplicative F ≃* srcA :=
  MonoidHom.ofInjective (inK_injective.comp line_injective)

theorem srcA_card : Nat.card srcA = 197 :=
  (Nat.card_congr lineEquiv.toEquiv).symm.trans (Nat.card_zmod 197)

theorem srcA_chief : IsChiefFactorIn Source srcK srcA ⊥ := by
  refine ⟨bot_le, ?_, inferInstance, inferInstance, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨line a, rfl⟩
  · apply bot_lt_iff_ne_bot.mpr
    intro he
    have hc := srcA_card
    rw [he, Subgroup.card_bot] at hc
    omega
  · intro N _ _ hN
    let _ : Fact (Nat.card srcA).Prime := ⟨by rw [srcA_card]; exact Fact.out⟩
    rcases (N.subgroupOf srcA).eq_bot_or_eq_top_of_prime_card with h | h
    · left
      rw [← Subgroup.map_subgroupOf_eq_of_le hN, h, Subgroup.map_bot]
    · exact Or.inr (le_antisymm hN (Subgroup.subgroupOf_eq_top.mp h))

noncomputable def chiefEquiv : Multiplicative F ≃* (srcA ⧸ (⊥ : Subgroup Source).subgroupOf srcA) :=
  lineEquiv.trans (QuotientGroup.quotientBot.symm.trans
    (QuotientGroup.quotientMulEquivOfEq (by rw [Subgroup.bot_subgroupOf])))

theorem lineScalar_mul (p q : Seven) : lineScalar (p*q) = lineScalar p * lineScalar q := by
  have he := DFunLike.congr_fun (map_mul action p q) (line (Multiplicative.ofAdd 1))
  change action (p*q) (line (Multiplicative.ofAdd 1)) =
    action p (action q (line (Multiplicative.ofAdd 1))) at he
  rw [action_line (p*q), action_line q, action_line p] at he
  simpa using congrArg Multiplicative.toAdd (line_injective he)

noncomputable def chiefRep : srcP →* (Module.End F F)ˣ :=
  (((algebraMap F (Module.End F F)).toMonoidHom.comp
    { toFun := fun x : Source => lineScalar x.right
      map_one' := by change lineScalar 1 = 1; simp [lineScalar]
      map_mul' := fun x y => lineScalar_mul x.right y.right }).comp srcP.subtype).toHomUnits

theorem chiefEquiv_apply (v : F) :
    chiefEquiv (Multiplicative.ofAdd v) = QuotientGroup.mk (lineEquiv (Multiplicative.ofAdd v)) := rfl

theorem chiefRep_spec :
    IsChiefFactorRep srcP srcA ⊥ 197 F chiefRep chiefEquiv := by
  intro x v a ha hx
  rw [chiefEquiv_apply] at ha
  have hq : Function.Injective (QuotientGroup.mk :
      srcA → srcA ⧸ (⊥ : Subgroup Source).subgroupOf srcA) := by
    rw [Subgroup.bot_subgroupOf]
    exact (QuotientGroup.quotientBot (G := srcA)).symm.injective
  have ha' := hq ha
  subst a
  rw [chiefEquiv_apply]
  congr 1
  apply Subtype.ext
  exact conjugate_line x.val (Multiplicative.ofAdd v)

end MO495690
