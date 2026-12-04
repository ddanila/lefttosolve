import Mathlib

namespace MO495690

open OMA.S_mo_495690

abbrev Seven := Multiplicative (ZMod 7)

noncomputable def action : Seven →* MulAut Kernel where
  toFun n := dilation^(Multiplicative.toAdd n).val
  map_one' := by change dilation^(0 : ZMod 7).val = 1; simp
  map_mul' m n := by
    change dilation^((Multiplicative.toAdd m + Multiplicative.toAdd n).val) =
      dilation^(Multiplicative.toAdd m).val * dilation^(Multiplicative.toAdd n).val
    rw [ZMod.val_add, ← pow_add]
    let k := (Multiplicative.toAdd m).val + (Multiplicative.toAdd n).val
    change dilation^(k % 7) = dilation^k
    calc
      _ = dilation^(k % 7) * (dilation^7)^(k / 7) := by rw [dilation_pow_seven, one_pow, mul_one]
      _ = dilation^(k % 7 + 7*(k/7)) := by rw [pow_add, pow_mul]
      _ = _ := by rw [Nat.mod_add_div]

abbrev Source := Kernel ⋊[action] Seven

noncomputable instance : Fintype Source :=
  Fintype.ofEquiv (Kernel × Seven)
    { toFun := fun x => ⟨x.1,x.2⟩
      invFun := fun x => (x.left,x.right)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

noncomputable def inK : Kernel →* Source := SemidirectProduct.inl

noncomputable def inP : Seven →* Source := SemidirectProduct.inr

noncomputable def srcK : Subgroup Source := inK.range

noncomputable def srcP : Subgroup Source := inP.range

theorem inK_injective : Function.Injective inK := SemidirectProduct.inl_injective

theorem inP_injective : Function.Injective inP := SemidirectProduct.inr_injective

instance : srcK.Normal := by
  change inK.range.Normal
  rw [inK, SemidirectProduct.range_inl_eq_ker_rightHom]
  infer_instance

theorem srcP_card : Nat.card srcP = 7 := by
  calc
    Nat.card srcP = Nat.card Seven := (Nat.card_congr (MonoidHom.ofInjective inP_injective).toEquiv).symm
    _ = 7 := by simp [Seven]

theorem srcP_cyclic : IsCyclic srcP := by
  let e : Seven ≃* srcP := MonoidHom.ofInjective inP_injective
  exact isCyclic_of_surjective e e.surjective

theorem srcK_card : Nat.card srcK = 197^12 := by
  calc
    Nat.card srcK = Nat.card Kernel := (Nat.card_congr (MonoidHom.ofInjective inK_injective).toEquiv).symm
    _ = 197^12 := by
      have e : Kernel ≃ V × V :=
        { toFun := fun x => (x.vector,x.central)
          invFun := fun v => ⟨v.1,v.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e, Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
      norm_num

theorem src_disjoint : Disjoint srcK srcP := by
  rw [Subgroup.disjoint_def]
  intro x hx hy
  obtain ⟨k, rfl⟩ := hx
  obtain ⟨p, hp⟩ := hy
  have he : p = 1 := congrArg (fun z : Source => z.right) hp
  rw [he, map_one] at hp
  exact hp.symm

theorem src_sup : srcK ⊔ srcP = ⊤ := by
  apply top_unique
  intro x _
  rw [← SemidirectProduct.inl_left_mul_inr_right x]
  exact Subgroup.mul_mem_sup ⟨_,rfl⟩ ⟨_,rfl⟩

theorem source_isFrobenius : IsFrobeniusGroupWith Source srcK srcP := by
  refine ⟨inferInstance, by rw [srcK_card]; norm_num, by rw [srcP_card]; decide,
    src_disjoint, src_sup, ?_⟩
  intro g hg x hx hc
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨r, hr⟩ := hc
  have hh : g * inP p = inP r * g := by
    rw [hr, inv_mul_cancel_right]
  have hright := congrArg (fun z : Source => z.right) hh
  change g.right * p = r * g.right at hright
  rw [mul_comm g.right p] at hright
  have hpr : p = r := mul_right_cancel hright
  subst r
  by_cases hp : p = 1
  · rw [hp, map_one]
  · have hleft := congrArg (fun z : Source => z.left) hh
    change g.left * action g.right 1 = 1 * action p g.left at hleft
    rw [map_one, mul_one, one_mul] at hleft
    have hp' : (Multiplicative.toAdd p : ZMod 7).val ≠ 0 := by
      intro h
      apply hp
      change Multiplicative.toAdd p = 0
      rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd p), h, Nat.cast_zero]
    let i : Fin 7 := ⟨(Multiplicative.toAdd p).val, ZMod.val_lt _⟩
    have hi : i ≠ 0 := fun h => hp' (congrArg Fin.val h)
    have hgl : g.left = 1 := dilation_fixed hi hleft.symm
    exact (hg ⟨g.right, SemidirectProduct.ext hgl.symm rfl⟩).elim

theorem srcK_sylow : ∃ S : Sylow 197 Source, (S : Subgroup Source) = srcK := by
  let e : Source ≃ Kernel × Seven :=
    { toFun := fun x => (x.left,x.right)
      invFun := fun x => ⟨x.1,x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard : Nat.card Source = 197^12 * 7 := by
    have hk : Nat.card Kernel = Nat.card srcK :=
      Nat.card_congr (MonoidHom.ofInjective inK_injective).toEquiv
    have hp : Nat.card Seven = Nat.card srcP :=
      Nat.card_congr (MonoidHom.ofInjective inP_injective).toEquiv
    rw [Nat.card_congr e, Nat.card_prod, hk, hp, srcK_card, srcP_card]
  have h197 : Nat.Prime 197 := Fact.out
  have h7 : Nat.Prime 7 := by norm_num
  have he : Nat.card srcK = 197 ^ (Nat.card Source).factorization 197 := by
    rw [srcK_card, hcard, Nat.factorization_mul (by positivity) (by decide),
      Finsupp.add_apply, Nat.factorization_pow_self h197, h7.factorization]
    simp
  exact ⟨Sylow.ofCard srcK he, rfl⟩

theorem no_embedding_of_card49 {H : Type*} [Group H]
    (S D : Subgroup H) [S.Normal] (ι : Source →* H) (hι : Function.Injective ι)
    (hK : srcK.map ι = S) (hdis : Disjoint D S) (hsup : D ⊔ S = ⊤)
    (hcyc : IsCyclic D) (hcard : Nat.card D = 49) : False := by
  let f := ι.comp inK
  have hf : Function.Injective f := hι.comp inK_injective
  have hS : f.range = S := by
    rw [← hK]
    exact MonoidHom.range_comp _ _
  let E : Kernel ≃* S := (MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr hS)
  let a := Multiplicative.ofAdd (1 : ZMod 7)
  let z := ι (inP a)
  have hz : z^7 = 1 := by
    change (ι (inP a))^7 = 1
    rw [← map_pow, ← map_pow, show a^7 = 1 by decide, map_one, map_one]
  obtain ⟨t, ht⟩ := quotient_has_seventh_root S D hdis hsup hcyc hcard hz
  apply no_target_conjugation S E z t ht
  intro x
  rw [MulAut.conjNormal_apply]
  change ι (inP a) * ι (inK x) * (ι (inP a))⁻¹ = ι (inK (dilation x))
  rw [← map_inv, ← map_mul, ← map_mul]
  congr 1
  rw [← map_inv inP]
  exact (SemidirectProduct.inl_aut a x).symm.trans (by
    change inK (action a x) = inK (dilation x)
    change inK ((dilation^1) x) = inK (dilation x)
    rw [pow_one])

end MO495690
