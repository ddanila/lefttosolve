import Mathlib

namespace MO495690

open scoped Pointwise

private theorem seventh_root_mod49 (x : Multiplicative (ZMod 49)) (hx : x^7 = 1) :
    ∃ y : Multiplicative (ZMod 49), y^7 = x := by
  let a := Multiplicative.toAdd x
  have ha : 7 • a = 0 := hx
  rw [nsmul_eq_mul] at ha
  have hd : 49 ∣ 7 * a.val := by
    apply (ZMod.natCast_eq_zero_iff (7*a.val) 49).mp
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    exact ha
  have hdiv : 7 ∣ a.val := by omega
  refine ⟨Multiplicative.ofAdd ((a.val/7 : ℕ) : ZMod 49), ?_⟩
  change 7 • ((a.val/7 : ℕ) : ZMod 49) = a
  rw [nsmul_eq_mul]
  change ((7 : ℕ) : ZMod 49) * ((a.val/7 : ℕ) : ZMod 49) = a
  rw [← Nat.cast_mul, Nat.mul_div_cancel' hdiv,
    ZMod.natCast_zmod_val]

theorem quotient_has_seventh_root {H : Type*} [Group H]
    (S D : Subgroup H) [S.Normal] (hdis : Disjoint D S) (hsup : D ⊔ S = ⊤)
    (hcyc : IsCyclic D) (hcard : Nat.card D = 49) {z : H}
    (hz : z^7 = 1) : ∃ t : H, (QuotientGroup.mk (t^7) : H ⧸ S) = QuotientGroup.mk z := by
  have hcompl : D.IsComplement' S := by
    apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdis
    rw [← Subgroup.mul_normal, hsup, Subgroup.coe_top]
  let e : (H ⧸ S) ≃* Multiplicative (ZMod 49) :=
    hcompl.QuotientMulEquiv.trans (hcard ▸ (zmodCyclicMulEquiv hcyc).symm)
  have he : (e (QuotientGroup.mk z))^7 = 1 := by
    rw [← map_pow, ← QuotientGroup.mk_pow, hz, QuotientGroup.mk_one, map_one]
  obtain ⟨t, ht⟩ := seventh_root_mod49 (e (QuotientGroup.mk z)) he
  obtain ⟨v, hv⟩ := QuotientGroup.mk'_surjective S (e.symm t)
  refine ⟨v, e.injective ?_⟩
  rw [QuotientGroup.mk_pow, map_pow]
  change ((e (QuotientGroup.mk' S v))^7) = _
  rw [hv, MulEquiv.apply_symm_apply, ht]

theorem no_target_conjugation {H : Type*} [Group H]
    (S : Subgroup H) [S.Normal] (E : Kernel ≃* S) (z t : H)
    (hpow : (QuotientGroup.mk (t^7) : H ⧸ S) = QuotientGroup.mk z)
    (hact : ∀ x : Kernel, (MulAut.conjNormal z (E x) : H) = E (dilation x)) :
    False := by
  let k := t^7 * z⁻¹
  have hk : k ∈ S := by
    apply (QuotientGroup.eq_one_iff k).mp
    change QuotientGroup.mk (t^7*z⁻¹) = (1 : H ⧸ S)
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hpow, mul_inv_cancel]
  let w := E.symm ⟨k,hk⟩
  have hw : (E w : H) = k := by
    change ((E (E.symm ⟨k,hk⟩) : S) : H) = k
    rw [MulEquiv.apply_symm_apply]
  let g : MulAut Kernel := MulAut.congr E.symm (MulAut.conjNormal t)
  apply no_seventh_root_on_vectors g
  intro x
  have hg : g^7 = MulAut.congr E.symm (MulAut.conjNormal (t^7)) := by
    rw [map_pow, map_pow]
  have hgi : (E ((g^7) x) : H) = (MulAut.conjNormal (t^7) (E x) : H) := by
    rw [hg]
    change (↑(E (E.symm (MulAut.conjNormal (t^7) (E x)))) : H) = _
    rw [MulEquiv.apply_symm_apply]
  have he : (g^7) x = w * dilation x * w⁻¹ := by
    apply E.injective
    apply Subtype.ext
    rw [hgi, map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
      hw, ← hact x, MulAut.conjNormal_apply, MulAut.conjNormal_apply]
    dsimp [k]
    group
  rw [he, vector_mul, vector_mul, vector_inv]
  change w.vector + dilate x.vector + -w.vector = dilate x.vector
  abel

end MO495690
