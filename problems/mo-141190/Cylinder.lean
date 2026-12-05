import OMAStatements.S_mo_141190
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-! A normal subgroup of a direct product that leaves a nontrivial element of a
centerless simple factor alive comes entirely from the other factor. -/

namespace OMA.MO141190

theorem le_ker_snd_of_omits_simple_factor
    {G Q : Type*} [Group G] [Group Q] [IsSimpleGroup Q]
    (hcenter : Subgroup.center Q = ⊥)
    (N : Subgroup (G × Q)) [hN : N.Normal]
    (q₀ : Q) (homit : ((1 : G), q₀) ∉ N) :
    N ≤ (MonoidHom.snd G Q).ker := by
  let K := N.comap (MonoidHom.inr G Q)
  have hK : K = ⊥ := by
    rcases (inferInstance : K.Normal).eq_bot_or_eq_top with h | h
    · exact h
    · exfalso
      apply homit
      show q₀ ∈ K
      rw [h]
      exact Subgroup.mem_top q₀
  rintro ⟨g, q⟩ hx
  change q = 1
  have hq : q ∈ Subgroup.center Q := Subgroup.mem_center_iff.mpr fun t => by
    have hc := N.mul_mem (hN.conj_mem (g, q) hx ((1 : G), t)) (N.inv_mem hx)
    have ht : t * q * t⁻¹ * q⁻¹ ∈ K := by
      change ((1 : G), t * q * t⁻¹ * q⁻¹) ∈ N
      simpa using hc
    rw [hK, Subgroup.mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at ht
    exact ht
  rwa [hcenter, Subgroup.mem_bot] at hq


/-- Extending back from the kernel is testable in a single coordinate.
The lift `r` is chosen independently of the subgroup `J`. -/
theorem mem_sup_iff_mem_mul_inv_of_same_image
    {F Q : Type*} [Group F] [Group Q] (f : F →* Q)
    (J R : Subgroup F) [R.Normal] (hJ : J ≤ f.ker) (hR : R ⊓ f.ker ≤ J)
    {x r : F} (hr : r ∈ R) (heq : f x = f r) :
    x ∈ J ⊔ R ↔ x * r⁻¹ ∈ J := by
  constructor
  · intro hx
    obtain ⟨j, hj, t, ht, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
    have hj₁ : f j = 1 := hJ hj
    have htr : t * r⁻¹ ∈ f.ker := by
      change f (t * r⁻¹) = 1
      rw [map_mul, hj₁, one_mul] at heq
      simp [heq]
    have hjr : t * r⁻¹ ∈ J := hR ⟨R.mul_mem ht (R.inv_mem hr), htr⟩
    simpa [mul_assoc] using J.mul_mem hj hjr
  · intro hx
    have h := (J ⊔ R).mul_mem (Subgroup.mem_sup_left hx) (Subgroup.mem_sup_right hr)
    simpa using h

/-- Intersecting with the kernel and adjoining `R` recovers the original
subgroup when `R` surjects onto the quotient. -/
theorem inf_ker_sup_eq_of_surjective_on_subgroup
    {F Q : Type*} [Group F] [Group Q] (f : F →* Q)
    (P R : Subgroup F) (hRP : R ≤ P)
    (hR : Function.Surjective (fun r : R => f r)) :
    (P ⊓ f.ker) ⊔ R = P := by
  refine le_antisymm (sup_le inf_le_left hRP) ?_
  intro x hx
  obtain ⟨r, hr⟩ := hR (f x)
  have hk : x * (r : F)⁻¹ ∈ f.ker := by
    change f (x * (r : F)⁻¹) = 1
    simp [hr]
  have hp : x * (r : F)⁻¹ ∈ P := P.mul_mem hx (P.inv_mem (hRP r.property))
  have h := ((P ⊓ f.ker) ⊔ R).mul_mem
    (Subgroup.mem_sup_left ⟨hp, hk⟩) (Subgroup.mem_sup_right r.property)
  simpa using h


open OMA.S_mo_141190
open Set Topology

local instance : TopologicalSpace Prop := ⊥

private theorem continuous_mem_coordinate {k : ℕ} (x : FreeGroup (Fin k)) :
    Continuous (fun N : MarkedGroups k => x ∈ N.1) :=
  continuous_iInf_dom (i := x) continuous_induced_dom

theorem isClopen_above_normalClosure {k : ℕ} {S : Set (FreeGroup (Fin k))}
    (hS : S.Finite) :
    IsClopen {J : MarkedGroups k | Subgroup.normalClosure S ≤ J.1} := by
  let : DiscreteTopology Prop := ⟨rfl⟩
  have heq : {J : MarkedGroups k | Subgroup.normalClosure S ≤ J.1} =
      ⋂ w ∈ S, {J : MarkedGroups k | w ∈ J.1} := by
    ext J
    let : J.1.Normal := J.2
    simpa only [Set.mem_ofPred_eq, Set.mem_iInter, Set.subset_def, SetLike.mem_coe] using
      (Subgroup.normalClosure_subset_iff.symm :
        Subgroup.normalClosure S ≤ J.1 ↔ S ⊆ J.1)
  rw [heq]
  apply hS.isClopen_biInter
  intro w _
  simpa [Set.preimage] using
    (isClopen_discrete ({True} : Set Prop)).preimage (continuous_mem_coordinate w)

/-- For a fixed quotient, intersecting with its kernel embeds the cylinder of
markings containing `R` into the space of markings. The inverse adjoins `R`. -/
noncomputable def cylinderAboveHomeomorphKernelBand
    {k : ℕ} {Q : Type*} [Group Q] (f : FreeGroup (Fin k) →* Q)
    (R : Subgroup (FreeGroup (Fin k))) [R.Normal]
    (hR : Function.Surjective (fun r : R => f r)) :
    {P : MarkedGroups k | R ≤ P.1} ≃ₜ
      {J : MarkedGroups k | R ⊓ f.ker ≤ J.1 ∧ J.1 ≤ f.ker} where
  toFun P := by
    letI : P.1.1.Normal := P.1.2
    exact ⟨⟨P.1.1 ⊓ f.ker, inferInstance⟩, inf_le_inf_right _ P.2, inf_le_right⟩
  invFun J := by
    letI : J.1.1.Normal := J.1.2
    exact ⟨⟨J.1.1 ⊔ R, inferInstance⟩, show R ≤ J.1.1 ⊔ R from le_sup_right⟩
  left_inv P := by
    apply Subtype.ext
    apply Subtype.ext
    exact inf_ker_sup_eq_of_surjective_on_subgroup f P.1.1 R P.2 hR
  right_inv J := by
    apply Subtype.ext
    apply Subtype.ext
    ext x
    change (x ∈ J.1.1 ⊔ R ∧ x ∈ f.ker) ↔ x ∈ J.1.1
    constructor
    · rintro ⟨hx, hxK⟩
      have hx₁ : f x = f 1 := by simpa using hxK
      simpa using
        (mem_sup_iff_mem_mul_inv_of_same_image f J.1.1 R J.2.2 J.2.1
          (R.one_mem : (1 : FreeGroup (Fin k)) ∈ R) hx₁).mp hx
    · exact fun hx => ⟨Subgroup.mem_sup_left hx, J.2.2 hx⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_iInf_rng.mpr
    intro x
    apply continuous_induced_rng.mpr
    change Continuous (fun P : {P : MarkedGroups k | R ≤ P.1} => x ∈ P.1.1 ⊓ f.ker)
    by_cases hx : x ∈ f.ker
    · simpa only [Subgroup.mem_inf, hx, and_true, Function.comp_def] using
        (continuous_mem_coordinate x).comp continuous_subtype_val
    · simpa only [Subgroup.mem_inf, hx, and_false] using
        (continuous_const : Continuous (fun _ : {P : MarkedGroups k | R ≤ P.1} => False))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_iInf_rng.mpr
    intro x
    apply continuous_induced_rng.mpr
    change Continuous (fun J : {J : MarkedGroups k | R ⊓ f.ker ≤ J.1 ∧ J.1 ≤ f.ker} =>
      x ∈ J.1.1 ⊔ R)
    obtain ⟨r, hr⟩ := hR (f x)
    have hcoord (J : {J : MarkedGroups k | R ⊓ f.ker ≤ J.1 ∧ J.1 ≤ f.ker}) :
        x ∈ J.1.1 ⊔ R ↔ x * (r : FreeGroup (Fin k))⁻¹ ∈ J.1.1 :=
      mem_sup_iff_mem_mul_inv_of_same_image f J.1.1 R J.2.2 J.2.1 r.property hr.symm
    simpa only [hcoord, Function.comp_def] using
      (continuous_mem_coordinate (x * (r : FreeGroup (Fin k))⁻¹)).comp continuous_subtype_val

end OMA.MO141190
